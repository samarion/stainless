/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package oo

import inox.collections.*

class AdtSpecialization(override val s: Trees, override val t: Trees)
                       (using override val context: inox.Context)
  extends CachingPhase
     with NoSummaryPhase
     with SimpleFunctions
     with SimpleSorts
     with SimpleTypeDefs
     with utils.SyntheticSorts { self =>

  private def root(id: Identifier)(using symbols: s.Symbols): Identifier = {
    symbols.getClass(id).parents.map(ct => root(ct.id)).headOption.getOrElse(id)
  }

  private def isCandidate(id: Identifier)(using context: TransformerContext): Boolean = {
    import s._
    given symbols: s.Symbols = context.symbols
    val cd = symbols.getClass(id)

    cd.parents match {
      case Nil =>
        def rec(cd: s.ClassDef): Boolean = {
          val cs = cd.children
          (cd.parents.size <= 1) &&
          (cd.typeMembers.isEmpty) &&
          !((cd.flags contains IsPlaceholder) && context.keepsPlaceholders) &&
          (cs forall rec) &&
          (cd.parents forall (_.tps == cd.typeArgs)) &&
          ((cd.flags contains IsAbstract) || cs.isEmpty) &&
          (!(cd.flags contains IsAbstract) || cd.fields.isEmpty) &&
          (cd.typeArgs forall (tp => tp.isInvariant && !tp.flags.exists { case Bounds(_, _) => true case _ => false }))
        }
        rec(cd)
      case _ => isCandidate(root(cd.id))
    }
  }

  private val constructorCache = new utils.ConcurrentCached[Identifier, Identifier](_.freshen)
  private def constructorID(id: Identifier)(using symbols: s.Symbols): Identifier =
    symbols.lookupClass(id).map { cd =>
      if (cd.parents.isEmpty && !(cd.flags contains s.IsAbstract)) constructorCache(cd.id)
      else cd.id
    }.get

  private def constructors(id: Identifier)(using symbols: s.Symbols): Seq[Identifier] = {
    val cd = symbols.getClass(id)
    val classes = cd +: cd.descendants

    classes.filterNot(_.flags contains s.IsAbstract).map(_.id)
  }

  private def isCaseObject(id: Identifier)(using context: TransformerContext): Boolean =
    isCandidate(id) && (context.symbols.getClass(id).flags contains s.IsCaseObject)

  private val caseObject = new utils.ConcurrentCached[Identifier, Identifier](_.freshen)
  private val unapplyID = new utils.ConcurrentCached[Identifier, Identifier](_.freshen)

  override protected final def getContext(symbols: s.Symbols) = new TransformerContext(self.s, self.t)(using symbols)

  protected final class TransformerContext(override val s: self.s.type, override val t: self.t.type)
                                          (using val symbols: s.Symbols) extends oo.ConcreteTreeTransformer(s, t) {
    protected given givenContext: TransformerContext = this

    /** Whether the hierarchies with a placeholder stay classes rather than sorts. An unknown subclass may extend
     *  open classes of several hierarchies, which sorts can't express (see `TypeEncoding`). The program only
     *  sees it when it tests or casts a value to a class of such a hierarchy from outside the hierarchy: from
     *  `Any`, from a type parameter or from a class of another hierarchy. Otherwise, these hierarchies are
     *  sorts, as they were before unknown objects. That matters, as the classes of a hierarchy sort erase their
     *  type arguments to `Object`, which then boxes the sorts of their values: a sort that isn't strictly
     *  positive in a type parameter, such as one with a field `(C, C) => Boolean`, makes `Object` ill-formed. */
    lazy val keepsPlaceholders: Boolean = {
      val placeholderRoots = symbols.classes.values.collect {
        case cd if cd.flags contains s.IsPlaceholder => root(cd.id)
      }.toSet

      def inHierarchy(tpe: s.Type, r: Identifier): Boolean = tpe match {
        case s.ClassType(id, _) => symbols.lookupClass(id).exists(cd => root(cd.id) == r)
        case s.RefinementType(vd, _) => inHierarchy(vd.tpe, r)
        case s.AnnotatedType(tpe, _) => inHierarchy(tpe, r)
        case _ => false
      }

      // Whether a value of type `tpe` is tested or cast to `target` from outside the hierarchy of `target`
      def crosses(tpe: s.Type, target: s.Type): Boolean = target match {
        case s.ClassType(id, _) if symbols.lookupClass(id).isDefined =>
          placeholderRoots(root(id)) && !inHierarchy(tpe, root(id))
        case _ => false
      }

      def unrefined(tpe: s.Type): s.Type = tpe match {
        case s.RefinementType(vd, _) => unrefined(vd.tpe)
        case s.AnnotatedType(tpe, _) => unrefined(tpe)
        case _ => tpe
      }

      // The sub-patterns of patterns that don't tell their types are matched against `Any`
      def crossesIn(pat: s.Pattern, tpe: s.Type): Boolean = pat match {
        case s.InstanceOfPattern(_, target) => crosses(tpe, target)
        case s.ClassPattern(_, ct, subs) =>
          crosses(tpe, ct) || (subs zip ct.tcd.fields).exists((p, vd) => crossesIn(p, vd.tpe))
        case s.ADTPattern(_, id, tps, subs) =>
          (subs zip symbols.getConstructor(id, tps).fields).exists((p, vd) => crossesIn(p, vd.tpe))
        case s.TuplePattern(_, subs) => unrefined(tpe) match {
          case s.TupleType(tps) if tps.size == subs.size => (subs zip tps).exists((p, tp) => crossesIn(p, tp))
          case _ => subs.exists(crossesIn(_, s.AnyType()))
        }
        case _ => pat.subPatterns.exists(crossesIn(_, s.AnyType()))
      }

      var crossed = false
      val traverser = new s.ConcreteOOSelfTreeTraverser {
        override def traverse(e: s.Expr): Unit = {
          e match {
            case s.IsInstanceOf(x, tpe) if crosses(x.getType, tpe) => crossed = true
            case s.AsInstanceOf(x, tpe) if crosses(x.getType, tpe) => crossed = true
            case s.MatchExpr(x, cases) if cases.exists(c => crossesIn(c.pattern, x.getType)) => crossed = true
            case s.Passes(x, _, cases) if cases.exists(c => crossesIn(c.pattern, x.getType)) => crossed = true
            case _ =>
          }
          if (!crossed) super.traverse(e)
        }
      }

      placeholderRoots.size > 1 && {
        symbols.functions.values.foreach(fd => if (!crossed) traverser.traverse(fd))
        symbols.classes.values.foreach(cd => if (!crossed) cd.fields.foreach(traverser.traverse))
        crossed
      }
    }

    override def transform(flag: s.Flag): t.Flag = flag match {
      case s.ClassParamInit(cid) if isCandidate(cid) => t.ClassParamInit(constructorID(cid))
      case _ => super.transform(flag)
    }

    override def transform(e: s.Expr): t.Expr = e match {
      case s.ClassSelector(expr, selector) => expr.getType match {
        case s.ClassType(id, tps) if isCandidate(id) =>
          t.ADTSelector(transform(expr), selector).copiedFrom(e)
        case _ => super.transform(e)
      }

      case s.ClassConstructor(s.ClassType(id, Seq()), Seq()) if isCaseObject(id) =>
        t.FunctionInvocation(caseObject(id), Seq(), Seq()).copiedFrom(e)

      case s.ClassConstructor(s.ClassType(id, tps), args) if isCandidate(id) =>
        t.ADT(constructorID(id), tps map transform, args map transform).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(pat: s.Pattern): t.Pattern = pat match {
      case s.ClassPattern(binder, s.ClassType(id, tps), subs) if isCandidate(id) =>
        t.ADTPattern(binder map transform, constructorID(id), tps map transform, subs map transform).copiedFrom(pat)
      case iop @ s.InstanceOfPattern(ob, tpe @ s.ClassType(id, tps)) if isCandidate(id) =>
        if (constructors(id) == Seq(id)) {
          val subs = tpe.tcd.fields.map(_ => t.WildcardPattern(None).copiedFrom(pat))
          t.ADTPattern(ob map transform, constructorID(id), tps map transform, subs).copiedFrom(iop)
        } else if (root(id) == id) {
          t.WildcardPattern(ob map transform).copiedFrom(iop)
        } else {
          t.UnapplyPattern(None, Seq(),
            unapplyID(id),
            tps map transform,
            Seq(t.WildcardPattern(ob map transform).copiedFrom(iop))
          ).copiedFrom(iop)
        }
      case _ => super.transform(pat)
    }

    override def transform(tpe: s.Type): t.Type = tpe match {
      case s.ClassType(id, tps) if isCandidate(id) =>
        if (id == root(id)) {
          t.ADTType(id, tps map transform).copiedFrom(tpe)
        } else {
          val vd = t.ValDef(FreshIdentifier("v"), t.ADTType(root(id), tps map transform).copiedFrom(tpe)).copiedFrom(tpe)
          t.RefinementType(vd, t.orJoin(constructors(id).map { cid =>
            t.IsConstructor(vd.toVariable, constructorID(cid)).copiedFrom(tpe)
          }).copiedFrom(tpe)).copiedFrom(tpe)
        }
      case _ => super.transform(tpe)
    }
  }

  // Whether the placeholders stay classes depends on the whole program
  private def descendantKey(id: Identifier)(using context: TransformerContext): CacheKey = {
    given symbols: s.Symbols = context.symbols
    ValueKey(context.keepsPlaceholders) + SetKey(
      (symbols.dependencies(id) + id)
        .flatMap(id => OrderedSet(id) ++ symbols.lookupClass(id).toSeq.flatMap { cd =>
          val rootCd = symbols.getClass(root(cd.id))
          val classes = OrderedSet(rootCd.id) ++ rootCd.descendants.map(_.id)
          classes ++ classes.flatMap(id => symbols.getClass(id).typeMembers)
        })
    )
  }
  // The function cache must consider the descendants of all classes on which the
  // function depends as they will determine which classes will be transformed into
  // sorts and which ones will not.
  override protected final val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)](
    (fd, context) => FunctionKey(fd) + descendantKey(fd.id)(using context)
  )

  // If there are any input sorts in this phase, their transformation is simple
  override protected final val sortCache = new SimpleCache[s.ADTSort, (SortResult, SortSummary)]

  // The class cache must also consider all descendants of dependent classes as they
  // will again determine what will become a sort and what won't.
  // We must further depend on the synthetic OptionSort for the generated unapply function.
  override protected final val classCache = new ExtractionCache[s.ClassDef, (ClassResult, ClassSummary)]({
    // Note that we could use a more precise key here that determines whether the
    // option sort will be used by the class result, but this shouldn't be necessary
    (cd, context) =>
      val symbols = context.symbols
      ClassKey(cd) + descendantKey(cd.id)(using context) + OptionSort.key(using symbols)
  })

  override protected final val typeDefCache = new ExtractionCache[s.TypeDef, (TypeDefResult, TypeDefSummary)](
    (td, context) => TypeDefKey(td) + descendantKey(td.id)(using context)
  )

  override protected final def extractFunction(context: TransformerContext, fd: s.FunDef): (t.FunDef, Unit) = (context.transform(fd), ())
  override protected final def extractTypeDef(context: TransformerContext, td: s.TypeDef): (t.TypeDef, Unit) = (context.transform(td), ())
  override protected final def extractSort(context: TransformerContext, sort: s.ADTSort): (t.ADTSort, Unit) = (context.transform(sort), ())

  override protected final type ClassResult = Either[t.ClassDef, (Option[t.ADTSort], Seq[t.FunDef])]
  override protected final def registerClasses(symbols: t.Symbols, classes: Seq[ClassResult]): t.Symbols = {
    classes.foldLeft(symbols) {
      case (symbols, Left(cd)) => symbols.withClasses(Seq(cd))
      case (symbols, Right((sort, fds))) => symbols.withSorts(sort.toSeq).withFunctions(fds)
    }
  }

  private def keepSortFlag(flag: s.Flag): Boolean = flag match {
    case s.IsAbstract | s.IsSealed | s.IsOpen | s.IsPlaceholder | s.IsCaseObject | s.IsExtensible => false
    case _ => true
  }

  override protected final def extractClass(context: TransformerContext, cd: s.ClassDef): (ClassResult, Unit) = {
    import context.{t => _, s => _, given, _}
    if (isCandidate(cd.id)(using context)) {
      if (cd.parents.isEmpty) {
        val sortTparams = cd.tparams map (tpd => context.transform(tpd))
        val newSort = new t.ADTSort(
          cd.id,
          sortTparams,
          constructors(cd.id).map { cid =>
            val consCd = context.symbols.getClass(cid)
            val tpMap = (consCd.tparams.map(tpd => context.transform(tpd).tp) zip sortTparams.map(_.tp)).toOrderedMap
            new t.ADTConstructor(
              constructorID(cid),
              cd.id,
              consCd.fields map { vd =>
                val tvd = context.transform(vd)
                tvd.copy(tpe = t.typeOps.instantiateType(tvd.tpe, tpMap))
              }
            ).copiedFrom(consCd)
          },
          cd.flags filter keepSortFlag map (f => context.transform(f))
        ).copiedFrom(cd)

        val functions = (cd +: cd.descendants).flatMap { cd =>
          import t.dsl._

          val objectFunction = if (isCaseObject(cd.id)(using context)) {
            val vd = t.ValDef.fresh("v", t.ADTType(root(cd.id), cd.typeArgs map (transform(_))).setPos(cd)).setPos(cd)
            val returnType = t.RefinementType(vd, t.IsConstructor(vd.toVariable, constructorID(cd.id)).setPos(cd)).setPos(cd)
            Some(mkFunDef(caseObject(cd.id), t.Inline, t.Derived(Some(cd.id)))()(_ => (
              Seq(),
              returnType,
              (_ => t.ADT(constructorID(cd.id), Seq(), Seq()).setPos(cd))
            )).setPos(cd))
          } else {
            None
          }

          import OptionSort._
          val cons = constructors(cd.id)
          val unapplyFunction = if (root(cd.id) != cd.id && cons != Seq(cd.id)) {
            Some(mkFunDef(unapplyID(cd.id), t.DropVCs, t.Synthetic, t.IsUnapply(isEmpty, get))
                         (cd.typeArgs.map(_.id.name)*) { tparams =>
              val base = T(root(cd.id))(tparams*)
              def condition(e: t.Expr): t.Expr = t.orJoin(cons.map(t.IsConstructor(e, _)))

              val vd = t.ValDef.fresh("v", base)
              val returnType = t.RefinementType(vd, condition(vd.toVariable))
              (Seq("x" :: base), T(option)(returnType), { case Seq(x) =>
                if_ (condition(x)) {
                  C(some)(returnType)(x)
                } else_ {
                  C(none)(returnType)()
                }
              })
            })
          } else {
            None
          }

          objectFunction.toSeq ++ unapplyFunction
        }

        (Right((Some(newSort), functions)), ())
      } else {
        (Right((None, Seq())), ())
      }
    } else {
      (Left(context.transform(cd)), ())
    }
  }

  override protected final def extractSymbols(context: TransformerContext, symbols: s.Symbols): (t.Symbols, OOAllSummaries) = {
    val (exSyms, summary) = super.extractSymbols(context, symbols)
    val newSymbols = exSyms
      .withFunctions(OptionSort.functions(using symbols))
      .withSorts(OptionSort.sorts(using symbols))

    val dependencies: Set[Identifier] =
      (symbols.functions.keySet ++ symbols.sorts.keySet ++ symbols.classes.keySet)
        .flatMap(id => newSymbols.dependencies(id) + id)

    val independentSymbols = t.NoSymbols
      .withFunctions(newSymbols.functions.values.toSeq.filter { fd =>
        dependencies(fd.id) ||
        // keep the introduced case object construction functions
        fd.flags.exists { case t.Derived(Some(id)) => dependencies(id) case _ => false }
      })
      .withSorts(newSymbols.sorts.values.toSeq.filter(sort => dependencies(sort.id)))
      .withClasses(newSymbols.classes.values.toSeq.filter(cd => dependencies(cd.id)))
      .withTypeDefs(newSymbols.typeDefs.values.toSeq.filter(td => dependencies(td.id)))

    (independentSymbols, summary)
  }
}

object AdtSpecialization {
  def apply(ts: Trees, tt: Trees)(using inox.Context): ExtractionPipeline {
    val s: ts.type
    val t: tt.type
  } = {
    class Impl(override val s: ts.type, override val t: tt.type) extends AdtSpecialization(s, t)
    new Impl(ts, tt)
  }
}
