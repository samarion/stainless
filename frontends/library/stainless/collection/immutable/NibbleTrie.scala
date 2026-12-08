/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.proof.check
import stainless.annotation._
import stainless.collection._
import TupleListOps._
import NibbleBits._
import SortedListLemmas._

/** A persistent map from `Long` keys, as a trie that reads the keys 4 bits at a time from the top (see
  * `NibbleBits`), with 16 children per node and no path compression. A leaf holds the only key of its position,
  * at any depth. On keys spread by a good hash, its depth is about log16 of its size: leaves are 5 to 6 levels deep for a
  * million keys. A removal collapses the nodes it leaves empty, but not those left with a single leaf.
  *
  * The specification is `toList`, the strictly sorted list of its bindings, as in `ListLongMap`.
  */
@library
sealed abstract class NTrie[B] {
  def isEmpty: Boolean = this match {
    case NEmpty() => true
    case _ => false
  }
}
@library
case class NEmpty[B]() extends NTrie[B]
@library
case class NLeaf[B](key: Long, value: B) extends NTrie[B]
/** A node, whose 16 children are `cs`. The list is only a specification: it is ghost, and the operations on nodes
  * (`NTrie.child`, `withChild`, `emptyNode` and `isEmptyNode`), which are trusted (`@extern`), keep the children in
  * an array instead, which they never mutate. The constructor only builds the specification: nodes are built by
  * those operations.
  */
@library
case class NNode[B](@ghost cs: List[NTrie[B]]) extends NTrie[B] {
  require(cs.size == 16)

  @ignore
  var _arr: Array[AnyRef] = scala.compiletime.uninitialized
}

@library
object NTrie {

  // ----------- Nodes as arrays of 16 children --------------------------------

  @ignore
  private def makeNode[B](arr: Array[AnyRef]): NNode[B] = {
    val n = new NNode[B](null)
    n._arr = arr
    n
  }

  @pure @extern
  def child[B](n: NNode[B], i: Long): NTrie[B] = {
    require(0L <= i && i < 16L)
    n._arr(i.toInt).asInstanceOf[NTrie[B]]
  }.ensuring(res => res == n.cs(BigInt(i)))

  @pure @extern
  def withChild[B](n: NNode[B], i: Long, c: NTrie[B]): NNode[B] = {
    require(0L <= i && i < 16L)
    val arr = n._arr.clone()
    arr(i.toInt) = c
    makeNode(arr)
  }.ensuring(res => res.cs == n.cs.updated(BigInt(i), c))

  @pure @extern
  def emptyNode[B]: NNode[B] = {
    val e = NEmpty[B]()
    makeNode(Array.fill[AnyRef](16)(e))
  }.ensuring(res => res.cs == List.fill(BigInt(16))(NEmpty[B]()))

  @pure @extern
  def isEmptyNode[B](n: NNode[B]): Boolean = {
    var i = 0
    while (i < 16 && n._arr(i).asInstanceOf[NTrie[B]].isEmpty) i += 1
    i == 16
  }.ensuring(res => res == n.cs.forall(_.isEmpty))

  @ghost
  def lemmaUpdatedApply[T](l: List[T], i: BigInt, x: T, j: BigInt): Unit = {
    require(0 <= i && i < l.size && 0 <= j && j < l.size)
    decreases(l)
    l match {
      case Cons(_, t) => if (i > 0 && j > 0) lemmaUpdatedApply(t, i - 1, x, j - 1)
      case Nil() => ()
    }
  }.ensuring(_ => l.updated(i, x)(j) == (if (i == j) x else l(j)))

  @ghost
  def lemmaFillApply[T](n: BigInt, x: T, i: BigInt): Unit = {
    require(0 <= i && i < n)
    decreases(n)
    if (i > 0) lemmaFillApply(n - 1, x, i - 1)
  }.ensuring(_ => List.fill(n)(x)(i) == x)

  @ghost
  def lemmaWithChild[B](n: NNode[B], i: Long, c: NTrie[B], j: Long): Unit = {
    require(0L <= i && i < 16L && 0L <= j && j < 16L)
    lemmaUpdatedApply(n.cs, BigInt(i), c, BigInt(j))
  }.ensuring(_ => child(withChild(n, i, c), j) == (if (i == j) c else child(n, j)))

  @ghost
  def lemmaEmptyNodeChild[B](i: Long): Unit = {
    require(0L <= i && i < 16L)
    lemmaFillApply[NTrie[B]](16, NEmpty[B](), BigInt(i))
  }.ensuring(_ => child(emptyNode[B], i) == NEmpty[B]())

  @ghost
  def lemmaEmptyChild[B](n: NNode[B], i: Long): Unit = {
    require(isEmptyNode(n) && 0L <= i && i < 16L)
    ListSpecs.applyForAll(n.cs, BigInt(i), (t: NTrie[B]) => t.isEmpty)
  }.ensuring(_ => child(n, i).isEmpty)

  // ----------- Invariant and model -----------------------------------------

  /** Whether `t` holds keys of the position (pre, s) only, at the positions they belong to. */
  @ghost
  def valid[B](t: NTrie[B], pre: Long, s: Long): Boolean = {
    require(validPos(s))
    decreases(s + 4L, BigInt(17))
    t match {
      case NEmpty() => true
      case NLeaf(k, _) => inPos(k, pre, s)
      case n: NNode[B] => validShift(s) && validFrom(n, pre, s, 0L)
    }
  }

  /** Whether the children `i` to 15 of `n` are valid at their positions. */
  @ghost
  def validFrom[B](n: NNode[B], pre: Long, s: Long, i: Long): Boolean = {
    require(validShift(s) && 0L <= i && i <= 16L)
    decreases(s + 4L, BigInt(16) - BigInt(i))
    i == 16L || (valid(child(n, i), childPre(pre, i, s), s - 4L) && validFrom(n, pre, s, i + 1L))
  }

  /** The bindings of `t`, a trie at a position of shift `s`. */
  @ghost
  def toList[B](t: NTrie[B], s: Long): List[(Long, B)] = {
    require(validPos(s))
    decreases(s + 4L, BigInt(17))
    t match {
      case NEmpty() => Nil[(Long, B)]()
      case NLeaf(k, v) => Cons((k, v), Nil[(Long, B)]())
      case n: NNode[B] => if (validShift(s)) restFrom(n, 0L, s) else Nil[(Long, B)]()
    }
  }

  /** The bindings of the children `i` to 15 of `n`. */
  @ghost
  def restFrom[B](n: NNode[B], i: Long, s: Long): List[(Long, B)] = {
    require(validShift(s) && 0L <= i && i < 16L)
    decreases(s + 4L, BigInt(16) - BigInt(i))
    if (i == 15L) toList(child(n, 15L), s - 4L) else toList(child(n, i), s - 4L) ++ restFrom(n, i + 1L, s)
  }

  @ghost
  def lemmaToListRest[B](n: NNode[B], s: Long): Unit = {
    require(validShift(s))
  }.ensuring(_ => toList(n, s) == restFrom(n, 0L, s))

  /** The bindings of a node whose only child is `c`. */
  @ghost
  def lemmaRestSingle[B](c: NTrie[B], i: Long, j: Long, s: Long): Unit = {
    require(validShift(s) && 0L <= i && i < 16L && 0L <= j && j < 16L)
    decreases(16L - j)
    lemmaWithChild(emptyNode[B], i, c, j)
    lemmaEmptyNodeChild[B](j)
    if (j < 15L) {
      lemmaRestSingle(c, i, j + 1L, s)
      if (j == i) ListSpecs.rightUnitAppend(toList(c, s - 4L))
    }
  }.ensuring(_ => restFrom(withChild(emptyNode[B], i, c), j, s) == (if (j <= i) toList(c, s - 4L) else Nil[(Long, B)]()))

  @ghost
  def lemmaEmptyRest[B](n: NNode[B], j: Long, s: Long): Unit = {
    require(validShift(s) && isEmptyNode(n) && 0L <= j && j < 16L)
    decreases(16L - j)
    lemmaEmptyChild(n, j)
    if (j < 15L) lemmaEmptyRest(n, j + 1L, s)
  }.ensuring(_ => restFrom(n, j, s) == Nil[(Long, B)]())

  @ghost
  def lemmaEmptyNode[B](n: NNode[B], s: Long): Unit = {
    require(validShift(s) && isEmptyNode(n))
    lemmaEmptyRest(n, 0L, s)
  }.ensuring(_ => toList(n, s) == Nil[(Long, B)]())

  // ----------- Shape: sorted, and within the position -----------------------

  @ghost
  def shapeOk[B](l: List[(Long, B)], pre: Long, s: Long): Boolean = {
    require(validPos(s))
    isStrictlySorted(l) && (l.isEmpty || (inPos(l.head._1, pre, s) && inPos(l.last._1, pre, s)))
  }

  /** Whether the bindings of the children `i` to 15 of `n` are sorted and within their positions. */
  @ghost
  def shapedFrom[B](n: NNode[B], pre: Long, s: Long, i: Long): Boolean = {
    require(validShift(s) && 0L <= i && i <= 16L)
    decreases(BigInt(16) - BigInt(i))
    i == 16L || (shapeOk(toList(child(n, i), s - 4L), childPre(pre, i, s), s - 4L) && shapedFrom(n, pre, s, i + 1L))
  }

  @ghost
  def childrenShaped[B](n: NNode[B], pre: Long, s: Long): Boolean = {
    require(validShift(s))
    shapedFrom(n, pre, s, 0L)
  }

  @ghost
  def lemmaShapedFromChild[B](n: NNode[B], pre: Long, s: Long, j: Long, i: Long): Unit = {
    require(validShift(s) && 0L <= j && j <= i && i < 16L && shapedFrom(n, pre, s, j))
    decreases(BigInt(i) - BigInt(j))
    if (j < i) lemmaShapedFromChild(n, pre, s, j + 1L, i)
  }.ensuring(_ => shapeOk(toList(child(n, i), s - 4L), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaChildShaped[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && childrenShaped(n, pre, s) && 0L <= i && i < 16L)
    lemmaShapedFromChild(n, pre, s, 0L, i)
  }.ensuring(_ => shapeOk(toList(child(n, i), s - 4L), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaValidFromChild[B](n: NNode[B], pre: Long, s: Long, j: Long, i: Long): Unit = {
    require(validShift(s) && 0L <= j && j <= i && i < 16L && validFrom(n, pre, s, j))
    decreases(BigInt(i) - BigInt(j))
    if (j < i) lemmaValidFromChild(n, pre, s, j + 1L, i)
  }.ensuring(_ => valid(child(n, i), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaValidChild[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && valid(n, pre, s) && 0L <= i && i < 16L)
    lemmaValidFromChild(n, pre, s, 0L, i)
  }.ensuring(_ => valid(child(n, i), childPre(pre, i, s), s - 4L))

  @ghost
  def lemmaValidFromWithChild[B](n: NNode[B], pre: Long, s: Long, i: Long, c: NTrie[B], j: Long): Unit = {
    require(validShift(s) && 0L <= i && i < 16L && 0L <= j && j <= 16L && validFrom(n, pre, s, j))
    require(valid(c, childPre(pre, i, s), s - 4L))
    decreases(BigInt(16) - BigInt(j))
    if (j < 16L) {
      lemmaWithChild(n, i, c, j)
      lemmaValidFromWithChild(n, pre, s, i, c, j + 1L)
    }
  }.ensuring(_ => validFrom(withChild(n, i, c), pre, s, j))

  @ghost
  def lemmaValidWithChild[B](n: NNode[B], pre: Long, s: Long, i: Long, c: NTrie[B]): Unit = {
    require(validShift(s) && valid(n, pre, s) && 0L <= i && i < 16L && valid(c, childPre(pre, i, s), s - 4L))
    lemmaValidFromWithChild(n, pre, s, i, c, 0L)
  }.ensuring(_ => valid(withChild(n, i, c), pre, s))

  @ghost
  def lemmaValidFromEmptyNode[B](pre: Long, s: Long, j: Long): Unit = {
    require(validShift(s) && 0L <= j && j <= 16L)
    decreases(BigInt(16) - BigInt(j))
    if (j < 16L) {
      lemmaEmptyNodeChild[B](j)
      lemmaValidFromEmptyNode[B](pre, s, j + 1L)
    }
  }.ensuring(_ => validFrom(emptyNode[B], pre, s, j))

  @ghost
  def lemmaValidEmptyNode[B](pre: Long, s: Long): Unit = {
    require(validShift(s))
    lemmaValidFromEmptyNode[B](pre, s, 0L)
  }.ensuring(_ => valid(emptyNode[B], pre, s))

  @ghost
  def restOk[B](n: NNode[B], pre: Long, s: Long, i: Long): Boolean = {
    require(validShift(s) && 0L <= i && i < 16L)
    val r = restFrom(n, i, s)
    isStrictlySorted(r) && (r.isEmpty || (inPos(r.head._1, pre, s) && i <= idx(r.head._1, s) && inPos(r.last._1, pre, s)))
  }

  @ghost
  def lemmaRest[B](n: NNode[B], pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && 0L <= i && i < 16L)
    decreases(16L - i)
    lemmaChildShaped(n, pre, s, i)
    val c = toList(child(n, i), s - 4L)
    if (c.nonEmpty) {
      lemmaFromChild(c.head._1, pre, s, i)
      lemmaFromChild(c.last._1, pre, s, i)
    }
    if (i < 15L) {
      lemmaRest(n, pre, s, i + 1L)
      val r = restFrom(n, i + 1L, s)
      if (c.nonEmpty && r.nonEmpty) {
        lemmaOrdered(c.last._1, r.head._1, pre, s)
        lemmaConcatHead(c, r)
      }
      lemmaConcatSorted(c, r)
      if (r.nonEmpty) lemmaConcatLast(c, r)
      else ListSpecs.rightUnitAppend(c)
    }
  }.ensuring(_ => restOk(n, pre, s, i))

  @ghost
  def lemmaShape[B](t: NTrie[B], pre: Long, s: Long): Unit = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s))
    decreases(s + 4L, BigInt(17))
    t match {
      case NEmpty() => ()
      case NLeaf(_, _) => ()
      case n: NNode[B] =>
        lemmaShapeFrom(n, pre, s, 0L)
        lemmaRest(n, pre, s, 0L)
        lemmaToListRest(n, s)
    }
  }.ensuring(_ => shapeOk(toList(t, s), pre, s) && (t match {
    case n: NNode[B] => childrenShaped(n, pre, s)
    case _ => true
  }))

  @ghost
  def lemmaShapeFrom[B](n: NNode[B], pre: Long, s: Long, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && 0L <= j && j <= 16L && validFrom(n, pre, s, j))
    decreases(s + 4L, BigInt(16) - BigInt(j))
    if (j < 16L) {
      lemmaChildAligned(pre, s, j)
      lemmaShape(child(n, j), childPre(pre, j, s), s - 4L)
      lemmaShapeFrom(n, pre, s, j + 1L)
    }
  }.ensuring(_ => shapedFrom(n, pre, s, j))

  // ----------- Lookup, insertion and removal in the children of a node --------

  @ghost
  def lemmaGetRest[B](n: NNode[B], pre: Long, s: Long, k: Long, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    decreases(16L - j)
    val i = idx(k, s)
    lemmaChildShaped(n, pre, s, i)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j), s - 4L)
    if (j < i) {
      lemmaGetRest(n, pre, s, k, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHiGR(c, restFrom(n, j + 1L, s), k)
      }
    } else if (j < 15L) {
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L, s)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLoGR(c, r, k)
      } else ListSpecs.rightUnitAppend(c)
    }
  }.ensuring(_ => getValueByKey(restFrom(n, j, s), k) == getValueByKey(toList(child(n, idx(k, s)), s - 4L), k))

  /** The children after the changed one are unchanged. */
  @ghost
  def lemmaRestSame[B](n: NNode[B], i: Long, c: NTrie[B], j: Long, s: Long): Unit = {
    require(validShift(s) && 0L <= i && i < j && j < 16L)
    decreases(16L - j)
    lemmaWithChild(n, i, c, j)
    if (j < 15L) lemmaRestSame(n, i, c, j + 1L, s)
  }.ensuring(_ => restFrom(withChild(n, i, c), j, s) == restFrom(n, j, s))

  @ghost
  def lemmaUpdRest[B](n: NNode[B], c2: NTrie[B], pre: Long, s: Long, k: Long, v: B, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    require(isStrictlySorted(toList(child(n, idx(k, s)), s - 4L)) &&
      toList(c2, s - 4L) == insertStrictlySorted(toList(child(n, idx(k, s)), s - 4L), k, v))
    decreases(16L - j)
    val i = idx(k, s)
    val n2 = withChild(n, i, c2)
    lemmaWithChild(n, i, c2, j)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j), s - 4L)
    if (j < i) {
      lemmaUpdRest(n, c2, pre, s, k, v, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHi(c, restFrom(n, j + 1L, s), k, v)
      }
    } else if (j < 15L) {
      lemmaRestSame(n, i, c2, j + 1L, s)
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L, s)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLo(c, r, k, v)
      } else {
        ListSpecs.rightUnitAppend(c)
        ListSpecs.rightUnitAppend(toList(c2, s - 4L))
      }
    }
  }.ensuring(_ => isStrictlySorted(restFrom(n, j, s)) &&
    restFrom(withChild(n, idx(k, s), c2), j, s) == insertStrictlySorted(restFrom(n, j, s), k, v))

  @ghost
  def lemmaRemRest[B](n: NNode[B], c2: NTrie[B], pre: Long, s: Long, k: Long, j: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && childrenShaped(n, pre, s) && inPos(k, pre, s))
    require(0L <= j && j <= idx(k, s))
    require(isStrictlySorted(toList(child(n, idx(k, s)), s - 4L)) &&
      toList(c2, s - 4L) == removeStrictlySorted(toList(child(n, idx(k, s)), s - 4L), k))
    decreases(16L - j)
    val i = idx(k, s)
    val n2 = withChild(n, i, c2)
    lemmaWithChild(n, i, c2, j)
    lemmaRest(n, pre, s, j)
    lemmaChildShaped(n, pre, s, j)
    val c = toList(child(n, j), s - 4L)
    if (j < i) {
      lemmaRemRest(n, c2, pre, s, k, j + 1L)
      lemmaRest(n, pre, s, j + 1L)
      if (c.nonEmpty) {
        lemmaFromChild(c.last._1, pre, s, j)
        lemmaOrdered(c.last._1, k, pre, s)
        lemmaHiGR(c, restFrom(n, j + 1L, s), k)
      }
    } else if (j < 15L) {
      lemmaRestSame(n, i, c2, j + 1L, s)
      lemmaRest(n, pre, s, j + 1L)
      val r = restFrom(n, j + 1L, s)
      if (r.nonEmpty) {
        lemmaOrdered(k, r.head._1, pre, s)
        lemmaLoGR(c, r, k)
      } else {
        ListSpecs.rightUnitAppend(c)
        ListSpecs.rightUnitAppend(toList(c2, s - 4L))
      }
    }
  }.ensuring(_ => isStrictlySorted(restFrom(n, j, s)) &&
    restFrom(withChild(n, idx(k, s), c2), j, s) == removeStrictlySorted(restFrom(n, j, s), k))

  // ----------- Operations at a position ---------------------------------------

  def getAt[B](t: NTrie[B], k: Long, @ghost pre: Long, s: Long): Option[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() => None[B]()
      case NLeaf(k2, v) => if (k == k2) Some(v) else None[B]()
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
          lemmaGetRest(n, pre, s, k, 0L)
          lemmaToListRest(n, s)
        })
        getAt(child(n, i), k, childPre(pre, i, s), s - 4L)
    }
  }.ensuring(res => isStrictlySorted(toList(t, s)) && res == getValueByKey(toList(t, s), k))

  /** A node at (pre, s) over two different keys of the position. */
  def split[B](k1: Long, v1: B, k2: Long, v2: B, @ghost pre: Long, s: Long): NNode[B] = {
    require(validShift(s) && aligned(pre, s) && inPos(k1, pre, s) && inPos(k2, pre, s) && k1 != k2)
    decreases(s)
    val i1 = idx(k1, s)
    val i2 = idx(k2, s)
    ghostExpr({
      lemmaToChild(k1, pre, s)
      lemmaToChild(k2, pre, s)
      lemmaValidEmptyNode[B](pre, s)
      if (s == 0L) lemmaLastLevel(k1, k2, pre)
    })
    if (i1 == i2) {
      val m = split(k1, v1, k2, v2, childPre(pre, i1, s), s - 4L)
      val res = withChild(emptyNode[B], i1, m)
      ghostExpr({
        lemmaValidWithChild(emptyNode[B], pre, s, i1, m)
        lemmaToListRest(res, s)
        lemmaRestSingle(m, i1, 0L, s)
      })
      res
    } else {
      val l1 = NLeaf(k1, v1)
      val l2 = NLeaf(k2, v2)
      val m = withChild(emptyNode[B], i2, l2)
      val res = withChild(m, i1, l1)
      ghostExpr({
        lemmaValidWithChild(emptyNode[B], pre, s, i2, l2)
        lemmaValidWithChild(m, pre, s, i1, l1)
        lemmaToListRest(m, s)
        lemmaRestSingle(l2, i2, 0L, s)
        lemmaWithChild(emptyNode[B], i2, l2, i1)
        lemmaShape(m, pre, s)
        lemmaUpdRest(m, l1, pre, s, k1, v1, 0L)
        lemmaToListRest(res, s)
      })
      res
    }
  }.ensuring(res => valid(res, pre, s) &&
    toList(res, s) == insertStrictlySorted(Cons((k2, v2), Nil[(Long, B)]()), k1, v1))

  /** The bindings `l` once the binding of `k` is set to `f` of its current value, or removed where `f` gives
    * `None`.
    */
  @ghost
  def modifiedList[B](l: List[(Long, B)], k: Long, f: Option[B] => Option[B]): List[(Long, B)] = {
    require(isStrictlySorted(l))
    f(getValueByKey(l, k)) match {
      case Some(b) => insertStrictlySorted(l, k, b)
      case None() => removeStrictlySorted(l, k)
    }
  }

  /** Sets the binding of `k` to `f` of its current value, or removes it where `f` gives `None`, in one pass. */
  def modifiedAt[B](t: NTrie[B], k: Long, f: Option[B] => Option[B], @ghost pre: Long, s: Long): NTrie[B] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(k, pre, s))
    decreases(s + 4L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case NEmpty() =>
        ghostExpr({
          check(getValueByKey(toList(t, s), k) == None[B]())
          check(removeStrictlySorted(toList(t, s), k) == toList(t, s))
        })
        f(None[B]()) match {
          case Some(b) =>
            ghostExpr(check(insertStrictlySorted(toList(t, s), k, b) == Cons((k, b), Nil[(Long, B)]())))
            NLeaf(k, b)
          case None() => t
        }
      case NLeaf(k2, v2) =>
        if (k == k2) {
          ghostExpr({
            check(getValueByKey(toList(t, s), k) == Some[B](v2))
            check(removeStrictlySorted(toList(t, s), k) == Nil[(Long, B)]())
          })
          f(Some(v2)) match {
            case Some(b) =>
              ghostExpr(check(insertStrictlySorted(toList(t, s), k, b) == Cons((k, b), Nil[(Long, B)]())))
              NLeaf(k, b)
            case None() => NEmpty[B]()
          }
        } else {
          ghostExpr({
            check(getValueByKey(toList(t, s), k) == None[B]())
            check(removeStrictlySorted(toList(t, s), k) == toList(t, s))
          })
          f(None[B]()) match {
            case Some(b) => split(k, b, k2, v2, pre, s)
            case None() => t
          }
        }
      case n: NNode[B] =>
        val i = idx(k, s)
        ghostExpr({
          lemmaToChild(k, pre, s)
          lemmaValidChild(n, pre, s, i)
        })
        val c2 = modifiedAt(child(n, i), k, f, childPre(pre, i, s), s - 4L)
        val n2 = withChild(n, i, c2)
        ghostExpr({
          lemmaValidWithChild(n, pre, s, i, c2)
          lemmaChildShaped(n, pre, s, i)
          lemmaGetRest(n, pre, s, k, 0L)
          lemmaToListRest(n, s)
          lemmaToListRest(n2, s)
          f(getValueByKey(toList(child(n, i), s - 4L), k)) match {
            case Some(b) => lemmaUpdRest(n, c2, pre, s, k, b, 0L)
            case None() => lemmaRemRest(n, c2, pre, s, k, 0L)
          }
        })
        if (c2.isEmpty && isEmptyNode(n2)) {
          ghostExpr(lemmaEmptyNode(n2, s))
          NEmpty[B]()
        } else n2
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t, s)) &&
    toList(res, s) == modifiedList(toList(t, s), k, f))

  // ----------- Operations at the root -----------------------------------------

  /** The bindings of a trie at the root. */
  @ghost
  def toList[B](t: NTrie[B]): List[(Long, B)] = toList(t, 60L)

  @ghost
  def validRoot[B](t: NTrie[B]): Boolean = valid(t, 0L, 60L)

  def get[B](t: NTrie[B], k: Long): Option[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    getAt(t, k, 0L, 60L)
  }.ensuring(res => isStrictlySorted(toList(t)) && res == getValueByKey(toList(t), k))

  def modified[B](t: NTrie[B], k: Long, f: Option[B] => Option[B]): NTrie[B] = {
    require(validRoot(t))
    ghostExpr(lemmaRoot(k))
    modifiedAt(t, k, f, 0L, 60L)
  }.ensuring(res => validRoot(res) && isStrictlySorted(toList(t)) && toList(res) == modifiedList(toList(t), k, f))
}
