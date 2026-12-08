/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.proof.check
import stainless.annotation._
import stainless.collection._
import HashMapLemmas.noDuplicateKeys
import TupleListOps._
import ChampBits._
import NTrie._
import ChampNode.{inlined, isSub}

/** The operations of a trie of buckets with the layout of Scala's CHAMP (see `ChampNode`): lookup, update and
  * removal of a key of hash `u`, following `BitmapIndexedMapNode`'s `get`, `updated` and `removed`.
  */
@library
object ChampOps {
  import HashMap.{bucketGet, optBucketGet, bucketUpdated, bucketRemoved, removeKey}

  type T[K, V] = NTrie[List[(K, V)]]

  @ghost
  def lemmaRemoveAbsent[B](l: List[(Long, B)], k: Long): Unit = {
    require(isStrictlySorted(l) && getValueByKey(l, k) == None[B]())
    if (containsKey(l, k)) lemmaContainsKeyImpliesGetValueByKeyDefined(l, k)
    lemmaRemoveStrictlySortedNotPresentPreserves(l, k)
  }.ensuring(_ => removeStrictlySorted(l, k) == l)

  // ----------- Lookup -----------------------------------------------------------

  def lookupAt[K, V](t: T[K, V], u: Long, key: K, @ghost pre: Long, s: Long): Option[V] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(u, pre, s))
    decreases(s + 5L)
    t match {
      case n: NNode[List[(K, V)]] =>
        val i = idx(u, s)
        ghostExpr({
          lemmaToChild(u, pre, s)
          lemmaValidChild(n, pre, s, i)
        })
        if (ChampNode.hasData(n, i)) {
          if (ChampNode.dataHash(n, i) == u && ChampNode.dataKey(n, i) == key) Some(ChampNode.dataValue(n, i))
          else None[V]()
        } else if (ChampNode.hasSub(n, i)) {
          lookupAt(ChampNode.subNode(n, i), u, key, childPre(pre, i, s), s - 5L)
        } else None[V]()
      case NLeaf(u2, b) => if (u == u2) bucketGet(b, key) else None[V]()
      case NEmpty() => None[V]()
    }
  }.ensuring(res => res == optBucketGet(getAt(t, u, pre, s), key))

  // ----------- Update -----------------------------------------------------------

  /** A node at (pre, s) over the binding of `key` (of hash `u`) and the bucket `b0` of hash `u0`, as `split`. */
  def splitAt[K, V](u: Long, key: K, v: V, u0: Long, b0: List[(K, V)], @ghost pre: Long, s: Long): NNode[List[(K, V)]] = {
    require(validShift(s) && aligned(pre, s) && inPos(u, pre, s) && inPos(u0, pre, s) && u != u0)
    decreases(s)
    val i1 = idx(u, s)
    val i2 = idx(u0, s)
    ghostExpr({
      lemmaToChild(u, pre, s)
      lemmaToChild(u0, pre, s)
      if (s == 0L) lemmaLastLevel(u, u0, pre)
    })
    if (i1 == i2) {
      val m = splitAt(u, key, v, u0, b0, childPre(pre, i1, s), s - 5L)
      ChampNode.nodeSub(i1, m)
    } else {
      b0 match {
        case Cons((k0, v0), Nil()) => ChampNode.node2(i1, u, key, v, i2, u0, k0, v0)
        case _ => ChampNode.node1Sub(i1, u, key, v, i2, NLeaf(u0, b0))
      }
    }
  }.ensuring(res => res == split(u, Cons((key, v), Nil[(K, V)]()), u0, b0, pre, s))

  @ghost
  def lemmaRemoveKeySize[K, V](l: List[(K, V)], key: K): Unit = {
    decreases(l)
    l match {
      case Cons(hd, tl) => if (hd._1 != key) lemmaRemoveKeySize(tl, key)
      case Nil() => ()
    }
  }.ensuring(_ => removeKey(l, key).size >= l.size - 1)

  /** The trie at (pre, s) of the leaf `(u0, b0)` once `key`, of hash `u`, is bound to `v`. */
  def updatedLeaf[K, V](u0: Long, b0: List[(K, V)], u: Long, key: K, v: V, @ghost pre: Long, s: Long): T[K, V] = {
    require(validPos(s) && aligned(pre, s) && inPos(u0, pre, s) && inPos(u, pre, s))
    ghostExpr(lemmaShape(NLeaf(u0, b0), pre, s))
    if (u == u0) NLeaf(u, bucketUpdated(Some(b0), key, v))
    else splitAt(u, key, v, u0, b0, pre, s)
  }.ensuring(res => valid(res, pre, s) && ((u != u0 || removeKey(b0, key).nonEmpty) ==> isSub(res)) &&
    isStrictlySorted(toList(NLeaf(u0, b0), s)) &&
    toList(res, s) == insertStrictlySorted(toList(NLeaf(u0, b0), s), u,
      bucketUpdated(getValueByKey(toList(NLeaf(u0, b0), s), u), key, v)))

  /** The bindings `l` once the binding of `u` is set to `nb`, or removed if `nb` is `None`. */
  @ghost
  def setList[B](l: List[(Long, B)], u: Long, nb: Option[B]): List[(Long, B)] = {
    require(isStrictlySorted(l))
    nb match {
      case Some(b) => insertStrictlySorted(l, u, b)
      case None() => removeStrictlySorted(l, u)
    }
  }

  /** Replacing the child of `u`'s index by `c2` sets the binding of `u` in the node's bindings as it does in the
    * child's.
    */
  @ghost
  def lemmaNodeSet[B](n: NNode[B], c2: NTrie[B], pre: Long, s: Long, u: Long, nb: Option[B]): Unit = {
    require(validShift(s) && aligned(pre, s) && valid(n, pre, s) && inPos(u, pre, s))
    require(valid(c2, childPre(pre, idx(u, s), s), s - 5L))
    require(isStrictlySorted(toList(child(n, idx(u, s)), s - 5L)) &&
      toList(c2, s - 5L) == setList(toList(child(n, idx(u, s)), s - 5L), u, nb))
    val i = idx(u, s)
    lemmaShape(n, pre, s)
    lemmaValidWithChild(n, pre, s, i, c2)
    lemmaChildShaped(n, pre, s, i)
    lemmaGetRest(n, pre, s, u, 0L)
    lemmaToListRest(n, s)
    lemmaToListRest(withChild(n, i, c2), s)
    nb match {
      case Some(b) => lemmaUpdRest(n, c2, pre, s, u, b, 0L)
      case None() => lemmaRemRest(n, c2, pre, s, u, 0L)
    }
  }.ensuring(_ => valid(withChild(n, idx(u, s), c2), pre, s) && isStrictlySorted(toList(n, s)) &&
    getValueByKey(toList(n, s), u) == getValueByKey(toList(child(n, idx(u, s)), s - 5L), u) &&
    toList(withChild(n, idx(u, s), c2), s) == setList(toList(n, s), u, nb))

  @ghost
  def updList[K, V](l: List[(Long, List[(K, V)])], u: Long, key: K, v: V): List[(Long, List[(K, V)])] = {
    require(isStrictlySorted(l))
    insertStrictlySorted(l, u, bucketUpdated(getValueByKey(l, u), key, v))
  }

  @ghost
  def remList[K, V](l: List[(Long, List[(K, V)])], u: Long, key: K): List[(Long, List[(K, V)])] = {
    require(isStrictlySorted(l))
    setList(l, u, bucketRemoved(getValueByKey(l, u), key))
  }

  def updatedAt[K, V](t: T[K, V], u: Long, key: K, v: V, @ghost pre: Long, s: Long): T[K, V] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(u, pre, s))
    decreases(s + 5L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case n: NNode[List[(K, V)]] =>
        val i = idx(u, s)
        ghostExpr({
          lemmaToChild(u, pre, s)
          lemmaValidChild(n, pre, s, i)
          lemmaShape(child(n, i), childPre(pre, i, s), s - 5L)
        })
        if (ChampNode.hasData(n, i)) {
          val u0 = ChampNode.dataHash(n, i)
          val k0 = ChampNode.dataKey(n, i)
          if (u0 == u && k0 == key) {
            ghostExpr(lemmaNodeSet(n, NLeaf(u, Cons((key, v), Nil[(K, V)]())), pre, s, u, Some(bucketUpdated(getValueByKey(toList(child(n, i), s - 5L), u), key, v))))
            ChampNode.setValue(n, i, u, key, v)
          } else {
            val c2 = updatedLeaf(u0, Cons((k0, ChampNode.dataValue(n, i)), Nil[(K, V)]()), u, key, v, childPre(pre, i, s), s - 5L)
            ghostExpr(lemmaNodeSet(n, c2, pre, s, u, Some(bucketUpdated(getValueByKey(toList(child(n, i), s - 5L), u), key, v))))
            ChampNode.migrateToSub(n, i, c2)
          }
        } else if (ChampNode.hasSub(n, i)) {
          val c2 = updatedAt(ChampNode.subNode(n, i), u, key, v, childPre(pre, i, s), s - 5L)
          ghostExpr(lemmaNodeSet(n, c2, pre, s, u, Some(bucketUpdated(getValueByKey(toList(child(n, i), s - 5L), u), key, v))))
          c2 match {
            case NLeaf(h, Cons((k1, v1), Nil())) => ChampNode.migrateToData(n, i, h, k1, v1)
            case _ => ChampNode.setSub(n, i, c2)
          }
        } else {
          ghostExpr(lemmaNodeSet(n, NLeaf(u, Cons((key, v), Nil[(K, V)]())), pre, s, u, Some(bucketUpdated(getValueByKey(toList(child(n, i), s - 5L), u), key, v))))
          ChampNode.insertValue(n, i, u, key, v)
        }
      case NLeaf(u0, b0) => updatedLeaf(u0, b0, u, key, v, pre, s)
      case NEmpty() => NLeaf(u, Cons((key, v), Nil[(K, V)]()))
    }
  }.ensuring(res => valid(res, pre, s) && !res.isEmpty && isStrictlySorted(toList(t, s)) &&
    toList(res, s) == updList(toList(t, s), u, key, v))

  /** The trie at (pre, s) of the leaf `(u0, b0)` once `key`, of hash `u`, is removed. */
  def removedLeaf[K, V](t: NLeaf[List[(K, V)]], u: Long, key: K, @ghost pre: Long, s: Long): T[K, V] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(u, pre, s))
    if (u == t.key) {
      bucketRemoved(Some(t.value), key) match {
        case Some(b2) => NLeaf(u, b2)
        case None() => NEmpty[List[(K, V)]]()
      }
    } else {
      ghostExpr(lemmaRemoveAbsent(toList(t, s), u))
      t
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t, s)) && toList(res, s) == remList(toList(t, s), u, key))

  /** A node whose only child, `c`, is at `j`, has the bindings of `c`. */
  @ghost
  def lemmaSingle[B](n: NNode[B], j: Long, pre: Long, s: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && valid(n, pre, s) && 0L <= j && j < 32L &&
      n == withChild(emptyNode[B], j, child(n, j)) && (child(n, j) match {
        case NLeaf(_, _) => true
        case _ => false
      }))
    lemmaToListRest(n, s)
    lemmaRestSingle(child(n, j), j, 0L, s)
    lemmaValidChild(n, pre, s, j)
    child(n, j) match {
      case NLeaf(h, _) => lemmaFromChild(h, pre, s, j)
      case _ => ()
    }
  }.ensuring(_ => toList(n, s) == toList(child(n, j), s) && valid(child(n, j), pre, s))

  def removedAt[K, V](t: T[K, V], u: Long, key: K, @ghost pre: Long, s: Long): T[K, V] = {
    require(validPos(s) && aligned(pre, s) && valid(t, pre, s) && inPos(u, pre, s))
    decreases(s + 5L)
    ghostExpr(lemmaShape(t, pre, s))
    t match {
      case n: NNode[List[(K, V)]] =>
        val i = idx(u, s)
        ghostExpr({
          lemmaToChild(u, pre, s)
          lemmaValidChild(n, pre, s, i)
          lemmaShape(child(n, i), childPre(pre, i, s), s - 5L)
        })
        if (ChampNode.hasData(n, i)) {
          if (ChampNode.dataHash(n, i) == u && ChampNode.dataKey(n, i) == key) {
            ghostExpr(lemmaNodeSet(n, NEmpty[List[(K, V)]](), pre, s, u, bucketRemoved(getValueByKey(toList(child(n, i), s - 5L), u), key)))
            val n2 = ChampNode.removeValue(n, i)
            if (ChampNode.isEmptyNode(n2)) {
              ghostExpr(lemmaEmptyNode(n2, s))
              NEmpty[List[(K, V)]]()
            } else n2
          } else {
            ghostExpr({
              lemmaGetRest(n, pre, s, u, 0L)
              lemmaToListRest(n, s)
              val l = toList(n, s)
              getValueByKey(l, u) match {
                case Some(b) => HashMap.lemmaInsertSame(l, u, b)
                case None() => lemmaRemoveAbsent(l, u)
              }
            })
            t
          }
        } else if (ChampNode.hasSub(n, i)) {
          val c2 = removedAt(ChampNode.subNode(n, i), u, key, childPre(pre, i, s), s - 5L)
          ghostExpr(lemmaNodeSet(n, c2, pre, s, u, bucketRemoved(getValueByKey(toList(child(n, i), s - 5L), u), key)))
          c2 match {
            case NEmpty() =>
              val n2 = ChampNode.removeSub(n, i)
              if (ChampNode.isEmptyNode(n2)) {
                ghostExpr(lemmaEmptyNode(n2, s))
                NEmpty[List[(K, V)]]()
              } else n2
            case NLeaf(h, Cons((k1, v1), Nil())) => ChampNode.migrateToData(n, i, h, k1, v1)
            case c2n: NNode[List[(K, V)]] =>
              val j = ChampNode.singleDataIndex(c2n)
              if (j >= 0L) {
                ghostExpr({
                  lemmaSingle(c2n, j, childPre(pre, i, s), s - 5L)
                  lemmaNodeSet(n, child(c2n, j), pre, s, u, bucketRemoved(getValueByKey(toList(child(n, i), s - 5L), u), key))
                })
                ChampNode.migrateToData(n, i, ChampNode.dataHash(c2n, j), ChampNode.dataKey(c2n, j), ChampNode.dataValue(c2n, j))
              } else ChampNode.setSub(n, i, c2n)
            case _ => ChampNode.setSub(n, i, c2)
          }
        } else {
          ghostExpr({
            lemmaNodeSet(n, NEmpty[List[(K, V)]](), pre, s, u, bucketRemoved(getValueByKey(toList(child(n, i), s - 5L), u), key))
            lemmaRemoveAbsent(toList(n, s), u)
          })
          t
        }
      case l: NLeaf[List[(K, V)]] => removedLeaf(l, u, key, pre, s)
      case NEmpty() =>
        ghostExpr(lemmaRemoveAbsent(toList(t, s), u))
        t
    }
  }.ensuring(res => valid(res, pre, s) && isStrictlySorted(toList(t, s)) && toList(res, s) == remList(toList(t, s), u, key))
}
