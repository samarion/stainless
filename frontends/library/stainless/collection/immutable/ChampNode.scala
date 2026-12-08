/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.annotation._
import stainless.collection._
import java.lang.System.arraycopy

/** The runtime layout of the nodes of a trie of buckets, `NTrie[List[(K, V)]]`, which is that of Scala's
  * `BitmapIndexedMapNode`: a child that is a leaf with a single binding is stored inline, its key and value in
  * `content` and its hash in `hashes` (as an `Int`, like Scala's `originalHashes`), with its bit in `dataMap`; any other non-empty child (a node, or a leaf
  * whose bucket holds several bindings, which plays the part of Scala's `HashCollisionMapNode`) is stored at the end
  * of `content`, in reverse order, with its bit in `nodeMap`. The index of a child in either part is the number of
  * bits of the bitmap below its own.
  *
  * The operations are trusted (`@extern`), and adapted from those of `BitmapIndexedMapNode`. Each is specified on
  * the ghost list of children `cs`.
  */
@library
object ChampNode {
  import NTrie.{child, withChild, emptyNode}

  /** Whether a child is stored inline. */
  @ghost
  def inlined[K, V](c: NTrie[List[(K, V)]]): Boolean = c match {
    case NLeaf(_, Cons(_, Nil())) => true
    case _ => false
  }

  /** Whether a child is stored at the end of `content`. */
  @ghost
  def isSub[K, V](c: NTrie[List[(K, V)]]): Boolean = !c.isEmpty && !inlined(c)

  @ignore
  private def bit(i: Long): Int = 1 << i.toInt

  @ignore
  private def index(bitmap: Int, i: Long): Int = Integer.bitCount(bitmap & (bit(i) - 1))

  @ignore
  private def make[K, V](dataMap: Int, nodeMap: Int, content: Array[AnyRef], hashes: Array[Int]): NNode[List[(K, V)]] = {
    val n = new NNode[List[(K, V)]](null)
    n.dataMap = dataMap
    n.nodeMap = nodeMap
    n.content = content
    n.hashes = hashes
    n
  }

  /** A key of the trie (35 bits, the low three zero, see `ChampBits.ukey`) as the `Int` stored in `hashes`, and back. */
  @ignore @inline private def enc(h: Long): Int = (h >>> 3).toInt
  @ignore @inline private def dec(x: Int): Long = (x.toLong & 0xffffffffL) << 3

  @ignore
  private def insertHash(as: Array[Int], ix: Int, h: Long): Array[Int] = {
    val res = new Array[Int](as.length + 1)
    arraycopy(as, 0, res, 0, ix)
    res(ix) = enc(h)
    arraycopy(as, ix, res, ix + 1, as.length - ix)
    res
  }

  @ignore
  private def removeHash(as: Array[Int], ix: Int): Array[Int] = {
    val res = new Array[Int](as.length - 1)
    arraycopy(as, 0, res, 0, ix)
    arraycopy(as, ix + 1, res, ix, as.length - ix - 1)
    res
  }

  // ----------- Accessors ----------------------------------------------------

  @pure @extern
  def hasData[K, V](n: NNode[List[(K, V)]], i: Long): Boolean = {
    require(0L <= i && i < 32L)
    (n.dataMap & bit(i)) != 0
  }.ensuring(res => res == inlined(child(n, i)))

  @pure @extern
  def hasSub[K, V](n: NNode[List[(K, V)]], i: Long): Boolean = {
    require(0L <= i && i < 32L)
    (n.nodeMap & bit(i)) != 0
  }.ensuring(res => res == isSub(child(n, i)))

  @pure @extern
  def dataHash[K, V](n: NNode[List[(K, V)]], i: Long): Long = {
    require(0L <= i && i < 32L && inlined(child(n, i)))
    dec(n.hashes(index(n.dataMap, i)))
  }.ensuring(res => child(n, i) match {
    case NLeaf(h, _) => res == h
    case _ => false
  })

  @pure @extern
  def dataKey[K, V](n: NNode[List[(K, V)]], i: Long): K = {
    require(0L <= i && i < 32L && inlined(child(n, i)))
    n.content(2 * index(n.dataMap, i)).asInstanceOf[K]
  }.ensuring(res => child(n, i) match {
    case NLeaf(_, Cons(p, Nil())) => res == p._1
    case _ => false
  })

  @pure @extern
  def dataValue[K, V](n: NNode[List[(K, V)]], i: Long): V = {
    require(0L <= i && i < 32L && inlined(child(n, i)))
    n.content(2 * index(n.dataMap, i) + 1).asInstanceOf[V]
  }.ensuring(res => child(n, i) match {
    case NLeaf(_, Cons(p, Nil())) => res == p._2
    case _ => false
  })

  @pure @extern
  def subNode[K, V](n: NNode[List[(K, V)]], i: Long): NTrie[List[(K, V)]] = {
    require(0L <= i && i < 32L && isSub(child(n, i)))
    n.content(n.content.length - 1 - index(n.nodeMap, i)).asInstanceOf[NTrie[List[(K, V)]]]
  }.ensuring(res => res == child(n, i))

  // ----------- Updates (Scala's copyAnd* methods) ----------------------------

  /** `copyAndInsertValue`: an empty child becomes an inline binding. */
  @pure @extern
  def insertValue[K, V](n: NNode[List[(K, V)]], i: Long, h: Long, k: K, v: V): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && child(n, i).isEmpty)
    val dataIx = index(n.dataMap, i)
    val idx = 2 * dataIx
    val src = n.content
    val dst = new Array[AnyRef](src.length + 2)
    arraycopy(src, 0, dst, 0, idx)
    dst(idx) = k.asInstanceOf[AnyRef]
    dst(idx + 1) = v.asInstanceOf[AnyRef]
    arraycopy(src, idx, dst, idx + 2, src.length - idx)
    make(n.dataMap | bit(i), n.nodeMap, dst, insertHash(n.hashes, dataIx, h))
  }.ensuring(res => res == withChild(n, i, NLeaf(h, Cons((k, v), Nil[(K, V)]()))))

  /** `copyAndSetValue`: an inline binding of hash `h` becomes the binding of `k` to `v`. */
  @pure @extern
  def setValue[K, V](n: NNode[List[(K, V)]], i: Long, h: Long, k: K, v: V): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && inlined(child(n, i)) && (child(n, i) match {
      case NLeaf(h2, _) => h2 == h
      case _ => false
    }))
    val idx = 2 * index(n.dataMap, i)
    val src = n.content
    val dst = new Array[AnyRef](src.length)
    arraycopy(src, 0, dst, 0, src.length)
    dst(idx) = k.asInstanceOf[AnyRef]
    dst(idx + 1) = v.asInstanceOf[AnyRef]
    make(n.dataMap, n.nodeMap, dst, n.hashes)
  }.ensuring(res => res == withChild(n, i, NLeaf(h, Cons((k, v), Nil[(K, V)]()))))

  /** `copyAndRemoveValue`: an inline binding becomes an empty child. */
  @pure @extern
  def removeValue[K, V](n: NNode[List[(K, V)]], i: Long): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && inlined(child(n, i)))
    val dataIx = index(n.dataMap, i)
    val idx = 2 * dataIx
    val src = n.content
    val dst = new Array[AnyRef](src.length - 2)
    arraycopy(src, 0, dst, 0, idx)
    arraycopy(src, idx + 2, dst, idx, src.length - idx - 2)
    make(n.dataMap ^ bit(i), n.nodeMap, dst, removeHash(n.hashes, dataIx))
  }.ensuring(res => res == withChild(n, i, NEmpty[List[(K, V)]]()))

  /** `copyAndSetNode`: a child stored at the end of `content` is replaced by another. */
  @pure @extern
  def setSub[K, V](n: NNode[List[(K, V)]], i: Long, c: NTrie[List[(K, V)]]): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && isSub(child(n, i)) && isSub(c))
    val idx = n.content.length - 1 - index(n.nodeMap, i)
    val src = n.content
    val dst = new Array[AnyRef](src.length)
    arraycopy(src, 0, dst, 0, src.length)
    dst(idx) = c
    make(n.dataMap, n.nodeMap, dst, n.hashes)
  }.ensuring(res => res == withChild(n, i, c))

  /** A child stored at the end of `content` becomes an empty child. Scala never needs it, as it never leaves a
    * sub-node empty.
    */
  @pure @extern
  def removeSub[K, V](n: NNode[List[(K, V)]], i: Long): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && isSub(child(n, i)))
    val idx = n.content.length - 1 - index(n.nodeMap, i)
    val src = n.content
    val dst = new Array[AnyRef](src.length - 1)
    arraycopy(src, 0, dst, 0, idx)
    arraycopy(src, idx + 1, dst, idx, src.length - idx - 1)
    make(n.dataMap, n.nodeMap ^ bit(i), dst, n.hashes)
  }.ensuring(res => res == withChild(n, i, NEmpty[List[(K, V)]]()))

  /** `copyAndMigrateFromInlineToNode`: an inline binding is replaced by a child stored at the end of `content`. */
  @pure @extern
  def migrateToSub[K, V](n: NNode[List[(K, V)]], i: Long, c: NTrie[List[(K, V)]]): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && inlined(child(n, i)) && isSub(c))
    val dataIx = index(n.dataMap, i)
    val idxOld = 2 * dataIx
    val idxNew = n.content.length - 2 - index(n.nodeMap, i)
    val src = n.content
    val dst = new Array[AnyRef](src.length - 2 + 1)
    arraycopy(src, 0, dst, 0, idxOld)
    arraycopy(src, idxOld + 2, dst, idxOld, idxNew - idxOld)
    dst(idxNew) = c
    arraycopy(src, idxNew + 2, dst, idxNew + 1, src.length - idxNew - 2)
    make(n.dataMap ^ bit(i), n.nodeMap | bit(i), dst, removeHash(n.hashes, dataIx))
  }.ensuring(res => res == withChild(n, i, c))

  /** `copyAndMigrateFromNodeToInline`: a child stored at the end of `content` is replaced by an inline binding. */
  @pure @extern
  def migrateToData[K, V](n: NNode[List[(K, V)]], i: Long, h: Long, k: K, v: V): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && isSub(child(n, i)))
    val idxOld = n.content.length - 1 - index(n.nodeMap, i)
    val dataIxNew = index(n.dataMap, i)
    val idxNew = 2 * dataIxNew
    val src = n.content
    val dst = new Array[AnyRef](src.length - 1 + 2)
    arraycopy(src, 0, dst, 0, idxNew)
    dst(idxNew) = k.asInstanceOf[AnyRef]
    dst(idxNew + 1) = v.asInstanceOf[AnyRef]
    arraycopy(src, idxNew, dst, idxNew + 2, idxOld - idxNew)
    arraycopy(src, idxOld + 1, dst, idxOld + 2, src.length - idxOld - 1)
    make(n.dataMap | bit(i), n.nodeMap ^ bit(i), dst, insertHash(n.hashes, dataIxNew, h))
  }.ensuring(res => res == withChild(n, i, NLeaf(h, Cons((k, v), Nil[(K, V)]()))))

  // ----------- Constructors (as in Scala's mergeTwoKeyValPairs) ---------------

  /** A node with two inline bindings, at different indices. */
  @pure @extern
  def node2[K, V](i1: Long, h1: Long, k1: K, v1: V, i2: Long, h2: Long, k2: K, v2: V): NNode[List[(K, V)]] = {
    require(0L <= i1 && i1 < 32L && 0L <= i2 && i2 < 32L && i1 != i2)
    if (i1 < i2)
      make(bit(i1) | bit(i2), 0, Array[AnyRef](k1.asInstanceOf[AnyRef], v1.asInstanceOf[AnyRef], k2.asInstanceOf[AnyRef], v2.asInstanceOf[AnyRef]), Array(enc(h1), enc(h2)))
    else
      make(bit(i1) | bit(i2), 0, Array[AnyRef](k2.asInstanceOf[AnyRef], v2.asInstanceOf[AnyRef], k1.asInstanceOf[AnyRef], v1.asInstanceOf[AnyRef]), Array(enc(h2), enc(h1)))
  }.ensuring(res => res == withChild(withChild(emptyNode[List[(K, V)]], i2, NLeaf(h2, Cons((k2, v2), Nil[(K, V)]()))),
    i1, NLeaf(h1, Cons((k1, v1), Nil[(K, V)]()))))

  /** A node with an inline binding at `i1` and a child stored at the end of `content` at `i2`. */
  @pure @extern
  def node1Sub[K, V](i1: Long, h1: Long, k1: K, v1: V, i2: Long, c2: NTrie[List[(K, V)]]): NNode[List[(K, V)]] = {
    require(0L <= i1 && i1 < 32L && 0L <= i2 && i2 < 32L && i1 != i2 && isSub(c2))
    make(bit(i1), bit(i2), Array[AnyRef](k1.asInstanceOf[AnyRef], v1.asInstanceOf[AnyRef], c2), Array(enc(h1)))
  }.ensuring(res => res == withChild(withChild(emptyNode[List[(K, V)]], i2, c2), i1, NLeaf(h1, Cons((k1, v1), Nil[(K, V)]()))))

  /** A node whose only child, stored at the end of `content`, is at `i`. */
  @pure @extern
  def nodeSub[K, V](i: Long, c: NTrie[List[(K, V)]]): NNode[List[(K, V)]] = {
    require(0L <= i && i < 32L && isSub(c))
    make(0, bit(i), Array[AnyRef](c), new Array[Int](0))
  }.ensuring(res => res == withChild(emptyNode[List[(K, V)]], i, c))

  /** Whether a node has no children. */
  @pure @extern
  def isEmptyNode[K, V](n: NNode[List[(K, V)]]): Boolean = {
    n.dataMap == 0 && n.nodeMap == 0
  }.ensuring(res => res == NTrie.isEmptyNode(n))

  /** The index of the only child of `n` if it is an inline binding, and -1 otherwise. A sub-node left with a
    * single binding is inlined in its parent, as in Scala's `removed`.
    */
  @pure @extern
  def singleDataIndex[K, V](n: NNode[List[(K, V)]]): Long = {
    if (n.nodeMap == 0 && Integer.bitCount(n.dataMap) == 1) Integer.numberOfTrailingZeros(n.dataMap).toLong else -1L
  }.ensuring(res => res == -1L || (0L <= res && res < 32L && inlined(child(n, res)) &&
    n == withChild(emptyNode[List[(K, V)]], res, child(n, res))))
}
