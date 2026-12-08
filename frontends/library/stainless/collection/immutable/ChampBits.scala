/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.annotation._
import stainless.math.wrapping

/** The positions of a trie on 32-bit hashes that reads them 5 bits at a time, from the top, as a trie of
  * 32-way nodes. The trie's keys are the hashes as unsigned 35-bit numbers (`ukey`): the hash in signed order,
  * shifted left by 3 so that the last level reads its 2 remaining bits with the same arithmetic as the others.
  *
  * A position (pre, s) holds the keys that agree with `pre` on the bits above `s + 4`. A node there splits them
  * on their bits `s` to `s + 4` (`idx`), its child `i` being at position (`childPre(pre, i, s)`, `s - 5`). The
  * root is at (0, 30), and a position with `s = -5` holds a single key.
  */

@library
object ChampBits {
  /** The trie key of a hash. */
  def ukey(h: Int): Long = {
    (h.toLong - Int.MinValue.toLong) << 3
  }.ensuring(res => validKey(res))

  @inline def validKey(u: Long): Boolean = 0L <= u && u < (1L << 35)

  /** The bits of a position's prefix, the bits above `s + 4`. */
  def blockMask(s: Long): Long = {
    require(0L <= s && s <= 30L)
    ~((32L << s) - 1L)
  }

  @inline def validShift(s: Long): Boolean = 0L <= s && s <= 30L && s % 5L == 0L

  /** Whether the shift of a position is valid: that of a node, or -5. */
  @inline def validPos(s: Long): Boolean = validShift(s) || s == -5L

  def inPos(k: Long, pre: Long, s: Long): Boolean = {
    require(validPos(s))
    validKey(k) && (if (s < 0L) k == pre else (k & blockMask(s)) == pre)
  }

  def aligned(pre: Long, s: Long): Boolean = {
    require(validPos(s))
    if (s < 0L) true else (pre & blockMask(s)) == pre
  }

  def idx(k: Long, s: Long): Long = {
    require(validShift(s))
    (k >>> s) & 31L
  }.ensuring(res => 0L <= res && res < 32L)

  def childPre(pre: Long, i: Long, s: Long): Long = {
    require(validShift(s) && 0L <= i && i < 32L)
    pre | (i << s)
  }

  /** A key of a position is in the position of its child. */
  @ghost
  def lemmaToChild(k: Long, pre: Long, s: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && inPos(k, pre, s))
  }.ensuring(_ => aligned(childPre(pre, idx(k, s), s), s - 5L) && inPos(k, childPre(pre, idx(k, s), s), s - 5L))

  /** A key of the position of a child is in the position of its parent, with the child's index. */
  @ghost
  def lemmaFromChild(k: Long, pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && 0L <= i && i < 32L && inPos(k, childPre(pre, i, s), s - 5L))
  }.ensuring(_ => inPos(k, pre, s) && idx(k, s) == i)

  @ghost
  def lemmaChildAligned(pre: Long, s: Long, i: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && 0L <= i && i < 32L)
  }.ensuring(_ => aligned(childPre(pre, i, s), s - 5L))

  /** The keys of a position are ordered as their indices. */
  @ghost
  def lemmaOrdered(a: Long, b: Long, pre: Long, s: Long): Unit = {
    require(validShift(s) && aligned(pre, s) && inPos(a, pre, s) && inPos(b, pre, s) && idx(a, s) < idx(b, s))
  }.ensuring(_ => a < b)

  /** Two different keys of a position at the last level differ in their index. */
  @ghost
  def lemmaLastLevel(a: Long, b: Long, pre: Long): Unit = {
    require(aligned(pre, 0L) && inPos(a, pre, 0L) && inPos(b, pre, 0L) && a != b)
  }.ensuring(_ => idx(a, 0L) != idx(b, 0L))

  @ghost
  def lemmaRoot(k: Long): Unit = {
    require(validKey(k))
  }.ensuring(_ => aligned(0L, 30L) && inPos(k, 0L, 30L))
}
