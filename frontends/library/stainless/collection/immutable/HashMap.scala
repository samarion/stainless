/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.annotation._
import stainless.collection._
import stainless.lang.StaticChecks._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.proof.check
import stainless.math.wrapping
import HashMapLemmas._
import ChampBits.{validPos, validShift, validKey}

/** A persistent hash map: a trie on the hashes of the keys (`NTrie`), whose leaves hold the bindings of the keys
  * that share a hash. `empty` mixes the hashes it is given (`MixedHash`), so that the trie stays shallow.
  *
  * Its specification is `map`, the `ListMap` of its bindings. The lemmas of `HashMapLemmas` relate it to the
  * buckets, as a `ListLongMap` from hashes: the trie of buckets has that `ListLongMap` as its model.
  */
@library
case class HashMap[K, V](root: NTrie[List[(K, V)]], hashF: MixedHash[K]) {

  @ghost
  def valid: Boolean =
    NTrie.validRoot(root) && TupleListOps.isStrictlySorted(NTrie.toList(root)) &&
    NTrie.toList(root).forall((k, v) => noDuplicateKeys(v)) &&
    allKeysSameHashInMap(ListLongMap(NTrie.toList(root)), hashF)

  /** The buckets, by hash. */
  @ghost
  def lm: ListLongMap[List[(K, V)]] = {
    require(valid)
    ListLongMap(NTrie.toList(root))
  }

  @ghost
  def map: ListMap[K, V] = {
    require(valid)
    extractMap(lm.toList)
  }

  def contains(key: K): Boolean = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
      if (map.contains(key)) {
        lemmaInGenericMapThenInLongMap(lm, key, hashF)
      } else if (lm.contains(hash) && getPair(lm.apply(hash), key).isDefined) {
        lemmaInLongMapThenInGenericMap(lm, key, hashF)
        check(false)
      }
    })
    ghostExpr(HashMap.lemmaLookup(root, hash, key))
    ChampOps.lookupAt(root, hash, key, 0L, 30L).isDefined
  }.ensuring(res => res == map.contains(key))

  def get(key: K): Option[V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
      if (map.contains(key)) {
        lemmaInGenericMapThenInLongMap(lm, key, hashF)
        lemmaGetPairGetSameValueAsMap(lm, key, getPair(lm.apply(hash), key).get._2, hashF)
      } else if (lm.contains(hash) && getPair(lm.apply(hash), key).isDefined) {
        lemmaInLongMapThenInGenericMap(lm, key, hashF)
        check(false)
      }
    })
    ghostExpr(HashMap.lemmaLookup(root, hash, key))
    ChampOps.lookupAt(root, hash, key, 0L, 30L)
  }.ensuring(res => res == map.get(key))

  def updated(key: K, v: V): HashMap[K, V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
    })
    ghostExpr(ChampBits.lemmaRoot(hash))
    val res = HashMap(ChampOps.updatedAt(root, hash, key, v, 0L, 30L), hashF)
    ghostExpr({
      @ghost val current = TupleListOps.getValueByKey(NTrie.toList(root), hash)
      current match {
        case Some(bucket) => HashMap.lemmaBucketOf(NTrie.toList(root), hash, bucket, hashF)
        case None() => HashMap.lemmaGetContains(lm, hash)
      }
      @ghost val contained = current match {
        case Some(bucket) => getPair(bucket, key).isDefined
        case None() => false
      }
      @ghost val newBucket = current match {
        case Some(bucket) =>
          if (contained) Cons((key, v), removePairForKey(bucket, key)) else Cons((key, v), bucket)
        case None() => Cons((key, v), Nil[(K, V)]())
      }
      current match {
        case Some(bucket) => HashMap.lemmaRemoveKey(bucket, key)
        case None() => ()
      }
      check(HashMap.bucketUpdated(current, key, v) == newBucket)
      check(NTrie.toList(res.root) == TupleListOps.insertStrictlySorted(NTrie.toList(root), hash, newBucket))
      @ghost val oldMap = map
      @ghost val oldLm = lm
      check(contained == contains(key))
      HashMap.lemmaGetContains(oldLm, hash)
      if (oldLm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(oldLm.toList, hash, oldLm.apply(hash))
        ListSpecs.forallContained(oldLm.toList, (k, v) => noDuplicateKeys(v), (hash, oldLm.apply(hash)))
        lemmaInLongMapAllKeySameHashThenForTuple(oldLm.toList, hash, oldLm.apply(hash), hashF)
      }
      if (contained) {
        val currentBucket = oldLm.apply(hash)
        lemmaRemovePairForKeyPreservesHash(currentBucket, key, hash, hashF)
        lemmaRemovePairForKeyPreservesNoDuplicateKeys(currentBucket, key)
        check(noDuplicateKeys(newBucket))
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToUpdateAnExistingKeyUpdateThisKeyInGenMap(oldLm, hash, newBucket, key, v, hashF)
        check(res.lm == oldLm + (hash, newBucket))
        check(res.map.eq(oldMap + (key, v)))
      } else {
        current match {
          case Some(bucket) =>
            check(newBucket == Cons((key, v), bucket))
            HashMap.lemmaSameHashCons(key, v, bucket, hash, hashF)
          case None() =>
            check(newBucket == Cons((key, v), Nil[(K, V)]()))
            HashMap.lemmaSameHashCons(key, v, Nil[(K, V)](), hash, hashF)
        }
        check(noDuplicateKeys(newBucket))
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToUpdateANewKeyUpdateThisKeyInGenMap(oldLm, hash, newBucket, key, v, hashF)
        check(res.lm == oldLm + (hash, newBucket))
        check(res.map.eq(oldMap + (key, v)))
      }
    })
    res
  }.ensuring(res => res.valid && res.map.eq(map + (key, v)))

  def removed(key: K): HashMap[K, V] = {
    require(valid)
    val hash = hashF.hash(key)
    ghostExpr({
      HashMap.lemmaGetContains(lm, hash)
      if (lm.contains(hash)) {
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, hash, lm.apply(hash))
        ListSpecs.forallContained(lm.toList, (k, v) => noDuplicateKeys(v), (hash, lm.apply(hash)))
      }
    })
    // A bucket left empty is removed from the trie
    ghostExpr(ChampBits.lemmaRoot(hash))
    val res = HashMap(ChampOps.removedAt(root, hash, key, 0L, 30L), hashF)
    ghostExpr({
      @ghost val current = TupleListOps.getValueByKey(NTrie.toList(root), hash)
      check(NTrie.toList(res.root) == ChampOps.remList(NTrie.toList(root), hash, key))
      current match {
        case Some(bucket) => HashMap.lemmaBucketOf(NTrie.toList(root), hash, bucket, hashF)
        case None() => ()
      }
      @ghost val contained = current match {
        case Some(bucket) => getPair(bucket, key).isDefined
        case None() => false
      }
      check(contained == contains(key))
      if (!contained) {
        current match {
          case Some(bucket) =>
            HashMap.lemmaBucketRemovedAbsent(bucket, key)
            HashMap.lemmaInsertSame(NTrie.toList(root), hash, bucket)
            check(ChampOps.remList(NTrie.toList(root), hash, key) ==
              TupleListOps.insertStrictlySorted(NTrie.toList(root), hash, bucket))
          case None() =>
            if (TupleListOps.containsKey(NTrie.toList(root), hash))
              TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(NTrie.toList(root), hash)
            TupleListOps.lemmaRemoveStrictlySortedNotPresentPreserves(NTrie.toList(root), hash)
            check(ChampOps.remList(NTrie.toList(root), hash, key) ==
              TupleListOps.removeStrictlySorted(NTrie.toList(root), hash))
        }
        check(NTrie.toList(res.root) == NTrie.toList(root))
        lemmaRemoveNotContainedDoesNotChange(lm, key, hashF)
      } else {
        @ghost val currentBucket = current.get
        @ghost val newBucket = removePairForKey(currentBucket, key)
        HashMap.lemmaRemoveKey(currentBucket, key)
        check(currentBucket.nonEmpty && HashMap.removeKey(currentBucket, key) == newBucket)
        check(HashMap.bucketRemoved(current, key) == (newBucket match {
          case Nil() => None[List[(K, V)]]()
          case _ => Some(newBucket)
        }))
        @ghost val oldMap = map
        @ghost val oldLm = lm
        HashMap.lemmaGetContains(oldLm, hash)
        TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(oldLm.toList, hash, oldLm.apply(hash))
        ListSpecs.forallContained(oldLm.toList, (k, v) => noDuplicateKeys(v), (hash, oldLm.apply(hash)))
        lemmaInLongMapAllKeySameHashThenForTuple(oldLm.toList, hash, currentBucket, hashF)
        lemmaRemovePairForKeyPreservesNoDuplicateKeys(currentBucket, key)
        lemmaRemovePairForKeyPreservesHash(currentBucket, key, hash, hashF)
        lemmaChangeOneBucketByAValidOnePreservesForallNoDuplicatesAndHash(oldLm, hash, newBucket, hashF)
        lemmaChangeOneBucketToRemoveAKeyRemoveThisKeyInGenMap(oldLm, hash, newBucket, key, hashF)
        if (newBucket.isEmpty) {
          HashMap.lemmaEmptyBucketIsRemoval(oldLm.toList, hash)
          ListLongMapLemmas.removeValidProp(oldLm, (k, v) => allKeysSameHash(v, k, hashF), hash)
          check(res.lm == oldLm - hash)
          check(res.map == extractMap((oldLm + (hash, newBucket)).toList))
        } else {
          check(res.lm == oldLm + (hash, newBucket))
        }
        check(res.map.eq(oldMap - key))
      }
    })
    res
  }.ensuring(res => res.valid && res.map.eq(map - key))

  /** The bindings, in the order of `map`. */
  def toList: List[(K, V)] = {
    require(valid)
    ghostExpr(HashMap.lemmaExtractMapFlat(NTrie.toList(root), hashF))
    HashMap.bindingsAt(root, Nil[(K, V)](), 30L)
  }.ensuring(res => res == map.toList)

  /** The number of bindings, in time linear in it. */
  def size: BigInt = {
    require(valid)
    ghostExpr({
      HashMap.lemmaExtractMapFlat(NTrie.toList(root), hashF)
      HashMap.lemmaFlatSize(NTrie.toList(root), Nil[(K, V)]())
    })
    HashMap.sizeAt(root, 30L)
  }.ensuring(res => res == map.toList.size)
}

/** The hash of the trie: the given hash, folded to 32 bits and spread by Scala's `improve` (as Scala's `HashMap`
  * does with `##`), then reversed, as a key of the trie (`ChampBits.ukey`). The trie then reads the bits of `improve`
  * in the order Scala's does. Only performance depends on it: the map is correct for
  * any hash.
  */
@library
case class MixedHash[K](underlying: Hashable[K]) extends Hashable[K] {
  @pure
  def hash(k: K): Long = MixedHash.mix(underlying.hash(k))
}

@library
object MixedHash {
  /** Folds `h` to 32 bits, mixes them as `scala.collection.Hashing.improve`, and reverses them: the trie reads the
    * hash from its top bits, and Scala's from its bottom bits, which `improve` spreads best. The trie's correctness
    * does not depend on the result, so it runs as plain JVM arithmetic.
    */
  @pure @extern
  def scramble(h: Long): Int = {
    val x = (h ^ (h >>> 32)).toInt
    var y = x + ~(x << 9)
    y = y ^ (y >>> 14)
    y = y + (y << 4)
    Integer.reverse(y ^ (y >>> 10))
  }

  def mix(h: Long): Long = {
    ChampBits.ukey(scramble(h))
  }.ensuring(res => validKey(res))
}

@library
object HashMap {

  // ----------- Iteration -------------------------------------------------------

  /** The bindings of a bucket in reverse order, before `acc`: the order in which `extractMap` adds them. */
  def revApp[K, V](b: List[(K, V)], acc: List[(K, V)]): List[(K, V)] = {
    decreases(b)
    b match {
      case Cons(p, t) => revApp(t, Cons(p, acc))
      case Nil() => acc
    }
  }

  /** The bindings of buckets, in the order of `extractMap`, before `acc`. */
  @ghost
  def flat[K, V](l: List[(Long, List[(K, V)])], acc: List[(K, V)]): List[(K, V)] = {
    decreases(l)
    l match {
      case Cons((_, b), tl) => revApp(b, flat(tl, acc))
      case Nil() => acc
    }
  }

  @ghost
  def lemmaFlatConcat[K, V](l1: List[(Long, List[(K, V)])], l2: List[(Long, List[(K, V)])], acc: List[(K, V)]): Unit = {
    decreases(l1)
    l1 match {
      case Cons(_, t) => lemmaFlatConcat(t, l2, acc)
      case Nil() => ()
    }
  }.ensuring(_ => flat(l1 ++ l2, acc) == flat(l1, flat(l2, acc)))

  /** The bindings of the buckets of `t`, a trie at a position of shift `s`, before `acc`. */
  def bindingsAt[K, V](t: NTrie[List[(K, V)]], acc: List[(K, V)], s: Long): List[(K, V)] = {
    require(validPos(s))
    decreases(s + 5L, BigInt(34))
    t match {
      case NEmpty() => acc
      case NLeaf(_, b) => revApp(b, acc)
      case n: NNode[List[(K, V)]] => if (validShift(s)) bindingsFrom(n, 0L, acc, s) else acc
    }
  }.ensuring(res => res == flat(NTrie.toList(t, s), acc))

  /** The bindings of the bucket of the child `i` of `n`, before `acc`. */
  def bindingsChild[K, V](n: NNode[List[(K, V)]], i: Long, acc: List[(K, V)], s: Long): List[(K, V)] = {
    require(validShift(s) && 0L <= i && i < 32L)
    decreases(s + 5L, BigInt(0))
    if (ChampNode.hasData(n, i)) Cons((ChampNode.dataKey(n, i), ChampNode.dataValue(n, i)), acc)
    else if (ChampNode.hasSub(n, i)) bindingsAt(ChampNode.subNode(n, i), acc, s - 5L)
    else acc
  }.ensuring(res => res == flat(NTrie.toList(NTrie.child(n, i), s - 5L), acc))

  /** The bindings of the buckets of the children `i` to 31 of `n`, before `acc`. */
  def bindingsFrom[K, V](n: NNode[List[(K, V)]], i: Long, acc: List[(K, V)], s: Long): List[(K, V)] = {
    require(validShift(s) && 0L <= i && i < 32L)
    decreases(s + 5L, BigInt(32) - BigInt(i))
    if (i == 31L) bindingsChild(n, 31L, acc, s)
    else {
      val rest = bindingsFrom(n, i + 1L, acc, s)
      ghostExpr(lemmaFlatConcat(NTrie.toList(NTrie.child(n, i), s - 5L), NTrie.restFrom(n, i + 1L, s), acc))
      bindingsChild(n, i, rest, s)
    }
  }.ensuring(res => res == flat(NTrie.restFrom(n, i, s), acc))

  @ghost
  def bucketsSize[K, V](l: List[(Long, List[(K, V)])]): BigInt = {
    decreases(l)
    l match {
      case Cons((_, b), tl) => b.size + bucketsSize(tl)
      case Nil() => BigInt(0)
    }
  }

  @ghost
  def lemmaBucketsSizeConcat[K, V](l1: List[(Long, List[(K, V)])], l2: List[(Long, List[(K, V)])]): Unit = {
    decreases(l1)
    l1 match {
      case Cons(_, t) => lemmaBucketsSizeConcat(t, l2)
      case Nil() => ()
    }
  }.ensuring(_ => bucketsSize(l1 ++ l2) == bucketsSize(l1) + bucketsSize(l2))

  /** The number of bindings in the buckets of `t`. */
  def sizeAt[K, V](t: NTrie[List[(K, V)]], s: Long): BigInt = {
    require(validPos(s))
    decreases(s + 5L, BigInt(34))
    t match {
      case NEmpty() => BigInt(0)
      case NLeaf(_, b) => b.size
      case n: NNode[List[(K, V)]] => if (validShift(s)) sizeFrom(n, 0L, s) else BigInt(0)
    }
  }.ensuring(res => res == bucketsSize(NTrie.toList(t, s)))

  def sizeChild[K, V](n: NNode[List[(K, V)]], i: Long, s: Long): BigInt = {
    require(validShift(s) && 0L <= i && i < 32L)
    decreases(s + 5L, BigInt(0))
    if (ChampNode.hasData(n, i)) BigInt(1)
    else if (ChampNode.hasSub(n, i)) sizeAt(ChampNode.subNode(n, i), s - 5L)
    else BigInt(0)
  }.ensuring(res => res == bucketsSize(NTrie.toList(NTrie.child(n, i), s - 5L)))

  def sizeFrom[K, V](n: NNode[List[(K, V)]], i: Long, s: Long): BigInt = {
    require(validShift(s) && 0L <= i && i < 32L)
    decreases(s + 5L, BigInt(32) - BigInt(i))
    if (i == 31L) sizeChild(n, 31L, s)
    else {
      ghostExpr(lemmaBucketsSizeConcat(NTrie.toList(NTrie.child(n, i), s - 5L), NTrie.restFrom(n, i + 1L, s)))
      sizeChild(n, i, s) + sizeFrom(n, i + 1L, s)
    }
  }.ensuring(res => res == bucketsSize(NTrie.restFrom(n, i, s)))

  @ghost
  def lemmaRevAppSize[K, V](b: List[(K, V)], acc: List[(K, V)]): Unit = {
    decreases(b)
    b match {
      case Cons(p, t) => lemmaRevAppSize(t, Cons(p, acc))
      case Nil() => ()
    }
  }.ensuring(_ => revApp(b, acc).size == b.size + acc.size)

  @ghost
  def lemmaFlatSize[K, V](l: List[(Long, List[(K, V)])], acc: List[(K, V)]): Unit = {
    decreases(l)
    l match {
      case Cons((_, b), tl) =>
        lemmaFlatSize(tl, acc)
        lemmaRevAppSize(b, flat(tl, acc))
      case Nil() => ()
    }
  }.ensuring(_ => flat(l, acc).size == bucketsSize(l) + acc.size)

  /** Whether no key of `b` is in `acc`. */
  @ghost
  def noneIn[K, V](b: List[(K, V)], acc: ListMap[K, V]): Boolean = {
    decreases(b)
    b match {
      case Cons(p, t) => !acc.contains(p._1) && noneIn(t, acc)
      case Nil() => true
    }
  }

  /** Adding the bindings of a bucket whose keys are new prepends them, in reverse. */
  @ghost
  def lemmaAddBucket[K, V](b: List[(K, V)], acc: ListMap[K, V]): Unit = {
    require(noDuplicateKeys(b) && noneIn(b, acc))
    decreases(b)
    b match {
      case Cons((k, v), t) =>
        check(!acc.contains(k) && noneIn(t, acc) && !HashMapLemmas.containsKey(t, k) && noDuplicateKeys(t))
        check((acc + (k, v)).toList == Cons((k, v), acc.toList))
        lemmaAddStillNotContains(t, acc, k, v)
        lemmaAddBucket(t, acc + (k, v))
      case Nil() => ()
    }
  }.ensuring(_ => addToMapMapFromBucket(b, acc).toList == revApp(b, acc.toList))

  @ghost
  def lemmaAddStillNotContains[K, V](t: List[(K, V)], acc: ListMap[K, V], k: K, v: V): Unit = {
    require(noneIn(t, acc) && !HashMapLemmas.containsKey(t, k))
    decreases(t)
    t match {
      case Cons(p, tl) =>
        check(p._1 != k && !acc.contains(p._1))
        ListMapLemmas.addStillNotContains(acc, k, v, p._1)
        lemmaAddStillNotContains(tl, acc, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => noneIn(t, acc + (k, v)))

  /** The keys of a bucket of hash `h` are not in the map of buckets of other hashes. */
  @ghost
  def lemmaBucketNotInTail[K, V](b: List[(K, V)], h: Long, tl: List[(Long, List[(K, V)])], hashF: Hashable[K]): Unit = {
    require(TupleListOps.isStrictlySorted(tl) && tl.forall((k, v) => noDuplicateKeys(v)))
    require(allKeysSameHashInMap(ListLongMap(tl), hashF) && allKeysSameHash(b, h, hashF))
    require(!TupleListOps.containsKey(tl, h))
    decreases(b)
    b match {
      case Cons(p, t) =>
        check(hashF.hash(p._1) == h && allKeysSameHash(t, h, hashF))
        if (extractMap(tl).contains(p._1)) {
          lemmaInGenMapThenLongMapContainsHash(ListLongMap(tl), p._1, hashF)
          check(TupleListOps.containsKey(tl, hashF.hash(p._1)))
          check(false)
        }
        lemmaBucketNotInTail(t, h, tl, hashF)
      case Nil() => ()
    }
  }.ensuring(_ => noneIn(b, extractMap(tl)))

  /** `extractMap` lists the bindings of the buckets, each in reverse. */
  @ghost
  def lemmaExtractMapFlat[K, V](l: List[(Long, List[(K, V)])], hashF: Hashable[K]): Unit = {
    require(TupleListOps.isStrictlySorted(l) && l.forall((k, v) => noDuplicateKeys(v)))
    require(allKeysSameHashInMap(ListLongMap(l), hashF))
    decreases(l)
    l match {
      case Cons((h, b), tl) =>
        SortedListLemmas.lemmaSortedTail(l)
        if (tl.nonEmpty) SortedListLemmas.lemmaBelow(tl, h, b)
        if (TupleListOps.containsKey(tl, h)) TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(tl, h)
        lemmaExtractMapFlat(tl, hashF)
        lemmaBucketNotInTail(b, h, tl, hashF)
        lemmaAddBucket(b, extractMap(tl))
      case Nil() => ()
    }
  }.ensuring(_ => extractMap(l).toList == flat(l, Nil[(K, V)]()))

  /** `removePairForKey`, without its precondition, so that the trie can apply it to any bucket. */
  def removeKey[K, V](l: List[(K, V)], key: K): List[(K, V)] = {
    decreases(l)
    l match {
      case Cons(hd, tl) if hd._1 == key => tl
      case Cons(hd, tl) => Cons(hd, removeKey(tl, key))
      case Nil() => l
    }
  }

  @ghost
  def lemmaRemoveKey[K, V](l: List[(K, V)], key: K): Unit = {
    require(noDuplicateKeys(l))
    decreases(l)
    l match {
      case Cons(hd, tl) => lemmaRemoveKey(tl, key)
      case Nil() => ()
    }
  }.ensuring(_ => removeKey(l, key) == removePairForKey(l, key) && (getPair(l, key).isDefined || removeKey(l, key) == l))

  /** The bucket of a hash in the trie's bindings is that of their map, has no duplicate keys, and holds keys of
    * that hash.
    */
  @ghost
  def lemmaBucketOf[K, V](l: List[(Long, List[(K, V)])], h: Long, b: List[(K, V)], hashF: Hashable[K]): Unit = {
    require(TupleListOps.isStrictlySorted(l) && TupleListOps.getValueByKey(l, h) == Some[List[(K, V)]](b))
    require(l.forall((k, v) => noDuplicateKeys(v)) && allKeysSameHashInMap(ListLongMap(l), hashF))
    lemmaGetContains(ListLongMap(l), h)
    TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(l, h, b)
    ListSpecs.forallContained(l, (k, v) => noDuplicateKeys(v), (h, b))
    lemmaInLongMapAllKeySameHashThenForTuple(l, h, b, hashF)
  }.ensuring(_ => ListLongMap(l).contains(h) && ListLongMap(l).apply(h) == b && noDuplicateKeys(b) &&
    allKeysSameHash(b, h, hashF))

  @ghost
  def lemmaSameHashCons[K, V](key: K, v: V, b: List[(K, V)], h: Long, hashF: Hashable[K]): Unit = {
    require(hashF.hash(key) == h && allKeysSameHash(b, h, hashF))
  }.ensuring(_ => allKeysSameHash(Cons((key, v), b), h, hashF))

  /** Removing a key from a bucket without it leaves the bucket as it is. */
  @ghost
  def lemmaBucketRemovedAbsent[K, V](bucket: List[(K, V)], key: K): Unit = {
    require(noDuplicateKeys(bucket) && !getPair(bucket, key).isDefined)
    lemmaRemoveKey(bucket, key)
  }.ensuring(_ => bucketRemoved(Some(bucket), key) == Some(bucket))

  /** The value of `key` in a bucket. */
  def bucketGet[K, V](b: List[(K, V)], key: K): Option[V] = {
    decreases(b)
    b match {
      case Cons(hd, tl) => if (hd._1 == key) Some(hd._2) else bucketGet(tl, key)
      case Nil() => None[V]()
    }
  }

  @ghost
  def lemmaBucketGet[K, V](b: List[(K, V)], key: K): Unit = {
    require(noDuplicateKeys(b))
    decreases(b)
    b match {
      case Cons(hd, tl) => if (hd._1 != key) lemmaBucketGet(tl, key)
      case Nil() => ()
    }
  }.ensuring(_ => bucketGet(b, key) == (getPair(b, key) match {
    case Some(p) => Some(p._2)
    case None() => None[V]()
  }))

  /** The value of `key` in the bucket of an optional hash, if any. */
  @ghost
  def optBucketGet[K, V](o: Option[List[(K, V)]], key: K): Option[V] = o match {
    case Some(b) => bucketGet(b, key)
    case None() => None[V]()
  }

  @ghost
  def lemmaLookup[K, V](root: NTrie[List[(K, V)]], k: Long, key: K): Unit = {
    require(NTrie.validRoot(root) && validKey(k) && (NTrie.get(root, k) match {
      case Some(b) => noDuplicateKeys(b)
      case None() => true
    }))
    ChampBits.lemmaRoot(k)
    NTrie.get(root, k) match {
      case Some(b) => lemmaBucketGet(b, key)
      case None() => ()
    }
  }.ensuring(_ => validPos(30L) && ChampBits.aligned(0L, 30L) && ChampBits.inPos(k, 0L, 30L) &&
    ChampOps.lookupAt(root, k, key, 0L, 30L) == (NTrie.get(root, k) match {
      case Some(b) => getPair(b, key) match {
        case Some(p) => Some(p._2)
        case None() => None[V]()
      }
      case None() => None[V]()
    }))

  /** The bucket of a key's hash once the key is bound to `v`. */
  def bucketUpdated[K, V](cur: Option[List[(K, V)]], key: K, v: V): List[(K, V)] = cur match {
    case Some(bucket) => Cons((key, v), removeKey(bucket, key))
    case None() => Cons((key, v), Nil[(K, V)]())
  }

  /** The bucket of a key's hash once the key is removed, or `None` if the key emptied it. */
  def bucketRemoved[K, V](cur: Option[List[(K, V)]], key: K): Option[List[(K, V)]] = cur match {
    case Some(bucket) =>
      val nb = removeKey(bucket, key)
      nb match {
        case Nil() if bucket.nonEmpty => None[List[(K, V)]]()
        case _ => Some(nb)
      }
    case None() => None[List[(K, V)]]()
  }

  /** Binding a key to its current value changes nothing. */
  @ghost
  def lemmaInsertSame[B](l: List[(Long, B)], k: Long, v: B): Unit = {
    require(TupleListOps.isStrictlySorted(l) && TupleListOps.getValueByKey(l, k) == Some[B](v))
    decreases(l)
    l match {
      case Cons(hd, tl) =>
        if (hd._1 < k) lemmaInsertSame(tl, k, v)
        else if (hd._1 > k) SortedListLemmas.lemmaBelow(l, k, v)
      case Nil() => ()
    }
  }.ensuring(_ => TupleListOps.insertStrictlySorted(l, k, v) == l)

  def empty[K, V](hashF: Hashable[K]): HashMap[K, V] = {
    HashMap[K, V](NEmpty[List[(K, V)]](), MixedHash(hashF))
  }.ensuring(res => res.valid && res.map == ListMap.empty[K, V])

  /** An empty bucket holds no binding, as no bucket. */
  @ghost
  def lemmaEmptyBucketIsRemoval[K, V](l: List[(Long, List[(K, V)])], h: Long): Unit = {
    require(TupleListOps.isStrictlySorted(l) && l.forall((k, v) => noDuplicateKeys(v)))
    decreases(l)
    TupleListOps.lemmaInsertStrictlySortedPreservesForall(l, h, Nil[(K, V)](), (k, v) => noDuplicateKeys(v))
    l match {
      case Cons(hd, tl) =>
        if (hd._1 < h) lemmaEmptyBucketIsRemoval(tl, h)
        else if (hd._1 > h) SortedListLemmas.lemmaBelow(l, h, Nil[(K, V)]())
      case Nil() => ()
    }
  }.ensuring(_ => {
    val ins = TupleListOps.insertStrictlySorted(l, h, Nil[(K, V)]())
    val rem = TupleListOps.removeStrictlySorted(l, h)
    ins.forall((k, v) => noDuplicateKeys(v)) && rem.forall((k, v) => noDuplicateKeys(v)) &&
    extractMap(ins) == extractMap(rem)
  })

  @ghost
  def lemmaGetContains[B](lm: ListLongMap[B], h: Long): Unit = {
    if (lm.get(h).isDefined) TupleListOps.lemmaGetValueByKeyIsDefinedImpliesContainsKey(lm.toList, h)
    if (lm.contains(h)) TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(lm.toList, h)
  }.ensuring(_ => lm.contains(h) == lm.get(h).isDefined)
}
