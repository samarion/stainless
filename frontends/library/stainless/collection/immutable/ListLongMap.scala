/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package collection
package immutable

import stainless.annotation._
import stainless.collection._
import stainless.lang.{ghost => ghostExpr, _}
import stainless.lang.StaticChecks._
import stainless.proof.check

/** A map from `Long` keys, as a strictly sorted association list: the model of `LongTrie`, and of the buckets of
  * `HashMap` by hash.
  */
@library
case class ListLongMap[B](toList: List[(Long, B)]) {
  require(TupleListOps.isStrictlySorted(toList))

  def isEmpty: Boolean = toList.isEmpty

  def head: (Long, B) = {
    require(!isEmpty)
    toList.head
  }

  def size: Int = {
    require(toList.size < Integer.MAX_VALUE)
    TupleListOps.intSize(toList)
  }

  def tail: ListLongMap[B] = {
    require(!isEmpty)
    ListLongMap(toList.tail)
  }

  def contains(key: Long): Boolean = {
    val res = TupleListOps.containsKey(toList, key)
    if (res) {
      TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(toList, key)
    }
    res

  }.ensuring(res => !res || this.get(key).isDefined)

  @inline
  def get(key: Long): Option[B] = {
    TupleListOps.getValueByKey(toList, key)
  }

  def keys(): List[Long] = {
    TupleListOps.getKeysList(toList)
  }

  def apply(key: Long): B = {
    require(contains(key))
    get(key).get
  }

  def +(keyValue: (Long, B)): ListLongMap[B] = {

    val newList =
      TupleListOps.insertStrictlySorted(toList, keyValue._1, keyValue._2)

    TupleListOps.lemmaContainsTupThenGetReturnValue(
      newList,
      keyValue._1,
      keyValue._2
    )
    ListLongMap(newList)

  }.ensuring(res =>
    res.contains(keyValue._1) && res.get(keyValue._1) == Some[B](
      keyValue._2
    ) && res.toList.contains(keyValue)
  )

  def -(key: Long): ListLongMap[B] = {
    ListLongMap(TupleListOps.removeStrictlySorted(toList, key))
  }.ensuring(res => !res.contains(key))

  @inline
  def forall(p: ((Long, B)) => Boolean): Boolean = {
    toList.forall(p)
  }
}

@library
object TupleListOps {
  @inline
  def invariantList[B](l: List[(Long, B)]): Boolean = {
    isStrictlySorted(l)
  }

  def getKeysList[B](l: List[(Long, B)]): List[Long] = {
    require(invariantList(l))
    decreases(l)
    l match {
      case Cons(head, tl) => Cons(head._1, getKeysList(tl))
      case Nil()          => Nil[Long]()
    }
  }.ensuring(res => isStrictlySortedLong(res) && res.length == l.length)

  def intSize[B](l: List[(Long, B)]): Int = {
    decreases(l)
    l match {
      case Cons(head, tl) => {
        val s1 = intSize(tl)
        if (s1 < Integer.MAX_VALUE) {
          1 + s1
        } else {
          0
        }
      }

      case Nil() => 0
    }
  }.ensuring(res => res >= 0)

  def getValueByKey[B](l: List[(Long, B)], key: Long): Option[B] = {
    require(invariantList(l))
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 == key) => Some[B](head._2)
      case Cons(head, tl) if (head._1 != key) => getValueByKey(tl, key)
      case Nil()                              => None[B]()
    }

  }

  def insertStrictlySorted[B](
      l: List[(Long, B)],
      newKey: Long,
      newValue: B
  ): List[(Long, B)] = {
    require(invariantList(l))
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 < newKey) =>
        head :: insertStrictlySorted(tl, newKey, newValue)
      case Cons(head, tl) if (head._1 == newKey) => (newKey, newValue) :: tl
      case Cons(head, tl) if (head._1 > newKey) =>
        (newKey, newValue) :: Cons(head, tl)
      case Nil() => (newKey, newValue) :: Nil()
    }
  }.ensuring(res =>
    invariantList(res) && containsKey(res, newKey) && res.contains(
      (newKey, newValue)
    )
  )

  def removeStrictlySorted[B](
      l: List[(Long, B)],
      key: Long
  ): List[(Long, B)] = {
    require(invariantList(l))
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 == key) => tl
      case Cons(head, tl) if (head._1 != key) =>
        head :: removeStrictlySorted(tl, key)
      case Nil() => Nil[(Long, B)]()
    }
  }.ensuring(res => invariantList(res) && !containsKey(res, key))

  def isStrictlySorted[B](l: List[(Long, B)]): Boolean = {
    decreases(l)
    l match {
      case Nil()                                     => true
      case Cons(_, Nil())                            => true
      case Cons(h1, Cons(h2, _)) if (h1._1 >= h2._1) => false
      case Cons(_, t)                                => isStrictlySorted(t)
    }
  }

  def isStrictlySortedLong(l: List[Long]): Boolean = {
    decreases(l)
    l match {
      case Nil()                               => true
      case Cons(_, Nil())                      => true
      case Cons(h1, Cons(h2, _)) if (h1 >= h2) => false
      case Cons(_, t)                          => isStrictlySortedLong(t)
    }
  }

  def containsKey[B](l: List[(Long, B)], key: Long): Boolean = {
    require(invariantList(l))
    decreases(l)
    l match {
      case Cons(head, tl) if (head._1 == key) => true
      case Cons(head, tl) if (head._1 > key)  => false
      case Cons(head, tl) if (head._1 < key)  => containsKey(tl, key)
      case Nil()                              => false

    }
  }

  // ----------- LEMMAS -----------------------------------------------------

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedPreservesForall[B](
      l: List[(Long, B)],
      key: Long,
      value: B,
      p: ((Long, B)) => Boolean
  ): Unit = {
    require(invariantList(l))
    require(l.forall(p))
    require(p((key, value)))
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 != key) =>
        lemmaInsertStrictlySortedPreservesForall(tl, key, value, p)
      case _ => ()
    }

  }.ensuring(_ => insertStrictlySorted(l, key, value).forall(p))

  @opaque
  @inlineOnce
  def lemmaInsertAndRemoveStrictlySortedCommutative[B](
      l: List[(Long, B)],
      key1: Long,
      v1: B,
      key2: Long
  ): Unit = {
    require(key1 != key2)
    require(invariantList(l))
    decreases(l)

    l match {
      case Cons(head, tl) => {
        lemmaInsertAndRemoveStrictlySortedCommutative(tl, key1, v1, key2)
      }
      case _ => ()
    }

  }.ensuring(_ =>
    insertStrictlySorted(
      removeStrictlySorted(l, key2),
      key1,
      v1
    ) == removeStrictlySorted(
      insertStrictlySorted(l, key1, v1),
      key2
    )
  )

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedThenRemoveIsSame[B](
      l: List[(Long, B)],
      key1: Long,
      v1: B
  ): Unit = {
    require(invariantList(l))
    require(!containsKey(l, key1))
    decreases(l)

    l match {
      case Cons(head, tl) => {
        lemmaInsertStrictlySortedThenRemoveIsSame(tl, key1, v1)
      }
      case _ => ()
    }

  }.ensuring(_ => removeStrictlySorted(insertStrictlySorted(l, key1, v1), key1) == l)

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedCommutative[B](
      l: List[(Long, B)],
      key1: Long,
      v1: B,
      key2: Long,
      v2: B
  ): Unit = {
    require(key1 != key2)
    require(invariantList(l))
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 < key1 && head._1 < key2) => {
        lemmaInsertStrictlySortedCommutative(tl, key1, v1, key2, v2)
      }
      case _ => ()
    }

  }.ensuring(_ =>
    insertStrictlySorted(
      insertStrictlySorted(l, key1, v1),
      key2,
      v2
    ) == insertStrictlySorted(
      insertStrictlySorted(l, key2, v2),
      key1,
      v1
    )
  )

  @opaque
  @inlineOnce
  def lemmaRemoveStrictlySortedNotPresentPreserves[B](
      l: List[(Long, B)],
      key: Long
  ): Unit = {
    require(invariantList(l))
    require(!containsKey(l, key))
    decreases(l)

    l match {
      case Cons(head, tl) => {
        lemmaRemoveStrictlySortedNotPresentPreserves(tl, key)
      }
      case _ => ()
    }

  }.ensuring(_ => removeStrictlySorted(l, key) == l)

  @opaque
  @inlineOnce
  def lemmaGetValueByKeyIsDefinedImpliesContainsKey[B](
      l: List[(Long, B)],
      key: Long
  ): Unit = {
    require(invariantList(l) && getValueByKey(l, key).isDefined)
    decreases(l)
    l match {
      case Cons(head, tl) if (head._1 != key) =>
        lemmaGetValueByKeyIsDefinedImpliesContainsKey(tl, key)
      case _ => ()
    }
  }.ensuring(_ => containsKey(l, key))

  @opaque
  @inlineOnce
  def lemmaContainsKeyImpliesGetValueByKeyDefined[B](
      l: List[(Long, B)],
      key: Long
  ): Unit = {
    require(invariantList(l) && containsKey(l, key))
    decreases(l)
    l match {
      case Cons(head, tl) if (head._1 != key) =>
        lemmaContainsKeyImpliesGetValueByKeyDefined(tl, key)
      case _ => ()
    }
  }.ensuring(_ => getValueByKey(l, key).isDefined)

  @opaque
  @inlineOnce
  def lemmaGetValueByKeyImpliesContainsTuple[B](
      l: List[(Long, B)],
      key: Long,
      v: B
  ): Unit = {
    require(invariantList(l) && getValueByKey(l, key) == Some[B](v))
    decreases(l)
    l match {
      case Cons(head, tl) if (head._1 != key) =>
        lemmaGetValueByKeyImpliesContainsTuple(tl, key, v)
      case _ => ()
    }
  }.ensuring(_ => l.contains((key, v)))

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedDoesNotModifyOtherKeyValues[B](
      l: List[(Long, B)],
      newKey: Long,
      newValue: B,
      otherKey: Long
  ): Unit = {
    require(invariantList(l) && newKey != otherKey)
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 != otherKey) =>
        lemmaInsertStrictlySortedDoesNotModifyOtherKeyValues(
          tl,
          newKey,
          newValue,
          otherKey
        )
      case _ => ()
    }

  }.ensuring(_ =>
    containsKey(
      insertStrictlySorted(l, newKey, newValue),
      otherKey
    ) == containsKey(l, otherKey) &&
      getValueByKey(
        insertStrictlySorted(l, newKey, newValue),
        otherKey
      ) == getValueByKey(
        l,
        otherKey
      )
  )

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedDoesNotModifyOtherKeysNotContained[B](
      l: List[(Long, B)],
      newKey: Long,
      newValue: B,
      otherKey: Long
  ): Unit = {
    require(invariantList(l) && !containsKey(l, otherKey) && otherKey != newKey)
    decreases(l)

    l match {
      case Cons(head, tl) =>
        lemmaInsertStrictlySortedDoesNotModifyOtherKeysNotContained(
          tl,
          newKey,
          newValue,
          otherKey
        )
      case _ => ()
    }
  }.ensuring(_ => !containsKey(insertStrictlySorted(l, newKey, newValue), otherKey))

  @opaque
  @inlineOnce
  def lemmaInsertStrictlySortedDoesNotModifyOtherKeysContained[B](
      l: List[(Long, B)],
      newKey: Long,
      newValue: B,
      otherKey: Long
  ): Unit = {
    require(invariantList(l) && containsKey(l, otherKey) && otherKey != newKey)
    decreases(l)

    l match {
      case Cons(head, tl) if (head._1 != otherKey) =>
        lemmaInsertStrictlySortedDoesNotModifyOtherKeysContained(
          tl,
          newKey,
          newValue,
          otherKey
        )
      case _ => ()
    }
  }.ensuring(_ => containsKey(insertStrictlySorted(l, newKey, newValue), otherKey))

  @opaque
  @inlineOnce
  def lemmaNotContainsKeyThenNotContainsTuple[B](
      @induct l: List[(Long, B)],
      key: Long,
      value: B
  ): Unit = {
    require(invariantList(l) && !containsKey(l, key))

  }.ensuring(_ => !l.contains((key, value)))

  @opaque
  @inlineOnce
  def lemmaContainsTupleThenContainsKey[B](
      l: List[(Long, B)],
      key: Long,
      value: B
  ): Unit = {
    require(invariantList(l) && l.contains((key, value)))
    decreases(l)

    l match {
      case Cons(head, tl) if (head != (key, value)) =>
        lemmaContainsTupleThenContainsKey(tl, key, value)
      case _ => ()
    }
  }.ensuring(_ => containsKey(l, key))

  @opaque
  @inlineOnce
  def lemmaContainsTupThenGetReturnValue[B](
      l: List[(Long, B)],
      key: Long,
      value: B
  ): Unit = {
    require(invariantList(l) && containsKey(l, key) && l.contains((key, value)))
    decreases(l)

    l match {
      case head :: Nil() => ()
      case Cons(head, tl) if (head._1 == key) =>
        lemmaNotContainsKeyThenNotContainsTuple(tl, key, value)
      case Cons(head, tl) => lemmaContainsTupThenGetReturnValue(tl, key, value)
      case Nil()          => ()
    }
  }.ensuring(_ => getValueByKey(l, key) == Some[B](value))
}

@library
object ListLongMap {
  def empty[B]: ListLongMap[B] = ListLongMap[B](List.empty[(Long, B)])
}

@library
object ListLongMapLemmas {
  @opaque
  @inlineOnce
  def removeNotPresentStillSame[B](lm: ListLongMap[B], a: Long): Unit = {
    require(!lm.contains(a))
    TupleListOps.lemmaRemoveStrictlySortedNotPresentPreserves(lm.toList, a)
  }.ensuring(_ => lm - a == lm)

  @opaque
  @inlineOnce
  def addRemoveCommutativeForDiffKeys[B](
      lm: ListLongMap[B],
      a1: Long,
      b1: B,
      a2: Long
  ): Unit = {
    require(a1 != a2)
    TupleListOps.lemmaInsertAndRemoveStrictlySortedCommutative(
      lm.toList,
      a1,
      b1,
      a2
    )
  }.ensuring(_ => lm + (a1, b1) - a2 == lm - a2 + (a1, b1))

  @opaque
  @inlineOnce
  def addThenRemoveForNewKeyIsSame[B](
      lm: ListLongMap[B],
      a1: Long,
      b1: B
  ): Unit = {
    require(!lm.contains(a1))
    TupleListOps.lemmaInsertStrictlySortedThenRemoveIsSame(lm.toList, a1, b1)
  }.ensuring(_ => lm + (a1, b1) - a1 == lm)

  @opaque
  @inlineOnce
  def addCommutativeForDiffKeys[B](
      lm: ListLongMap[B],
      a1: Long,
      b1: B,
      a2: Long,
      b2: B
  ): Unit = {
    require(a1 != a2)
    TupleListOps.lemmaInsertStrictlySortedCommutative(lm.toList, a1, b1, a2, b2)
  }.ensuring(_ => lm + (a1, b1) + (a2, b2) == lm + (a2, b2) + (a1, b1))

  @opaque
  @inlineOnce
  def addValidProp[B](
      lm: ListLongMap[B],
      p: ((Long, B)) => Boolean,
      a: Long,
      b: B
  ): Unit = {
    require(lm.forall(p) && p(a, b))
    decreases(lm.toList.size)

    if (!lm.isEmpty)
      addValidProp(lm.tail, p, a, b)

  }.ensuring { _ =>
    val nlm = lm + (a, b)
    nlm.forall(p)
  }

  @opaque
  @inlineOnce
  def removeValidProp[B](
      lm: ListLongMap[B],
      p: ((Long, B)) => Boolean,
      a: Long
  ): Unit = {
    require(lm.forall(p))
    decreases(lm.toList.size)
    if (!lm.isEmpty)
      removeValidProp(lm.tail, p, a)

  }.ensuring { _ =>
    val nlm = lm - a
    nlm.forall(p)
  }

  @opaque
  @inlineOnce
  def addApplyDifferent[B](
      lm: ListLongMap[B],
      a: Long,
      b: B,
      a0: Long
  ): Unit = {
    require(lm.contains(a0) && a0 != a)
    assert(TupleListOps.containsKey(lm.toList, a0))
    TupleListOps.lemmaInsertStrictlySortedDoesNotModifyOtherKeyValues(
      lm.toList,
      a,
      b,
      a0
    )
    TupleListOps.lemmaContainsKeyImpliesGetValueByKeyDefined(lm.toList, a0)

  }.ensuring(_ => (lm + (a -> b))(a0) == lm(a0))

  @opaque
  @inlineOnce
  def addStillContains[B](
      lm: ListLongMap[B],
      a: Long,
      b: B,
      a0: Long
  ): Unit = {
    require(lm.contains(a0))

    if (a != a0)
      TupleListOps.lemmaInsertStrictlySortedDoesNotModifyOtherKeysContained(
        lm.toList,
        a,
        b,
        a0
      )

  }.ensuring(_ => (lm + (a, b)).contains(a0))

  @opaque
  @inlineOnce
  def addStillNotContains[B](
      lm: ListLongMap[B],
      a: Long,
      b: B,
      a0: Long
  ): Unit = {
    require(!lm.contains(a0) && a != a0)

    TupleListOps.lemmaInsertStrictlySortedDoesNotModifyOtherKeysNotContained(
      lm.toList,
      a,
      b,
      a0
    )

  }.ensuring(_ => !(lm + (a, b)).contains(a0))

  @opaque
  @inlineOnce
  def lemmaGetValueImpliesTupleContained[B](lm: ListLongMap[B], a: Long, b: B): Unit = {
    require(lm.contains(a))
    require(lm.get(a) == Some[B](b))

    TupleListOps.lemmaGetValueByKeyImpliesContainsTuple(lm.toList, a, b)
  }.ensuring(_ => lm.toList.contains((a, b)))
}
