/* Copyright 2009-2025 EPFL, Lausanne */

package stainless.collection

import scala.reflect.ClassTag
import scala.compiletime.uninitialized
import stainless.annotation.*
import stainless.lang.StaticChecks.*
import stainless.lang.*
import stainless.collection.{List, Cons, Nil}

@library
/**
 * An immutable, array-backed collection providing efficient slice operations.
 *
 * IArray is designed for use in verification, supporting reasoning via List semantics.
 * It exposes a subset of array operations, but is immutable and safe for verification.
 * Slicing and element access are efficient, and the underlying data is never mutated.
 *
 * The list is only a specification: it is ghost, and the operations, which are trusted (`@extern`), never build it
 * at runtime. As ghost elimination erases it, `equals` and `hashCode` compare the elements of the array, which is
 * what comparing the lists means when the elements are compared with `==`: the type parameter `T` is an equality
 * type, so its values can be.
 *
 * Values are built by the operations of the companion object and of the class, which fill the array. The constructor
 * only builds the specification, and gives a value without elements at runtime.
 *
 * @param innerList The underlying immutable list used as specification.
 * @tparam T The type of elements contained in the array.
 */
case class IArray[T: ClassTag](@ghost private val innerList: List[T]):
  require(innerList.size <= Int.MaxValue)

  @ignore
  var _arr: Array[T] = uninitialized
  @ignore
  var _offset: Int = uninitialized
  @ignore
  var _size: Int = uninitialized

  @ghost
  def list: List[T] = this.innerList

  @pure @extern
  def size: BigInt = {
    BigInt(_size)
  }.ensuring(_ == list.size)

  @pure @extern
  def isize: Int = {
    _size
  }.ensuring(_ == list.isize)

  @pure @extern
  def apply(i: BigInt): T = {
    require(0 <= i && i < size)
    _arr(_offset + i.toInt)
  }.ensuring(_ == list.apply(i))

  @pure @extern
  def apply(i: Int): T = {
    require(0 <= i && i < size)
    _arr(_offset + i)
  }.ensuring(_ == list.apply(BigInt(i)))

  @pure @extern
  def updated(i: Int, x: T): IArray[T] = {
    require(0 <= i && i < size)
    val arr = new Array[T](_size)
    java.lang.System.arraycopy(_arr, _offset, arr, 0, _size)
    arr(i) = x
    IArray.make(arr, 0, _size)
  }.ensuring(_ == IArray(list.updated(BigInt(i), x)))

  @pure @extern
  def slice(from: BigInt, until: BigInt): IArray[T] = {
    require(0 <= from && from <= until && until <= size)
    // _arr is never mutated, so it is shared
    IArray.make(_arr, _offset + from.toInt, (until - from).toInt)
  }.ensuring(_ == IArray(list.slice(from, until)))

  @pure @extern
  def concat(other: IArray[T]): IArray[T] = {
    require(this.size + other.size <= Int.MaxValue)
    val arr = new Array[T](this._size + other._size)
    java.lang.System.arraycopy(this._arr, this._offset, arr, 0, this._size)
    java.lang.System.arraycopy(other._arr, other._offset, arr, this._size, other._size)
    IArray.make(arr, 0, arr.length)
  }.ensuring(_ == IArray(this.list ++ other.list))

  @pure @extern
  def append(x: T): IArray[T] = {
    require(this.size + 1 <= Int.MaxValue)
    val arr = new Array[T](_size + 1)
    java.lang.System.arraycopy(_arr, _offset, arr, 0, _size)
    arr(_size) = x
    IArray.make(arr, 0, arr.length)
  }.ensuring(_ == IArray(this.list :+ x))

  @pure @extern
  def contains(x: T): Boolean = {
    var i = 0
    while i < _size && _arr(_offset + i) != x do i += 1
    i < _size
  }.ensuring(_ == list.contains(x))

  @pure @extern
  def forall(p: T => Boolean): Boolean = {
    var i = 0
    while i < _size && p(_arr(_offset + i)) do i += 1
    i == _size
  }.ensuring(_ == list.forall(p))

  @pure @extern
  def exists(p: T => Boolean): Boolean = {
    var i = 0
    while i < _size && !p(_arr(_offset + i)) do i += 1
    i < _size
  }.ensuring(_ == list.exists(p))

  @pure @extern
  def map[B: ClassTag](f: T => B): IArray[B] = {
    val arr = new Array[B](_size)
    var i = 0
    while i < _size do
      arr(i) = f(_arr(_offset + i))
      i += 1
    IArray.make(arr, 0, _size)
  }.ensuring(_ == IArray(this.list.map(f)))

  @pure @extern
  def filter(p: T => Boolean): IArray[T] = {
    val keep = new Array[Boolean](_size)
    var count = 0
    var i = 0
    while i < _size do
      if p(_arr(_offset + i)) then
        keep(i) = true
        count += 1
      i += 1
    val arr = new Array[T](count)
    var j = 0
    i = 0
    while i < _size do
      if keep(i) then
        arr(j) = _arr(_offset + i)
        j += 1
      i += 1
    IArray.make(arr, 0, count)
  }.ensuring(_ == IArray(this.list.filter(p)))

  @pure @extern
  def last: T = {
    require(this.size > 0)
    _arr(_offset + _size - 1)
  }.ensuring(_ == this.list.last)

  /** Compares the elements, as the lists would be compared: see the class. */
  @pure @extern
  override def equals(other: Any): Boolean = {
    other match
      case that: IArray[T] @unchecked =>
        (this eq that) || (this._size == that._size && {
          var i = 0
          while i < _size && this._arr(this._offset + i) == that._arr(that._offset + i) do i += 1
          i == _size
        })
      case _ => false
  }.ensuring(res =>
    other match
      case that: IArray[T] @unchecked => res == (this.list == that.list)
      case _ => !res
  )

  @ignore
  override def hashCode(): Int = {
    var h = 0x1a2b3c4d
    var i = 0
    while i < _size do
      h = 31 * h + _arr(_offset + i).##
      i += 1
    h
  }

  @ignore
  override def toString: String = {
    val sb = new StringBuilder("IArray(")
    var i = 0
    while i < _size do
      if i > 0 then sb.append(", ")
      sb.append(_arr(_offset + i))
      i += 1
    sb.append(")").toString
  }

@library
object IArray:
  /** A value whose elements are `arr(offset)` to `arr(offset + size - 1)`. The array is never mutated afterwards. */
  @ignore
  private[collection] def make[T: ClassTag](arr: Array[T], offset: Int, size: Int): IArray[T] = {
    val res = new IArray[T](null)
    res._arr = arr
    res._offset = offset
    res._size = size
    res
  }

  @pure @extern
  def empty[T: ClassTag](): IArray[T] = {
    make(new Array[T](0), 0, 0)
  }.ensuring(_ == IArray[T](Nil()))

  @pure @extern
  def fill[T: ClassTag](n: BigInt)(x: T): IArray[T] = {
    require(0 <= n && n <= Int.MaxValue)
    make(Array.fill[T](n.toInt)(x), 0, n.toInt)
  }.ensuring(_ == IArray(List.fill(n)(x)))

  @ghost
  def range(from: BigInt, until: BigInt): List[BigInt] = {
    require(0 <= from && from <= until && until <= Int.MaxValue)
    decreases(until - from)
    if(until <= from) stainless.collection.Nil[BigInt]()
    else
      val tl = range(from + 1, until)
      Cons(from, tl)
  }.ensuring(_.size == until - from)

  @pure @extern
  def tabulate[T: ClassTag](n: BigInt)(f: BigInt => T): IArray[T] = {
    require(0 <= n && n <= Int.MaxValue)
    make(Array.tabulate[T](n.toInt)(i => f(BigInt(i))), 0, n.toInt)
  }.ensuring(_ == IArray(range(0, n).map(f)))

end IArray
