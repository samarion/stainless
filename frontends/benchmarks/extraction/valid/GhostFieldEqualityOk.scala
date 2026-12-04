import stainless.annotation.*
import stainless.lang.*
import stainless.lang.StaticChecks.*

object GhostFieldEqualityOk:
  case class Box(@ghost model: BigInt, x: Int)
  case class Wrap(b: Box, y: Int)

  // Ghost code never runs, so it may compare the ghost fields of values
  def mk(x: Int): Box = {
    Box(BigInt(x), x)
  }.ensuring(res => res == Box(BigInt(x), x))

  def wrap(b: Box): Wrap = {
    require(b != Box(0, 0))
    Wrap(b, 1)
  }.ensuring(res => res == Wrap(b, 1))

  @ghost
  def same(a: Wrap, b: Wrap): Boolean = a == b

  def check(a: Wrap, b: Wrap): Unit = {
    assert(same(a, a))
    stainless.lang.ghost(assert(a == a))
  }

  // The non-ghost fields can be compared
  def sameX(a: Box, b: Box): Boolean = a.x == b.x
