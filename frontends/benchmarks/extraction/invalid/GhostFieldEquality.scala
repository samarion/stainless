import stainless.annotation.*
import stainless.lang.*

object GhostFieldEquality:
  // Ghost elimination erases `model`, so the `equals` of `Box` ignores it at runtime
  case class Box(@ghost model: BigInt, x: Int)
  case class Wrap(b: Box, y: Int)

  def boxes(): Boolean = {
    Box(1, 5) == Box(2, 5)
  }.ensuring(res => !res)

  def wraps(a: Wrap, b: Wrap): Boolean = a == b

  def options(o: Option[Box]): Boolean = o.isDefined
