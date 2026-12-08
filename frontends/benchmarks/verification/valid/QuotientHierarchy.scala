import stainless.lang._

object QuotientHierarchy {
  /** Shapes, compared by area. */
  sealed abstract class Shape extends Quotient[Shape] {
    def eqv(that: Shape): Boolean = area == that.area
    def eqvHash: Int = 0
    def area: BigInt = this match {
      case Sq(s) => s * s
      case Rect(a, b) => a * b
    }
  }
  case class Sq(s: BigInt) extends Shape
  case class Rect(a: BigInt, b: BigInt) extends Shape

  def same(x: BigInt, y: BigInt): Unit = {
    assert(Sq(2) == Rect(1, 4))
    assert((Rect(x, y): Shape) == (Rect(y, x): Shape))
  }
}
