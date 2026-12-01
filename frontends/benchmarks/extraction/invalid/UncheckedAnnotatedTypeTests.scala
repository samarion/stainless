import stainless.lang._
// `@unchecked` silences scalac's warning about an erased type test, but the test is still erased at runtime,
// while Stainless checks the type arguments: these tests are rejected as the unannotated ones are
object UncheckedAnnotatedTypeTests {
  sealed abstract class A
  case class Box[X](x: X) extends A

  def bad1(a: A): Boolean = a match {
    case b: Box[BigInt] @unchecked => true
    case _ => false
  }
  def bad2(x: Any): Boolean = x.isInstanceOf[Box[BigInt] @unchecked]
  def bad3[T](a: A): Boolean = a match {
    case b: Box[T] @unchecked => true
    case _ => false
  }
  // `@unchecked` on the scrutinee only silences the exhaustivity warning
  def ok(b: Box[BigInt]): Boolean = (b: @unchecked) match {
    case Box(x) => x > 0
  }
}
