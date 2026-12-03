import stainless.lang._
import stainless.collection._
import stainless.annotation.{ghost => ghostAnnot, _}

// The type test of `LArray.equals` is `LArray[?]`, which the JVM checks, so `equals` is the equality of the elements
object LArrayEquals {
  @ghostAnnot def iffGeneric[T](a: LArray[T], b: LArray[T]): Unit = {
    assert(a.equals(b) == (a.toList() == b.toList()))
  }

  @ghostAnnot def differentTypes(a: LArray[BigInt], b: LArray[Boolean]): Unit = {
    require(a.toList().nonEmpty)
    assert(!a.equals(b))
  }

  @ghostAnnot def bothEmpty(a: LArray[BigInt], b: LArray[Boolean]): Unit = {
    require(a.toList().isEmpty && b.toList().isEmpty)
    assert(a.equals(b))
  }
}
