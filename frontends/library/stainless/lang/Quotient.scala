/* Copyright 2009-2026 EPFL, Lausanne */

package stainless.lang

import stainless.annotation._

import scala.reflect.ClassTag

/** A class whose `==` is the equivalence `eqv`, which may relate values with different
  * representations, such as a map compared by its bindings whatever its shape.
  *
  * Stainless doesn't see this trait as a parent of the class. It flags the class and checks that:
  *  - `eqv` is reflexive, symmetric and transitive;
  *  - `eqvHash` gives equal hashes to equivalent values;
  *  - every public method gives equal results on equivalent receivers (its congruence law).
  *
  * When Stainless cannot prove a law on its own, a method of the class with the name and the parameters
  * of the law proves it, with a precondition that follows from the law's, if any: `eqvReflexive()`, `eqvSymmetric(b)`, `eqvTransitive(b, c)`,
  * and `congruence_m(that, ...)` for a method `m`. Its body is the proof.
  *
  * Outside the class, its methods and its companion object, a value of the class is opaque: Stainless
  * compares it with `eqv`, also as an element of a `Set` or a `Bag` and as a key of a `Map`, and it
  * rejects reading its fields, matching on its constructors and testing its type. Inside them, its
  * values are representations: comparing them with `==`, or using them in a `Set`, a `Bag` or as
  * keys of a `Map`, is rejected there, as it would compare them structurally while `==` calls `eqv`.
  *
  * At runtime, `equals` and `hashCode` call `eqv` and `eqvHash`, which no class overrides.
  */
@ignore
trait Quotient[Self](using ClassTag[Self]) { this: Self =>
  def eqv(that: Self): Boolean
  def eqvHash: Int

  final override def equals(that: Any): Boolean = that match {
    case t: Self => eqv(t)
    case _ => false
  }
  final override def hashCode(): Int = eqvHash
}
