/* Copyright 2009-2021 EPFL, Lausanne */

package stainless

class DottyExtractionSuite extends ExtractionSuite {

  testExtractAll("extraction/valid")
  testRejectAll("extraction/invalid",
    "FunnyScalacInference.scala",
    // These tests are actually extracted, due to our needs of handling given instances (see ASTExtractor.ExFancyObjectDef).
    "ObjectParent1.scala",
    "ObjectParent2.scala")

  testExtractAll("verification/valid",
    // Other benchmarks test classes of open hierarchies from outside them, so the placeholders of
    // the whole folder stay classes and `Regex` is boxed into `Object`, which it doesn't fit in
    "OpenGenericHierarchies.scala")
  testExtractAll("verification/invalid")
  testExtractAll("verification/unchecked-valid")
  testExtractAll("verification/unchecked-invalid")
  testExtractAll("verification/false-valid")

  testExtractAll("imperative/valid")
  testExtractAll("imperative/invalid")

  testExtractAll("termination/valid")
  testExtractAll("termination/looping")
  testExtractAll("termination/unchecked-invalid")
  testExtractAll("termination/false-invalid")

  testExtractAll("dotty-specific/valid",
    "ConstructorRefinement.scala",
    "IdentityRefinement.scala",
    "PositiveInt.scala",
    "PositiveIntAlias.scala",
    "RefinedTypeMember.scala",
    "SortedListHead.scala",
    "ErasedTerms1.scala")
}