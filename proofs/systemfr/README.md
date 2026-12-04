# SystemFR in Lean

A port of [SystemFR](https://github.com/epfl-lara/SystemFR), the Rocq
formalization of a call-by-value calculus with refinement, dependent,
polymorphic and recursive types, to Lean 4, as a base for proving Stainless's
type checker sound.

Files keep the names of their Rocq counterparts, and definitions and lemmas
keep theirs (`open` is a Lean keyword, so the function is `«open»`).

```sh
cd proofs/systemfr && lake build
```

Ported so far: `Trees.v`, `AssocList.v` (definitions), `Syntax.v`.
