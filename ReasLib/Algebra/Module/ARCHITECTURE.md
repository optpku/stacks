# Module Infrastructure

This subtree contains reusable module-theoretic API that does not intrinsically belong to a
particular algebraic-geometric application.

- `Matrix/Simple.lean` owns the simplicity of the standard module over a full matrix ring, for an
  arbitrary chosen element of a finite index type, together with the `Fin n` positive-rank
  specialization.
- `FiniteFree.lean` owns `ModuleCat.finsuppToFunIso`, `funToFinsuppIso`, and
  `functionReindexIso` for finite free modules written as ordinary functions or finitely
  supported functions.  Its `finFunctionToUliftFunctionIso` and
  `finFunctionToUliftFinsuppIso` specializations handle the common cross-universe `Fin`/`ULift`
  convention, with pointwise computation lemmas.
- `StableFree.lean` owns stable isomorphism, stable freeness, linear-equivalence transport, and
  the finite stably-free object property, independently of chapter source files.
- `Submodule/Filtration.lean` owns cycle, boundary, kernel, range, and cohomology-filtration
  representatives for filtered linear maps over an arbitrary semiring, together with the weak
  convergence and separated/exhaustive criteria for endomorphisms.
- `IdealPower/` separates the semiring-general additive direct systems of maps out of powers of an
  ideal from the commutative-ring `ModuleCat` specialization.  `Hom.lean` and
  `Functoriality.lean` own the algebraic formulas; `ModuleCat.lean` owns the categorical stages,
  transitions, and natural transformations used by geometric and colimit applications.
- `Graded.lean` is the lightweight entry point for carrier-level graded-module support.  Its
  `HomogeneousMap`, scalar-compatible `Span`, `Quotient`, `Quotient/RestrictScalars` (including
  finite/rank bridges), and `NatToInt` leaves are neutral owners; category and shift APIs remain
  opt-in imports.
