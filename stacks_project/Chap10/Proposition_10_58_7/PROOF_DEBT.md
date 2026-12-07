# Proposition 10.58.7 integration memory

## Integration decisions

| Source surface | Action | Reason |
| --- | --- | --- |
| `K0.gradedPieceClass_of_isNoetherian` | `reuse_existing` | The source class function is the canonical data owner with finite type derived from Noetherianity. |
| `K0.gradedPieceClass_of_isNoetherian_isNumericalPolynomial` | `reuse_existing` | The source proposition exactly matches this reusable theorem, so the chapter uses a tagged recall. |
| `K0.gradedPieceClass_isNumericalPolynomial` | `reuse_existing` | The finite-type variant remains available for callers that already own the independent finite-type instance. |
| `K0.restrictScalars` | `reuse_existing` | Restriction of scalars is a generic additive map on finite Grothendieck groups, independent of Chap10. |
| Old finset-induction and eventual-zero helpers | `remove` | They duplicated library infrastructure and used the wrong `Submodule S M` graded-piece model; the eventual-zero claim is false for ordinary polynomial modules. |

## API design reasons

- The chapter file is intentionally a recall facade.  Importing it does not create a second owner or
  a reverse dependency from ReasLib into Chap10.
- The canonical model is `𝒜 : ℕ → Submodule R S` and `ℳ : ℤ → Submodule R M`, with the degree-zero
  action supplied by `GradedModule.zeroPieceModule`.  This is the reusable Mathlib-style separation
  between the algebra base and the ambient module base.
- The source theorem uses only the mathematically primary hypotheses `[IsNoetherianRing S]`,
  `[Module.Finite S M]`, and the explicit degree-one span equality.  `Algebra.FiniteType (𝒜 0) S`
  is derived by the ReasLib owner instead of being forced at every call site; callers that already
  have finite type can use the parallel `gradedPieceClass_isNumericalPolynomial` theorem.

## Deferred obligations

The proposition proof remains statement-stage debt in ReasLib.  The chapter file introduces no
duplicate declaration or concrete-data placeholder.
