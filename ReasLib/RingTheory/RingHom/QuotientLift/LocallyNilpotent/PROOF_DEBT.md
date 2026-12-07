# Locally nilpotent quotient lifts

This leaf records the reusable AlgHom-level form of Stacks tag `07K4`.

| API | Role | Design reason |
| --- | --- | --- |
| `Algebra.Smooth.exists_lift_of_quotient_by_isLocallyNilpotent` | canonical theorem | Takes the prescribed map `f : S →ₐ[R] A ⧸ I` and returns its actual lift. This is more useful to callers than the neighboring `Nonempty (RingHom.QuotientLift.Smooth ...)` data package, which chooses an upstairs algebra and quotient equivalence. |

The ideal `I` and proof `hI : I.IsLocallyNilpotent` are ordinary explicit inputs: they describe the particular extension in the square and are not canonical typeclass facts. The owner keeps the source assumptions `[Smooth R S]`, commutative rings, and both algebra structures unchanged. The theorem body is a proof placeholder for the STATEMENT stage; no concrete carrier or map is hidden behind `sorry`.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `Algebra.Smooth.exists_lift_of_quotient_by_isLocallyNilpotent` | `ReasLib/RingTheory/RingHom/QuotientLift/LocallyNilpotent.lean` | `:= sorry` |
| `Algebra.smooth_exists_lift_of_quotient_by_locally_nilpotent` | `stacks_project/Chap10/Lemma_10_138_17.lean` | source-facing bridge, `:= sorry` |
