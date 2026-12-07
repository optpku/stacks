# Scheme-module Fitting ideal API design

## API rationale

| API | Role | Design reason |
| --- | --- | --- |
| `Scheme.HasFiniteAffineSections ℱ` | Reusable finiteness property | It names the affine-section finiteness needed by later comparison proofs without registering a `sorry`-backed global instance. |
| `Scheme.HasFiniteAffineSections.moduleFinite` | Explicit class projection instance | Once the property is supplied deliberately, ordinary affine-section theorems should receive the canonical `Module.Finite` instance through typeclass search rather than repeat a projection at every use site. |
| `Scheme.hasFiniteAffineSections_of_isFiniteType_of_isQuasicoherent` | Explicit proof bridge | Finite type plus quasi-coherence mathematically gives finite affine sections. Keeping the bridge explicit prevents unfinished proof debt from entering typeclass search or concrete data. |
| `Scheme.fittingIdealSheaf ℱ i` | Canonical concrete datum | `IdealSheafData.ofIdeals` accepts an arbitrary family of affine ideals, and the intrinsic `fittingIdeal` is total. Therefore the ideal sheaf is defined without finiteness or quasi-coherence proof arguments. |
| `Scheme.fittingIdealSheaf_ideal` | Affine computation theorem | Finite type and quasi-coherence are the mathematical hypotheses under which the maximal compatible ideal sheaf has exactly the prescribed affine Fitting ideals. These assumptions belong on the Prop theorem, not on the data owner. |

This split is required by the concrete-data discipline: a future proof of the finite-affine-sections
bridge may remain unfinished without making `Scheme.fittingIdealSheaf` depend on `sorryAx`.

## Concrete-data audit

- `Scheme.fittingIdealSheaf` is built only from `IdealSheafData.ofIdeals` and the total intrinsic
  `fittingIdeal` family.
- `#print axioms Scheme.fittingIdealSheaf` must not report `sorryAx`.

## Proof-unit manifest

- `AlgebraicGeometry.Scheme.hasFiniteAffineSections_of_isFiniteType_of_isQuasicoherent` —
  `ReasLib/AlgebraicGeometry/Scheme/Module/FittingIdeal.lean`
- `AlgebraicGeometry.Scheme.fittingIdealSheaf_ideal` —
  `ReasLib/AlgebraicGeometry/Scheme/Module/FittingIdeal.lean`
- `AlgebraicGeometry.Scheme.fittingIdealSheaf_ideal_fg` —
  `stacks_project/Chap31/Lemma_31_9_2.lean`

All three are Prop-valued statement-stage proof units with bodies exactly `:= sorry`.
