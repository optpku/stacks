# Residue-field proof debt

All theorem obligations below are statement-stage placeholders. The data owner
`Ideal.ResidueField.mapUnder` is explicit and audited in `Under.lean`; residue
degrees reuse Mathlib's `Ideal.inertiaDeg`.

| Owner | Obligations |
| --- | --- |
| `Over` | `MaximalSpectrum.residueField_length_eq_inertiaDeg` |
| `LocalRing.Finite` | `Ideal.ResidueField.mapUnder_finite_of_moduleFinite` |
| `LiesOver` | `Ideal.ResidueField.LiesOver.isMaximal_of_isAlgebraic` |

## Maximal-ideal owner API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `Ideal.ResidueField.quotientAlgEquiv` | Owns the canonical algebra equivalence from a maximal-ideal quotient to its residue field. It bundles the already canonical bijective algebra map rather than choosing an unrelated field isomorphism. | Explicit noncomputable data built by `AlgEquiv.ofBijective`; no `sorryAx`. |
| `Ideal.ResidueField.quotientAlgEquiv_apply_algebraMap` | Gives the representative-level computation rule, insulating callers from the inverse selected internally by `AlgEquiv.ofBijective`. | `:= sorry`. |
| `Ideal.ResidueField.nontrivial_tensor_iff` | Identifies nontriviality of the residue-field tensor fiber with nontriviality of the module quotient. This is owned at an arbitrary maximal ideal, not only at a local ring's distinguished ideal. | `:= sorry`; no finite or flat hypothesis is imposed. |
| `MaximalSpectrum.ResidueField` | Provides the expected residue-field name for a bundled maximal point while remaining definitionally the ideal residue field. | Transparent `abbrev`; no new data or proof debt. |
| `IsLocalRing.ResidueField.instAlgebraMaximalIdealResidueField` | Makes the quotient presentation of the local residue field act canonically on the maximal ideal's residue field. | Canonical inferred instance; no chosen map and no `sorryAx`. |
| `IsLocalRing.ResidueField.maximalIdealAlgEquiv` | Specializes `quotientAlgEquiv` to the distinguished maximal ideal while retaining the original local ring as scalar ring. | Explicit noncomputable data; no independent choice or proof debt. |
| `IsLocalRing.ResidueField.quotientMaximalAlgEquiv` | Restricts the scalar structure to an arbitrary base algebra `K`, which is the form required by base-change consumers. | Explicit composite `AlgEquiv`; no `sorryAx`. |
| `IsLocalRing.ResidueField.quotientMaximalAlgEquiv_apply_algebraMap` | States the scalar-compatible quotient computation rule for `quotientMaximalAlgEquiv`. | `:= sorry`. |
| `IsLocalRing.ResidueField.maximalIdealAlgEquiv_apply_residue` | Supplies the forward local-residue computation rule as a `[simp]` theorem. | `:= sorry`. |
| `IsLocalRing.ResidueField.maximalIdealAlgEquiv_symm_apply_algebraMap` | Supplies the inverse computation rule, so callers never inspect the noncomputable inverse field of the equivalence. | `:= sorry`. |
| `IsLocalRing.ResidueField.maximalIdealAlgEquiv_symm_naturality` | Connects the maximal-ideal and ordinary local residue-field functorial maps. It is an equality of canonical ring homomorphisms, not a second map datum. | `:= sorry`. |
| `IsLocalRing.ResidueField.map_maximalIdeal_id` | Normalizes the ideal residue-field map induced by the identity ring homomorphism. The result is tagged `04GW` because it is the source-facing identity law needed by functorial consumers. | `:= sorry`. |

The pointwise computation rules are intentionally separate from the data
owners. This keeps the equivalences concrete while giving simplification and
naturality APIs that do not depend on the internal inverse chosen by
`AlgEquiv.ofBijective`.

## Lying-over API design

- `Ideal.ResidueField.LiesOver.isMaximal_of_isAlgebraic` lives beside the algebra and scalar
  towers determined by a pair `p ≤ P`; maximality is a consequence of that residue-field
  extension, not a Chapter 10 construction.
- The base ideal is maximal, while the target ideal is assumed only prime.  Requiring target
  maximality would make the conclusion circular.
- `Algebra.IsAlgebraic` remains a bracketed input for the scoped
  `Ideal.ResidueField.algebraOfLiesOver p P`.  That algebra is pair-dependent and therefore is not
  registered globally; callers install it only around the theorem application.

The theorem body in `ReasLib/RingTheory/LocalRing/ResidueField/LiesOver.lean` is exactly
`:= sorry` during the statement stage.  The intended proof makes `S ⧸ P` integral over the field
`R ⧸ p` through the two canonical residue-field embeddings, then applies
`Ideal.Quotient.maximal_of_isField`.

## Maximal-ideal concrete-data audit

The file prints axioms for `quotientAlgEquiv`,
`instAlgebraMaximalIdealResidueField`, `maximalIdealAlgEquiv`, and
`quotientMaximalAlgEquiv`. Their non-Prop data depends only on the canonical
quotient and residue-field maps (plus permitted noncomputable choice inside
`AlgEquiv.ofBijective`) and not on `sorryAx`.

## Maximal-ideal proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/RingTheory/LocalRing/ResidueField/MaximalIdeal.lean`.

1. `Ideal.ResidueField.quotientAlgEquiv_apply_algebraMap`
2. `Ideal.ResidueField.nontrivial_tensor_iff`
3. `IsLocalRing.ResidueField.quotientMaximalAlgEquiv_apply_algebraMap`
4. `IsLocalRing.ResidueField.maximalIdealAlgEquiv_apply_residue`
5. `IsLocalRing.ResidueField.maximalIdealAlgEquiv_symm_apply_algebraMap`
6. `IsLocalRing.ResidueField.maximalIdealAlgEquiv_symm_naturality`
7. `IsLocalRing.ResidueField.map_maximalIdeal_id`

## Cotangent/Jacobi--Zariski proof-unit manifest

The reusable `0DYH` owner is split into concrete residue-field cotangent data,
universe-polymorphic Jacobi--Zariski maps, a same-universe `ModuleCat` row, and
the terminal adic specialization. The concrete declarations `presentation`,
`kerCotangentEquiv`, `cotangentEquiv`, `h1CotangentEquiv`, `toCotangent`, and
`row` contain no local `sorry`; the kernel and cotangent equivalences
deliberately use the canonical kernel computation directly rather than the
deferred `presentation_ker` proof.

The following theorem bodies are exactly `:= sorry`.
Items 1--9 are introduced or moved by this integration; item 10 is the
pre-existing conormal owner retained as a dependency of the new row.

1. `IsLocalRing.ResidueField.presentation_ker`
2. `Algebra.H1Cotangent.ResidueField.toCotangent_apply`
3. `Algebra.H1Cotangent.ResidueField.conormal_comp_h1CotangentEquiv`
4. `Algebra.H1Cotangent.ResidueField.toCotangent_exact`
5. `Algebra.H1Cotangent.ResidueField.toCotangent_injective_iff`
6. `Algebra.H1Cotangent.ResidueField.row_exact_iff`
7. `Algebra.H1Cotangent.ResidueField.injective_of_formallySmoothAdic`
8. `Algebra.H1Cotangent.ResidueField.row_exact_of_formallySmoothAdic`
9. `IsLocalRing.ResidueField.mapBaseChange_surjective`
10. `IsLocalRing.ResidueField.conormal_exact` (pre-existing retained owner obligation)
