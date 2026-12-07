# Intrinsic Fitting ideal API design

## Data boundary

| API | Role | Design reason |
| --- | --- | --- |
| `fittingIdealNegOne R` | Boundary-index convention | A separate zero ideal owner makes the `-1` convention explicit without introducing integer indexing into the ordinary `ℕ`-indexed family. |
| `fittingIdealNegOne_eq_bot` | Normalization theorem | The simp theorem exposes the boundary datum in the canonical `Ideal` normal form `⊥`. |
| `SurjectivePresentation R M` | Concrete presentation type | It carries exactly a finite coordinate source, a linear map, and the Prop-valued surjectivity law. It is allowed to be empty, so constructing the type does not require a chosen `Module.Finite` proof. |
| `fittingIdeal R M k` | Canonical intrinsic datum | The infimum over all surjective finite free presentations is meaningful for every module. For a non-finite module the indexing type may be empty and the convention yields `⊤`; all textbook comparison theorems retain finiteness assumptions. This keeps the datum independent of proof debt. |
| `precedingFittingIdeal R M r` | Indexing convenience | The predecessor convention is purely an operation on the total Fitting-ideal datum, so it does not require `Module.Finite`. |
| `precedingFittingIdeal_zero` / `precedingFittingIdeal_succ` | Canonical reductions | These two simp lemmas are the complete computational interface for the predecessor convention; consumers never need to unfold its conditional. |
| `fittingIdeal_eq_presentationFittingIdeal` | Presentation comparison | The explicit surjective map from a finite coordinate module is already the complete finiteness witness, so the theorem does not repeat it as a `[Module.Finite R M]` parameter. |
| `fittingIdeal_eq_of_linearEquiv_of_finite` | Symmetric finite comparison | This form accepts canonical finite instances on both modules and is useful when both are already available to typeclass search. |
| `fittingIdeal_eq_of_linearEquiv` | Transport from one finite module | This form takes only source finiteness; the equivalence supplies target finiteness inside the deferred proof, so no temporary target instance leaks into the public theorem type. |

The total definition is deliberately weaker at the data boundary and not at the theorem boundary.
It avoids using a `sorry`-backed finiteness proof to choose semantic data while preserving every
existing statement about finite modules.

## Concrete-data audit

- `SurjectivePresentation` contains no chosen inhabitant.
- `fittingIdeal` uses only `sInf`, `Set.range`, and the explicit presentation-level datum.
- `#print axioms fittingIdeal` must not contain `sorryAx`; only the proof theorems in this leaf are
  statement-stage debt.

## Proof-unit manifest

- `fittingIdealNegOne_eq_bot` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `precedingFittingIdeal_zero` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `precedingFittingIdeal_succ` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `fittingIdeal_eq_presentationFittingIdeal` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `fittingIdeal_eq_of_linearEquiv_of_finite` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `fittingIdeal_eq_of_linearEquiv` — `ReasLib/RingTheory/FittingIdeal/Basic.lean`
- `FittingIdeal.quotientAtZero` — `ReasLib/RingTheory/FittingIdeal/Quotient.lean`
- `FittingIdeal.quotientProdAtZero` — `ReasLib/RingTheory/FittingIdeal/Quotient.lean`
- `FittingIdeal.quotientProdAtOne` — `ReasLib/RingTheory/FittingIdeal/Quotient.lean`
- `FittingIdeal.free_eq_bot_or_top` — `ReasLib/RingTheory/FittingIdeal/Free.lean`
- `FittingIdeal.free_eq_bot_of_lt` — `ReasLib/RingTheory/FittingIdeal/Free.lean`
- `FittingIdeal.free_eq_top_of_le` — `ReasLib/RingTheory/FittingIdeal/Free.lean`
- `FittingIdeal.eq_top_of_surjective` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.directSum_zero` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.directSum` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.mono_of_surjective` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.zero_le_annihilator` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.monotone` — `ReasLib/RingTheory/FittingIdeal/Operations.lean`
- `FittingIdeal.not_le_prime_tfae_finrank_and_generators` —
  `ReasLib/RingTheory/FittingIdeal/LocalGenerators.lean`
- `FittingIdeal.finiteLocallyFreeOfRank_tfae` —
  `ReasLib/RingTheory/FittingIdeal/LocallyFree.lean`
- `FittingIdeal.PrincipalTorsion.exists_quotient_torsionBy_generators` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`
- `FittingIdeal.PrincipalTorsion.projectiveDimensionLE_one` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`
- `FittingIdeal.PrincipalTorsion.powerTorsion_eq_torsionBy` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`
- `FittingIdeal.PrincipalTorsion.torsionBy_projectiveDimensionLE_one` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`
- `FittingIdeal.PrincipalTorsion.quotient_finiteLocallyFreeOfRank` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`
- `FittingIdeal.PrincipalTorsion.nonempty_quotient_prod_torsionBy_equiv` —
  `ReasLib/RingTheory/FittingIdeal/PrincipalTorsion.lean`

Each theorem above is Prop-valued and intentionally remains `:= sorry` in the statement stage.
