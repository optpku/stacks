# Proof debt: residue-field transcendence-degree order

The pointwise `StrictAnti` theorem is the reusable owner.  The ideal-level
strict-inequality theorem is a thin source bridge for callers whose hypotheses
are already phrased using prime ideals.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `PrimeSpectrum.trdeg_residueField_strictAnti` | Bundles strict antitonicity on the canonical prime spectrum, making the order direction explicit and reusable beyond a single pair of ideals. | `:= sorry` |
| `Algebra.FiniteType.trdeg_residueField_lt_of_lt` | Source-facing ideal formulation (Lemma 10.116.2, tag `06RP`); it transports the point theorem without introducing a second transcendence-degree definition. | `:= sorry` |

The `Cardinal.toNat` codomain is retained exactly because the source compares
natural-valued transcendence degrees; no cardinal-order replacement is made.

## Proof-unit manifest

1. `PrimeSpectrum.trdeg_residueField_strictAnti` --
   `ReasLib/RingTheory/KrullDimension/FiniteType/ResidueField/Order.lean`.
2. `Algebra.FiniteType.trdeg_residueField_lt_of_lt` -- same file.
