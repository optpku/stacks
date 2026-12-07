# Proof Debt: Finite-Type DVR Base Change

This manifest covers clauses `(1)` and `(3)` of tag `09IH`; clause `(2)` is recalled from the
existing `DVR.BaseChange.spectrum_comap_surjective` owner.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `DVR.BaseChange.targetNormalization_noetherian` | Decompose the reduced generic fiber into finitely many field branches, apply one-dimensional finite-normalization/Krull-Akizuki to each branch over the Noetherian source normalization, and recombine the finite product. | `:= sorry` proposition |
| `DVR.BaseChange.residueField_finiteType` | Restrict a target prime to its generic-fiber branch, split according to zero or nonzero contraction, use fraction-field algebraicity or the localized finite-type residue-field theorem, and transport through the canonical residue-field algebra. | `:= sorry` proposition |

Both declarations assert typeclass properties.  The branch decomposition and localizations are
proof-local and are not hidden public data.
