# Quasi-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsQuasiRegularIdeal` | Uses the common principal-open generation predicate and converts each finite family to `List.ofFn` only at the list-valued quasi-regularity boundary. |
| `Ideal.isQuasiRegularIdeal_iff` | Gives the explicit prime-neighborhood criterion without choosing generators globally. |
| `Ideal.IsQuasiRegularIdeal.fg` | Owns the finite-generation consequence at the weakest ideal regularity level. |
| `Ideal.IsH1RegularIdeal.isQuasiRegular` | Records the local degree-one-homology implication independently. |
| `Ideal.IsKoszulRegularIdeal.isQuasiRegular` | Supplies the direct stronger-to-weaker convenience theorem for consumers that do not need the intermediate `H1` predicate. |

`List.ofFn` preserves the finite family order and length. No Noetherian
assumption or global generator selection is added.

## Exact proof-unit manifest

The following four declarations in
`ReasLib/RingTheory/Ideal/QuasiRegular.lean` have bodies exactly `:= sorry`:

1. `Ideal.isQuasiRegularIdeal_iff`
2. `Ideal.IsQuasiRegularIdeal.fg`
3. `Ideal.IsH1RegularIdeal.isQuasiRegular`
4. `Ideal.IsKoszulRegularIdeal.isQuasiRegular`
