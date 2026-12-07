# Local regularity equivalences: API design and proof debt

This leaf owns the two `List.TFAE` statements of Stacks tag `09CC`.

| Declaration | Design reason |
| --- | --- |
| `RingTheory.Sequence.Regularity.local_tfae` | Keeps all four module-valued conditions in source order and preserves the essential Noetherian-local, finite, nonzero-module, and maximal-ideal assumptions. |
| `RingTheory.Sequence.Regularity.localSequence_tfae` | Gives the regular-module specialization without requiring callers to synthesize `Module.Finite R R` or `Nontrivial R` manually. |

`List.TFAE` is used instead of six pairwise equivalences so downstream proofs
can select precisely the direction they need. No assumption is promoted from
the explicit pointwise maximal-ideal condition to a global family instance.

## Exact proof-unit manifest

Both declarations in
`ReasLib/RingTheory/Sequence/Koszul/Regularity/Local.lean` have bodies exactly
`:= sorry`:

1. `RingTheory.Sequence.Regularity.local_tfae`
2. `RingTheory.Sequence.Regularity.localSequence_tfae`

