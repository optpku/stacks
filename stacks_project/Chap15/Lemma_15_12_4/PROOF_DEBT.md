# Lemma 15.12.4 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/Henselian/Pair/Completion.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.adicCompletion_map_toHenselization_bijective` | States that the canonical map between the two completions is bijective without selecting inverse data from a deferred proposition. |
| `RingPairCat.henselizationRing_isNoetherian` | Isolates Noetherianity of the Henselization ring because it is reused independently of completion comparisons. |
| `RingPairCat.toHenselization_flat` | Reuses the basic owner for flatness of the source-to-Henselization map rather than duplicating clause (3) in the completion layer. |
| `RingPairCat.henselizationToAdicCompletion_flat` | Records flatness for the concrete map in the `A^h -> A^completion` direction used by base-change arguments. |
| `RingPairCat.henselizationToAdicCompletion_faithfullyFlat` | Keeps faithful flatness as a separate stronger property so callers needing only flatness do not depend on the additional proof. |
| `RingPairCat.henselizationToAdicCompletion` | Exposes the actual algebra homomorphism from Henselization to completion; later theorems can refer to one stable map rather than reconstructing it. |
| `RingPairCat.adicCompletionMapToHenselization` | Exposes the opposite completion comparison used in clause (1), preventing the two directionally different maps from being conflated. |

The owner separates concrete map data from Prop-valued map properties. This permits an axiom
audit of the maps themselves and postpones any derived equivalence until bijectivity is proved.
