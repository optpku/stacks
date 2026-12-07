# Proof debt: Andre's regular local map criterion

## API design

| Declaration | API reason |
|---|---|
| `regularRingMap_specialFiber_formallySmooth_tfae_of_regular_completion` | Owns the general four-way criterion under the precise explicit hypothesis that the source completion map is regular.  `List.TFAE` preserves the source's symmetric equivalence without privileging one implication. |
| `regularRingMap_specialFiber_formallySmooth_tfae_of_completeLocal` | Provides Proposition 15.49.2 as a thin specialization: completeness of the Noetherian local source supplies regularity of its completion map. |

The closed fiber and its image of the target maximal ideal are canonical expressions in the public
statement.  The file-local `ClosedFiber` and `mClosedFiber` notations only keep the four clauses
readable; they create no exported notation.  Regularity, flatness, geometric regularity, and adic
formal smoothness remain separate propositions inside the `TFAE`.  No completion equivalence,
residue-field representative, or tensor-product instance is selected publicly.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `regularRingMap_specialFiber_formallySmooth_tfae_of_regular_completion` | `ReasLib/RingTheory/Smooth/Adic/Andre.lean` | Prove the equivalence between regularity, flat geometric regularity of the closed fiber, fiber formal smoothness, and target-adic formal smoothness using completion and descent. |
| `regularRingMap_specialFiber_formallySmooth_tfae_of_completeLocal` | `ReasLib/RingTheory/Smooth/Adic/Andre.lean` | Establish regularity of the complete source's completion map and apply the generic theorem. |

