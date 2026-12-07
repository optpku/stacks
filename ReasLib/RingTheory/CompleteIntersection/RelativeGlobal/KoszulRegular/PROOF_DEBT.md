# Relative complete-intersection relations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.naive_relations_isKoszulRegularSequence` | Exposes regularity of the displayed relation family of the canonical naive presentation, rather than forcing consumers to unpack the relative-global predicate and reconstruct the sequence. |

The finite index types are the explicit `Fin n` variables and `Fin c` relations
already carried by the naive presentation. The theorem does not add Noetherian,
local, or nontrivial hypotheses, and it returns the sequence predicate rather
than selecting a new presentation.

## Exact proof-unit manifest

The declaration
`Algebra.Presentation.IsRelativeGlobalCompleteIntersection.naive_relations_isKoszulRegularSequence`
in
`ReasLib/RingTheory/CompleteIntersection/RelativeGlobal/KoszulRegular.lean` has
body exactly `:= sorry`.
