# Proposition 15.80.6 integration

This facade recalls the strong-generator criterion and its two canonical ingredients; it has no
local proof debt.

| Recalled API | Design reason |
|---|---|
| `regularFiniteKrullDimension_tfae_perfectDerived_hasStrongGenerator_ringSingleStrongGenerator` | One `List.TFAE` synchronizes regular finite Krull dimension, existence of a strong generator, and strength of the canonical ring object without pairwise theorem proliferation. |
| `PerfectDerived` | The perfect derived category is a named categorical owner so generator statements share one full subcategory rather than repeating object predicates. |
| `ringSingleInPerfectDerived` | The canonical object `R[0]` is explicit reusable data whose strong-generation property forms the source's sharp criterion. |
