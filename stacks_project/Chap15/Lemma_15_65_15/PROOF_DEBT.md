# Lemma 15.65.15 integration

This facade recalls faithfully flat descent and its two-way criteria; faithful flatness stays
explicit theorem evidence and there is no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsMPseudoCoherent.of_faithfullyFlat f hf hK` | The typed source clause descends a fixed cutoff along one explicit faithfully flat map and does not install that map as ambient algebra structure. |
| `IsPseudoCoherent.of_faithfullyFlat f hf hK` | The all-cutoff clause is independent because it descends the universal pseudo-coherence property in one step. |
| `DerivedCategory.IsMPseudoCoherent.extension_iff_of_faithfullyFlat` | The equivalence combines generic scalar-extension preservation with faithfully flat descent at a fixed cutoff, avoiding duplicated implication glue. |
| `DerivedCategory.IsPseudoCoherent.extension_iff_of_faithfullyFlat` | The companion owns the complete pseudo-coherent criterion and keeps its base map explicit. |
