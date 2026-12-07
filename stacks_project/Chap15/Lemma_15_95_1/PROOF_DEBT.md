# API Rationale: Lemma 15.95.1

| Recalled API | Design reason |
|---|---|
| `KoszulComplex.PowerTower.Fin.chainQuotientMap` | The stagewise chain map from powered Koszul complexes to quotient complexes is explicit computational data. |
| `KoszulComplex.PowerTower.Fin.derivedQuotientMap` | The localized derived-category map is named separately so consumers do not repeatedly apply the localization functor. |
| `KoszulComplex.PowerTower.Fin.derivedQuotientComparison` | The stagewise comparison packages the canonical map in the derived category. |
| `KoszulComplex.PowerTower.Fin.derivedQuotientProComparison` | The compatible stage maps are bundled as a pro-object morphism, the correct system-level data. |
| `KoszulComplex.PowerTower.Fin.derivedQuotientProComparison_whiskerRight_isIso` | Whiskering with any object gives the tensor comparison needed for completion and is stated as an `IsIso` property of the canonical map. |
| `KoszulComplex.PowerTower.Fin.derivedQuotientProComparison_isIso` | The unwhiskered pro-comparison is the concise structural endpoint and avoids selecting a separate inverse morphism. |

The API follows chain map, derived map, stage comparison, and pro-system comparison in successive
layers. All maps are concrete owner data; invertibility is separate Prop evidence, preserving the
map-plus-`IsIso` discipline.
