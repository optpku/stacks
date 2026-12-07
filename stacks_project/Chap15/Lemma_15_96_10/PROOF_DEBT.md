# API Rationale: Lemma 15.96.10

| Recalled API | Design reason |
|---|---|
| `Module.Flat.algebraMap_mem_nonZeroDivisors` | Flat scalar extension preserves a selected nonzerodivisor; the theorem keeps the element and membership evidence explicit. |
| `CochainComplex.BerthelotOgus.Int.IsTermwiseTorsionFree.scalarExtension` | Termwise torsion-freeness transports canonically to the scalar-extended complex and is exposed at the predicate level. |
| `CochainComplex.BerthelotOgus.Int.BaseChange.comparisonIsIso` | The canonical comparison from scalar extension of eta to eta after scalar extension is invertible under flatness. |

`Module.Flat A B` is canonical algebra structure and remains a typeclass. Element regularity and
complex torsion-freeness are explicit map/object evidence. The final API states `IsIso` for the
canonical comparison rather than choosing unrelated isomorphism data.
