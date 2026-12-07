# API Rationale: Lemma 15.124.2

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfValuationRings.finiteDimensional_residueField` | A finite fraction-field extension induces a finite-dimensional residue-field extension. |
| `IsExtensionOfValuationRings.ramificationIndex_ne_top` | Finiteness rules out an infinite ramification index in the extended-natural invariant. |
| `IsExtensionOfValuationRings.ramificationIndex_mul_residueDegree_le_finrank` | The fundamental inequality bounds ramification index times residue degree by the generic field degree. |

Residue finiteness, finiteness of the ramification index, and the numerical inequality are distinct
facts.  The ramification index retains its general extended-natural codomain; finiteness is proved
rather than built into its definition.
