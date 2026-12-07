# API Rationale: Lemma 15.120.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.exists_eulerCharacteristicMap` | Existence is stated for a map satisfying the Euler-characteristic laws; the construction is not made a global choice in the facade. |
| `CategoryTheory.EulerCharacteristicMap.shift` | The shift law records the sign action as a property of the bundled map. |
| `CategoryTheory.EulerCharacteristicMap.triangle` | Additivity on distinguished triangles is the structural law making the map descend to derived K-theory. |
| `CategoryTheory.EulerCharacteristicMap.representative` | A bounded finite-projective representative computes the abstract value by its concrete alternating sum. |
| `CategoryTheory.IsEulerCharacteristicValue` | The predicate characterizes candidate values independently of a particular bundled map construction. |
| `CochainComplex.eulerCharacteristic` | The alternating K₀ sum is named directly on cochain complexes for concrete computations. |
| `CochainComplex.eulerCharacteristic_eq_sum_Icc` | The finite-interval formula makes bounded support explicit and is suitable for rewriting sums. |
| `CochainComplex.eulerCharacteristic_shift` | The complex-level shift formula anchors the corresponding derived-category law. |

Concrete complex invariants and the abstract derived map are separate layers.  The bundled map is
specified by shift, triangle, and representative laws; existence does not install an arbitrary
choice globally.
