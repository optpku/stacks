# API Rationale: Lemma 15.119.6

| Recalled API | Design reason |
|---|---|
| `LinearMap.projectiveDet_id_add_comp` | The determinant formula for an identity plus composite is the relation ensuring presentation independence. |
| `LinearMap.SplitFreePresentation` | A split free presentation bundles free modules, maps, and splitting data coherently for projective determinant constructions. |
| `LinearMap.splitFreePresentation` | Existence of such a presentation is exposed as data local to the construction, not as a global chosen basis. |
| `LinearMap.projectiveDet` | The projective determinant extends ordinary determinant to finite projective modules without choosing a basis. |
| `LinearMap.det_lift_independent` | Independence of the chosen lift is isolated as the key well-definedness theorem. |
| `LinearMap.projectiveDet_of_presentation` | The presentation formula is the computational interface when a split free presentation is available. |
| `LinearMap.projectiveDet_eq_det_of_free` | On finite free modules, the projective construction agrees with the standard determinant. |

The public determinant is choice-independent; split presentations and lifts are proof-local
witnesses.  Agreement with the free determinant anchors conventions and allows existing matrix
computations to be reused.
