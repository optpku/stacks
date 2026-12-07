# API Rationale: Lemma 15.94.8

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsDerivedCompleteWithRespectTo.exists_pow_smul_top_eq_bot_of_isIdealPowerTorsion` | The theorem gives the sharp Bhatt uniform exponent: derived completeness plus elementwise ideal-power torsion yields one power annihilating the whole module. |

The exponent remains existential because no least or canonical bound is selected. The hypotheses
are predicate-level facts about the chosen ideal and module; no torsion bound is installed as an
instance or hidden in data.
