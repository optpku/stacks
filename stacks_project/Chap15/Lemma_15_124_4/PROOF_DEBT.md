# API Rationale: Lemma 15.124.4

| Recalled API | Design reason |
|---|---|
| `HeightOneLocalization.exists_unit_mul_pow_of_map_eq_unit_mul_pow` | Equality after height-one localization is normalized to a unit-times-power relation in the local rings, with the unit left existential. |
| `HeightOneLocalization.IsWeaklyUnramifiedBranch` | Weak unramifiedness is stated for one compatible height-one branch before quantifying globally. |
| `HeightOneLocalization.HasWeaklyUnramifiedBranches` | The global predicate requires every relevant branch to be weakly unramified without choosing an enumeration. |
| `HeightOneLocalization.HasWeaklyUnramifiedBranches.existsBranch` | The existence theorem extracts a branch locally when a downstream argument needs an explicit witness. |

Branch property and universal branch condition are separate.  Units and branch witnesses remain
existential because neither has a canonical global choice.
