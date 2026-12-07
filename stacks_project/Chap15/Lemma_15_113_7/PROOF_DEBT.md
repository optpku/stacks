# API Rationale: Lemma 15.113.7

| Recalled API | Design reason |
|---|---|
| `integralClosure.Tame.character_conj_compatible` | Conjugation compatibility is stated directly for the tame character so it can drive equivariance arguments without unfolding the character. |
| `Ideal.inertiaConjHom` | The conjugation map between inertia groups is bundled as a homomorphism, preserving group structure and composing with quotient maps. |
| `Ideal.ResidueField.Invariant.rootsOfUnityHom` | The residue-field roots-of-unity comparison is a named homomorphism so the character's target transport remains canonical. |

The theorem relates three independent maps: conjugation on inertia, the tame character, and residue
transport.  Naming each map separately makes the compatibility statement compositional and avoids
proof-local coercion chains.
