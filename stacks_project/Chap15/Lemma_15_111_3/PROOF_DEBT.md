# API Rationale: Lemma 15.111.3

| Recalled API | Design reason |
|---|---|
| `typed specialization of FixedPoints.charpolyCoeff_mem` | The source check states ideal membership of every nonleading orbit-polynomial coefficient at the exact finite index. |
| `FixedPoints.charpolyCoeff` | The coefficient is bundled in the fixed subring, retaining its invariance proof as data. |
| `FixedPoints.coe_charpolyCoeff` | Coercion to the ambient ring recovers the ordinary orbit-polynomial coefficient. |
| `FixedPoints.smul_charpolyCoeff` | The invariance equation is exposed for direct group-action rewriting. |
| `FixedPoints.charpolyCoeff_mem` | The ideal-membership theorem is the reusable algebraic conclusion under extension membership. |
| `MulSemiringAction.charpoly_eq` | The canonical charpoly is identified with the product of orbit linear factors. |
| `MulSemiringAction.monic_charpoly` | Monicity remains an atomic property used independently of coefficient control. |

Fixed-subring coefficients are concrete data because their invariance is canonical.  Coercion and
action formulas are public simplification bridges, while monicity and ideal membership remain
separate propositions.
