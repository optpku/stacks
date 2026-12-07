# API Rationale: Definition 15.89.1

| Recalled API | Design reason |
|---|---|
| `Module.IsIdealPowerTorsion` | Canonical module-level predicate for elementwise annihilation by positive powers of an ideal. |
| `Module.isIdealPowerTorsion_iff` | Elementwise criterion exposing the annihilating power for direct proofs. |
| `Module.isIdealPowerTorsion_principalIdeal_iff` | Principal-ideal specialization matching the source notion of element-power torsion. |

The ideal-valued predicate is the reusable root; the principal form is a theorem, not a duplicate
definition, so it remains definitionally tied to the general notion.
