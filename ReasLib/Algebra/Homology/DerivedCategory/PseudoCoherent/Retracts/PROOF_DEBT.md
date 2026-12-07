# Proof Debt: Retracts of pseudo-coherent objects

## API design reasons

| Owner API | Design reason |
|---|---|
| `isMPseudoCoherent_isStableUnderRetracts` | Installs the canonical fixed-cutoff retract-stability object property. |
| `isPseudoCoherent_isStableUnderRetracts` | Installs the all-cutoff retract-stability companion. |
| `isMPseudoCoherent_left_of_biprod`, `isMPseudoCoherent_right_of_biprod` | Expose the two direct-summand consequences at an explicit cutoff. |
| `isPseudoCoherent_left_of_biprod`, `isPseudoCoherent_right_of_biprod` | Expose the source-facing pseudo-coherent summand consequences. |

Only the two proposition-valued retract instances have body exactly `:= sorry`. The four biproduct
theorems are explicit applications of the generic retract API and introduce no additional proof
debt or data.
