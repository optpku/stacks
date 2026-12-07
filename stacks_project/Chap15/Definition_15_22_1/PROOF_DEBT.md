# Definition 15.22.1 API rationale

This chapter file recalls Mathlib/ReasLib's canonical torsion predicates and their elementwise
characterizations; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Submodule.mem_torsion_iff_exists_ne_zero_smul_eq_zero` | Gives the domain-specialized element criterion with an explicit nonzero scalar witness, matching the textbook definition without redefining the torsion submodule. |
| `Submodule.isTorsionFree_iff_forall_mem_torsion_eq_zero` | Connects the typeclass predicate to vanishing of the canonical torsion submodule, the structural form used in quotient arguments. |
| `Module.isTorsion_iff_forall_mem_torsion` | Expresses torsion modules by membership of every element and remains valid over the weaker commutative-semiring boundary. |
| `Submodule.torsion` | Recalls the canonical submodule owner, which is defined without the source's unnecessary domain specialization. |
| `Module.IsTorsionFree` | Uses the standard typeclass predicate for a canonical module property, enabling inference through localization, flatness, and quotients. |
| `Module.IsTorsion` | Uses the standard dual predicate rather than a chapter-local universal annihilation definition. |

The three characterizations are views of the three primitive owners. No torsion witness or
annihilator is selected globally.
