# Lemma 15.13.4 API rationale

This chapter file recalls the finite-projective inverse-limit API from
`ReasLib/Algebra/Category/ModuleCat/Sequential/FiniteProjectiveLimit.lean`; it has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.stageBaseChangeComparison` | Names the canonical successor-stage scalar-extension map before asserting any property, so all stagewise results refer to identical data. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimitBaseChangeComparison` | Exposes the inverse-limit-to-stage comparison as concrete morphism data rather than hiding it behind an existential isomorphism. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimit_finite` | Splits finiteness from projectivity so callers can install only the weaker module property they need. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimit_projective` | Records projectivity independently, matching the standard separate `Module.Projective` typeclass. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimitBaseChangeComparison_bijective` | States the source's stagewise isomorphism as bijectivity of the already named map, avoiding inverse data selected from a deferred proof. |

The owner removes the former private tower and scalar-instance pins. Comparison data and its
Prop-valued properties are deliberately audited in separate declarations.
