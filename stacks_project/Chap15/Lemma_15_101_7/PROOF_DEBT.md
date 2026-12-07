# API Rationale: Lemma 15.101.7

| Recalled API | Design reason |
|---|---|
| `IadicFiniteModuleSystem.HomRepresentative.levelKernel` | The stagewise kernel is defined on representatives because kernels are computed before quotienting the morphism relation. |
| `IadicFiniteModuleSystem.HomRepresentative.levelCokernel` | The companion cokernel exposes the second obstruction controlled by the uniform torsion criterion. |
| `IadicFiniteModuleSystem.HomRepresentative.HasUniformTorsionBound` | The representative predicate records one eventual exponent annihilating both obstructions, matching the concrete proof data. |
| `IadicFiniteModuleSystem.Category.HasBound` | The quotient-category predicate makes the condition independent of the chosen representative. |
| `IadicFiniteModuleSystem.Category.isIso_iff_hasBound` | This is the canonical categorical criterion: a morphism is invertible exactly when its invariant bound predicate holds. |
| `IadicFiniteModuleSystem.HomRepresentative.isIso_quotientMap_iff` | The representative-level companion avoids manually translating a concrete bound through the quotient functor. |

Kernel and cokernel remain separate data, while their common exponent is bundled because uniformity
is the essential invariant.  The category-level theorem is primary for abstract use; the
representative theorem is retained as an ergonomic bridge for explicit constructions.
