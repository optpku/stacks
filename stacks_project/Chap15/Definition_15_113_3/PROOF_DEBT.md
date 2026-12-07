# API Rationale: Definition 15.113.3

| Recalled API | Design reason |
|---|---|
| `MulAction.stabilizer Gal(L/K) m` | The decomposition group is represented by the standard stabilizer construction, reusing the ambient group action instead of introducing chapter-specific subgroup data. |
| `m.inertia Gal(L/K)` | The inertia group is owned by the ideal API because its definition is intrinsic to an ideal with a Galois action, not to the notation chosen in this chapter. |
| `Ideal.Quotient.ker_stabilizerHom` | Identifying inertia as the kernel of the residue-field action is the structural bridge between decomposition and inertia groups. |
| `Ideal.Quotient.map_ker_stabilizer_subtype` | The mapped-kernel theorem gives the quotient-level subgroup in the stabilizer subtype, avoiding repeated coercion and subgroup-map proofs. |
| `Ideal.inertia_le_stabilizer` | The inclusion is exposed explicitly because it is the canonical input for quotient groups and subgroup-restricted actions. |
| `Ideal.Quotient.stabilizerHom` | The residue action is bundled as a homomorphism so its kernel, range, and quotient factorization use standard group-homomorphism APIs. |

The first two checks specialize the reusable objects to the chapter's Galois extension.  The
remaining checks record why the public interface is organized around the residue action and its
kernel: that formulation composes with generic group and quotient APIs and avoids new local group
definitions.
