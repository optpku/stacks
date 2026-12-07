# API Rationale: Remark 15.119.1

| Recalled API | Design reason |
|---|---|
| `Module.Determinant.action` | The scalar action on the top exterior power is the canonical determinant representation of endomorphisms. |
| `Module.Determinant.submodule` | The determinant line is exposed as the appropriate exterior-power submodule, retaining its ambient algebraic structure. |
| `Module.Determinant.mem_iff` | The membership characterization is the elementwise interface for the abstract determinant submodule. |
| `Module.Determinant.ι` | The canonical inclusion into the exterior power is named map data for naturality and commuting-diagram statements. |
| `Module.Determinant.instInvertible` | A finite projective module's determinant line is canonically invertible, connecting determinants to the Picard group. |

The determinant line, its inclusion, action, and invertibility are separate interfaces.  The owner
does not choose a basis or identify the line with the base ring unless extra trivialization data is
provided.
