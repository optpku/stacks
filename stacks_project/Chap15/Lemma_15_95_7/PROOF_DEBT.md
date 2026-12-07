# API Rationale: Lemma 15.95.7

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.Tensor.moduleComparison` | The module-level tensor comparison is explicit data for finite modules and arbitrary completed targets. |
| `DerivedCategory.DerivedCompletion.Tensor.moduleComparison_isIso` | Its invertibility is proved separately at the module boundary. |
| `DerivedCategory.DerivedCompletion.Tensor.comparison` | The pseudo-coherent derived-category comparison generalizes the module map without changing orientation. |
| `DerivedCategory.DerivedCompletion.Tensor.comparison_isIso` | Pseudo-coherence is exactly the finiteness condition needed for invertibility of the canonical derived map. |
| `DerivedCategory.DerivedCompletion.Tensor.toDerivedCompletion_comp_moduleComparison` | This equation identifies the module comparison with the universal completion unit. |
| `DerivedCategory.DerivedCompletion.Tensor.toDerivedCompletion_comp_comparison` | The analogous derived equation records naturality and uniqueness for pseudo-coherent objects. |

Module and pseudo-coherent layers are both kept because they serve different elaboration and
generality needs. Each uses explicit comparison data, a separate `IsIso` theorem, and a unit
compatibility law; no opaque isomorphism is selected by proofs.
