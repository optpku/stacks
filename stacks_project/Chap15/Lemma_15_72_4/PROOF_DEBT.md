# API Rationale: Lemma 15.72.4

| Recalled API | Design reason |
|---|---|
| `Module.tensor` | Canonical module-complex map `K tensor Hom(M,L) -> Hom(M,K tensor L)`. |
| `Module.tensor_natural_tensor` | Isolates naturality in the external tensor factor. |
| `Module.tensor_natural_target` | Isolates covariant target naturality. |
| `Module.tensor_natural_source` | Isolates contravariant Hom-source naturality. |
| `MonoidalClosed.tensorInternalHomComparison` | Generic braided closed-monoidal construction behind the module specialization. |
| `tensorInternalHomComparison_natural_tensor` | Generic tensor-factor naturality. |
| `tensorInternalHomComparison_natural_target` | Generic target naturality. |
| `tensorInternalHomComparison_natural_source` | Generic source naturality. |

The chapter exposes both abstraction levels deliberately: category-level consumers should not
depend on module complexes, while coordinate consumers need the transported module map.
