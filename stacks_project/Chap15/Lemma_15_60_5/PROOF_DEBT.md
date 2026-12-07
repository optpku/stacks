# Lemma 15.60.5 integration

This facade recalls explicit three-ring derived-tensor composition data and its base-change and
interchange views. It selects no tensor model and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `compIso` | The functor-level comparison is tied to an explicit fixed-right model, preventing a global choice of derived tensor realization. |
| `compIsoApp` | The object-level component is a direct view of `compIso` for formulas and avoids repeated projection through a natural isomorphism. |
| `rightFactor` | Naming the transported middle/final tensor factor makes the direct route reusable data and centralizes its change-of-rings coercions. |
| `baseChangeIso` | This view presents the same comparison in scalar-extension form, matching base-change calculations without duplicating the underlying isomorphism construction. |
| `interchangeIso` | The signed symmetric form owns the required braiding and associator composition so callers do not reconstruct coherence maps. |
| `compIsoApp T σ τ (Q.obj N₀) (Q.obj K₀) (Q.obj M₀)` | The complex-level source clause is deliberately only a specialization of the arbitrary derived-object API, avoiding a redundant complex-specific owner. |

Construction and inherited-coherence boundaries are documented in the Composition leaf debt file.
