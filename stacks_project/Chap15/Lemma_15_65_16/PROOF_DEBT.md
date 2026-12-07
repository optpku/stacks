# Lemma 15.65.16 integration

This facade recalls tensor closure and selects no local derived-tensor model or proof unit.

| Recalled API | Design reason |
|---|---|
| `IsMPseudoCoherent.tensor hK hKLE hL hLLE` | The typed source check exposes the precise cutoff `max (m+a) (n+b)` and the canonical `IsLE` formulation of upper cohomological bounds. |
| `IsPseudoCoherent.tensor hK hL` | The typed all-cutoff check records closure for the source's canonical derived tensor notation without an adapter theorem. |
| `DerivedCategory.IsMPseudoCoherent.tensor` | The generic fixed-cutoff owner combines pseudo-coherence and t-structure bounds at their weakest visible interface. |
| `DerivedCategory.IsPseudoCoherent.tensor` | The all-cutoff owner hides repeated bound selection and states the stable closure property directly. |

The deleted chapter-local spectral comparison is not retained as an API owner.
