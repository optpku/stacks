# Lemma 15.65.13 integration

This facade recalls degree-zero flat scalar extension and has no local proof debt; flatness remains
explicit theorem evidence.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsMPseudoCoherent.extension_of_flat hM σ hσ` | The typed check fixes the source map and universe boundary and shows that ordinary `extendScalars` realizes derived extension at a fixed cutoff under flatness. |
| `ModuleCat.IsPseudoCoherent.extension_of_flat hM σ hσ` | The all-cutoff typed specialization records the exact module-level source statement without a wrapper. |
| `ModuleCat.IsMPseudoCoherent.extension_of_flat` | The generic owner asks for precisely the flat ring map needed to identify degree-zero and derived scalar extension. |
| `ModuleCat.IsPseudoCoherent.extension_of_flat` | The companion packages preservation for every cutoff so callers need not reconstruct the universal quantification. |
