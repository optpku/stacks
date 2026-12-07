# Lemma 15.61.4 integration

This facade recalls generic bundled-module flat base change and its tensor-product-algebra view; it
has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `Tor.IsIndependent.baseChange_tensorProduct` | This specialization matches the source notation `A tensor_R S`, pins tensor orientation only in the theorem, and exports no competing algebra instance. |
| `Tor.IsIndependent.baseChange_extendScalars` | The extend-scalars formulation is the reusable core because it applies directly to bundled modules and canonical change-of-rings functors. |
