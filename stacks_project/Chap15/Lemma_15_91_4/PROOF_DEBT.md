# API Rationale: Lemma 15.91.4

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.BeauvilleLaszlo.finite_iff_tensorProduct_prod_of_principalPowerQuotientMap_bijective` | The generic equivalence exposes both directions of finite-generation descent and ascent for the product cover instead of forcing callers through separate one-way lemmas. |
| `LocalizedModule.Away.BeauvilleLaszlo.finite_of_tensorProduct_principalAdicCompletion_prod` | The source uses only the descent direction for the canonical completion, so this specialization eliminates the standard positive-power quotient proof without strengthening the module assumptions. |

`Module.Finite` remains a typeclass on each side because it is canonical structural data used by
downstream instance search. The algebra induced by `phi` is pinned only inside the recalled type;
the facade does not create a global or local competing instance. Tensor notation is scoped solely
for readable presentation of the owner statement.
