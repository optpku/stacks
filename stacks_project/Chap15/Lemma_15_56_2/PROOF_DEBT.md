# Lemma 15.56.2 integration

This chapter file directly recalls the epimorphism-reflection owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.RestrictScalars.isKInjective_of_epi` | Reflection is named separately from preservation: it uses full faithfulness of restriction rather than exactness of tensor extension. The result remains proposition-valued and exposes no chosen inverse to the adjunction unit. |
| `RingHom.full_of_epi` | A categorical epimorphism supplies the canonical `Full` instance for restriction of scalars, avoiding proof-local reconstruction of lift data in every consumer. |
| `ModuleCat.restrictCoextendScalarsAdj` | This canonical adjunction recovers the original complex from its restriction and coextension; it is reused rather than repackaged by the chapter. |
