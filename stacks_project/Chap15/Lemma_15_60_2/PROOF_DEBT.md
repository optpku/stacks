# Lemma 15.60.2 integration

This facade specializes right-factor functoriality to the identity base map and also recalls the
stronger arbitrary-map owner. It introduces no chapter declaration, local instance, or proof debt.

| Recalled API | Design reason |
|---|---|
| `derivedTensorChangeOfRingsMapOfComplex (RingHom.id A) f` | This typed specialization exactly recovers the source map from a complex morphism while making the identity base change visible. |
| `derivedTensorChangeOfRingsMapOfComplex_isIso (RingHom.id A) f` | The specialized criterion turns a `QuasiIso` instance into invertibility of the source-facing natural transformation without extra comparison data. |
| `CategoryTheory.derivedTensorChangeOfRingsMapOfComplex` | The generic complex-level owner accepts arbitrary base and target ring maps and constructs the transformation through `Q.map`. |
| `CategoryTheory.derivedTensorChangeOfRingsMapOfComplex_isIso` | Its separate Prop/instance theorem states exactly when the complex-induced transformation is invertible, keeping construction and property distinct. |
| `CategoryTheory.derivedTensorChangeOfRingsMap` | The derived-object map is more general than the complex specialization and is retained for consumers whose morphism already lives in the derived category. |
| `CategoryTheory.derivedTensorChangeOfRingsMap_app` | The component formula is exposed independently so objectwise calculations do not unfold the natural transformation. |
| `CategoryTheory.derivedTensorChangeOfRingsMap_isIso` | The generic `IsIso` transfer criterion is separated from the complex-specific quasi-isomorphism criterion and applies directly to derived morphisms. |
