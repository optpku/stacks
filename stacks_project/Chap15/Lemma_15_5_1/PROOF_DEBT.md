# API Rationale: Lemma 15.5.1

| Recalled API | Design reason |
|---|---|
| `AlgHom.finiteType_fiberProduct_of_surjective_of_finiteType` | A fiber-product algebra is finite type when the comparison is surjective and the component maps are finite type. |
| `AlgHom.finiteType_fiberProduct_of_surjective_of_finite` | The finite-module variant supplies the same conclusion from the stronger, common finiteness input. |

The two wrappers keep finite type and module-finite hypotheses distinct and use the canonical fiber
product rather than a chosen isomorphic presentation.
