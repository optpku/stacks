# API Rationale: Lemma 15.109.4

| Recalled API | Design reason |
|---|---|
| `typed specialization of AdicCompletion.Algebraization.exists_finiteTypeAlgEquiv_of_kernelCotangent_annihilated` | The source check records the full existential finite-type algebra and nonempty completion algebra equivalence at arbitrary universes. |
| `AdicCompletion.Algebraization.exists_finiteType_of_kernelCotangent_annihilated` | The core existence theorem supplies a finite-type algebra model without forcing callers to request an explicit equivalence. |
| `AdicCompletion.Algebraization.exists_finiteTypeAlgEquiv_of_kernelCotangent_annihilated` | The stronger companion packages the completion equivalence when transport of algebraic structure is required. |

Surjectivity and cotangent annihilation are explicit properties of the chosen completion map.  The
model and equivalence are existential/nonempty because algebraization is noncanonical.  Separating
the two conclusions avoids selecting more data than a caller needs.
