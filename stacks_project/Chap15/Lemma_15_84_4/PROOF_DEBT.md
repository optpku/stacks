# API Rationale: Lemma 15.84.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfectOver.iff_exists_bounded_flat_finitePresentation_representative` | Source-facing criterion using the bounded-complex representative format of the statement. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.iff_exists_flat_finitePresentation_model` | Canonical cochain-model criterion with support bounds carried by the model interface. |

Both conclusions are propositions about existence; neither API selects a global representative.
The bounded wrapper remains for source compatibility while the cochain model is the reusable root.
