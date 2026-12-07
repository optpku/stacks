# API Rationale: Remark 15.85.2

| Recalled API | Design reason |
|---|---|
| `Algebra.smooth_iff_finitePresentation_and_naiveCotangent_extOne_vanishes` | Pointwise Ext-vanishing recognition theorem for smoothness, retaining finite presentation explicitly. |
| `Algebra.formallySmooth_iff_naiveCotangent_extOne_vanishes` | Formal-smoothness criterion without the finite-presentation conjunct. |
| `Algebra.smooth_iff_finitePresentation_and_naiveCotangent_extOneFunctor_isZero` | Functor-zero companion for categorical Ext calculations. |
| `Algebra.formallySmooth_iff_naiveCotangent_extOneFunctor_isZero` | Formal-smoothness functor-zero companion. |

The smooth and formally smooth APIs remain separate so finite presentation is imposed only where
mathematically required; pointwise and functor-zero views avoid repeated conversion glue.
