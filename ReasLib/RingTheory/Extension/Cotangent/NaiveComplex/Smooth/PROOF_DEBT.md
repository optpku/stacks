# Proof Debt: Smoothness from the Naive Cotangent Object

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `NaiveComplex/Smooth` | `Algebra.smooth_iff_finitePresentation_and_naiveCotangent_extOne_vanishes` | Combine finite presentation with the naive-cotangent characterization of formal smoothness and the two-term projectivity/Ext criterion. |
| `NaiveComplex/Smooth` | `Algebra.formallySmooth_iff_naiveCotangent_extOne_vanishes` | Identify formal smoothness with the projective cohomology condition for the derived naive cotangent object, then apply the two-term criterion. |
| `NaiveComplex/Smooth` | `Algebra.smooth_iff_finitePresentation_and_naiveCotangent_extOneFunctor_isZero` | Replace pointwise Ext vanishing in the smoothness theorem by the zero-functor condition. |
| `NaiveComplex/Smooth` | `Algebra.formallySmooth_iff_naiveCotangent_extOneFunctor_isZero` | Replace pointwise Ext vanishing in the formal-smoothness theorem by the zero-functor condition. |

All four statements are proposition-valued.  The derived naive cotangent object is owned by the
imported `NaiveComplex.Derived` module; this file introduces no choice-based data.
