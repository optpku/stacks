# API Rationale: Lemma 15.102.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.Factorisation` | The data structure packages the intermediate Ext map and its commuting equation at one ideal-power stage. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.FactorsAt` | The stage predicate states existence without choosing a factorization as global data. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.EventuallyFactors` | The eventual predicate records one cutoff valid at every deeper stage. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.Factorisation.fac_apply` | The pointwise equation is the stable rewriting interface for the commuting linear-map triangle. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.Factorisation.degreeZero` | Degree zero has a concrete universal Hom factor and is exposed independently of positive-degree Noetherian arguments. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.existsEventuallyFactors_succ` | The positive-degree theorem produces a cutoff uniform in the target module for a fixed successor degree. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.existsEventuallyFactors` | The all-degree companion includes degree zero and supplies the most convenient reusable existence statement. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.existsFactorisation_of_pos` | The source check fixes the exact quantifier order and pointwise equality for one target, positive degree, and every sufficiently deep stage. |

Factorization data and existence predicates are separate so explicit maps are only selected when a
caller needs them.  The owner is universe-polymorphic and the cutoff theorem is stronger than the
source specialization.  The local `HasExt.standard` attribute in the facade only pins Mathlib's
canonical Ext model for definitional equality; it is absent from the public API.
