# Lemma 15.70.2 integration

| Recalled API | Design reason |
| --- | --- |
| `InjectiveAmplitude.ext_tfae` | Keeps injective amplitude, all-module Ext vanishing, and ideal-quotient Ext vanishing in one source-faithful three-clause statement. |
| `HasInjectiveAmplitudeIn.ext_subsingleton` | Generic forward implication needs no enough-injectives assumption. |
| `InjectiveAmplitude.iff_isGE_isLE_ext_succ` | Fine-grained converse uses explicit t-bounds and only the boundary Ext degree. |
| `InjectiveAmplitude.iff_ext_subsingleton` | Abstract all-heart-object criterion for categories with enough projectives and injectives. |
| `InjectiveAmplitude.iff_idealQuotient_ext_subsingleton` | Module-specific reduction to the cyclic test family `R/I`. |

The facade has no theorem body.  Every unresolved proof belongs to the owner leaves documented in
`ReasLib/Algebra/Homology/DerivedCategory/InjectiveAmplitude/PROOF_DEBT.md`.
