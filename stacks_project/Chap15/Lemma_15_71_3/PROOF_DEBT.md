# Lemma 15.71.3 integration

| Recalled API | Design reason |
| --- | --- |
| `Module.IsIdealProjective.tfae` | Keeps projective factorisation, free factorisation, and Ext-one annihilation synchronized. |
| `iff_factorsThroughFree` | Atomic free-factorisation view. |
| `iff_ext_one_annihilator` | Atomic Ext-one recognition view. |
| `le_annihilator_ext` | Forward implication in every positive degree, stronger than the source's degree-one clause. |
| `projectiveFactorIdeal.eq_iInf_annihilator_ext_one` | Ideal-valued equality recording every good scalar at once. |
| `CategoryTheory.idealProjective.iff_ext_one_annihilator` | Generic linear-abelian owner behind the module specialization. |

The facade contains only recalls.  No extension class or factorisation midpoint is selected.
