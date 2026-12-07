# API Rationale: Lemma 15.92.20

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedComplete.isZero_of_derivedTensor_quotient_isZero` | This is derived Nakayama in its invariant zero-object form: vanishing after derived reduction detects a derived-complete object. |

The owner hides generator selection, powered-Koszul comparison, and shift bookkeeping because they
are proof infrastructure rather than reusable inputs. Finite generation of the ideal and derived
completeness remain the sharp public hypotheses.
