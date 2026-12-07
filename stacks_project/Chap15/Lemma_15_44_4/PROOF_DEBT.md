# Lemma 15.44.4 API rationale

This file recalls etale algebras over Dedekind domains and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.Etale.exists_finiteProductOfDedekindDomains` | Keeps product factors and the resulting algebra equivalence existential, since a decomposition is not canonical. |
| `Algebra.Etale.localizationAtMaximal_isField_of_under_eq_bot` | Isolates the branch where the contracted prime is zero and the target localization becomes a field. |
| `Algebra.Etale.localizationAtMaximal_isDVR_of_under_ne_bot` | Isolates the complementary nonzero-contraction branch yielding a DVR. |
| `Algebra.Etale.localizationAtMaximal_isField_orDVR` | Provides the source-facing disjunction directly for callers that do not want to split on contraction. |

The field-or-DVR disjunction reflects Mathlib's Dedekind-domain convention. No product
decomposition, field structure witness, or uniformizer becomes selected data.
