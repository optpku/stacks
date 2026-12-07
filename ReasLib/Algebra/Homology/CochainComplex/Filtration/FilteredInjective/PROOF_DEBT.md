# Filtered-Injective Complex Proof Debt

The public data in this directory are explicit. `Horseshoe` exposes its middle
complex, lower row, comparison, and degreewise splittings; `ofSubcategory`
exposes the canonical underlying complex rather than choosing one behind an
existence proposition. Its `#print axioms` audit may contain `sorryAx` only
through the proposition-valued term-membership certificate.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `FilteredInjective/Resolution` | `exists_quasiIso_single`, `exists_strictReplacement_single` | Construct the bounded-below filtered-injective resolution of a finite filtered object. |
| `FilteredInjective/Resolution` | `exists_map_of_strictReplacements`, `exists_map_of_quasiIsos` | Extend a map through the source replacement; in the source-facing form derive strict monomorphy and strict differentials from the filtered quasi-isomorphism hypotheses. |
| `FilteredInjective/Horseshoe` | `exists_horseshoe`, `Horseshoe.exists_withQuasiIso` | Construct the split lower row and deduce the middle comparison is a filtered quasi-isomorphism. |
| `FilteredInjective/Plus` | `fromSubcategory_term_mem`, `ι_obj_ofSubcategory`, `ofSubcategory_isStrictlyGE` | Expose term membership and the computation/lower-bound rules for the canonical repackaging. |

