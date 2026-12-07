# Proof Debt: Selected Objects over a Target

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ObjectProperty/Over/Basic` | `forgetCocone_ι_app`, `forgetCocone_whisker_ιOfLE` | Unfold the canonical over-category cocone and the full-subcategory inclusion. |
| `ObjectProperty/Over/FilteredColimit` | `inclusion_final_of_factorization`, `isFiltered_of_factorization` | Apply Mathlib's fully-faithful finality criterion to the inclusion selected by `P ≤ Q`. |
| `ObjectProperty/Over/FilteredColimit` | `isFilteredColimit_of_factorization` | Restrict the `Q`-cocone along the final inclusion, use the preceding definitional cocone comparison, and transport its colimit witness. |
| `ObjectProperty/Over/FinitelyPresentable` | `exists_hom_of_isFilteredColimit` | Apply `IsFinitelyPresentable.exists_hom_of_isColimit` to `A.hom`, then package the resulting ambient factorization with `Over.homMk`. |
| `ObjectProperty/Over/FinitelyPresentable` | `isFilteredColimit_iff_factorization` | Use the preceding factorization theorem for the forward direction and `isFilteredColimit_of_factorization` for the converse. |

`ObjectProperty/Over/FinitelyPresentable` is deliberately same-universe.  A
finite-presentation bridge across distinct base and carrier universes belongs
to a domain-specific leaf and must remain explicit rather than being hidden in
a noncanonical instance.
