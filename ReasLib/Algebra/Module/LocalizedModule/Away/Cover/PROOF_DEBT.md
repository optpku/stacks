# Proof Debt: module properties on principal-open covers

| Owner | Statement | Intended proof / API reason |
|---|---|---|
| `Module` | `subsingleton_of_localizationSpan` | Apply `Module.eq_zero_of_isLocalized_span` to every element.  The owner accepts a `Set R`, since finiteness of the cover is irrelevant to detecting zero. |
| `CategoryTheory.ShortComplex.ShortExact` | `of_localizationSpan` | Extract exactness, injectivity, and surjectivity from each localized short complex; descend them with Mathlib's `exact_of_localized_span`, `injective_of_localized_span`, and `surjective_of_localized_span`; repackage with `ModuleCat.shortComplex_shortExact`. |

Finite presentation is deliberately not redeclared here:
`Module.FinitePresentation.of_localizationSpan` is already the canonical Mathlib owner.  This
avoids a parallel wrapper and removes the chapter proof's local finite/kernel localization
instances from the public infrastructure.
