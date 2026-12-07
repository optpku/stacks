# Etale algebra category: API design and data audit

This leaf introduces only canonical category and functor data; it has no proposition-valued proof
debt.

## API design reasons

| Declaration | Reuse | Design reason |
| --- | ---: | --- |
| `CommAlgCat.Etale` | 5/5 | Reuses Mathlib's `CommAlgCat.etale` object property through `FullSubcategory`, avoiding a parallel structure while providing a stable category name. |
| `CommAlgCat.Etale.of` | 5/5 | Mirrors `FiniteEtale.of` and lets ordinary etale algebras enter the category without manual subtype packaging. |
| `CommAlgCat.Etale.ofHom` | 5/5 | Keeps morphisms as the existing `CommAlgCat` algebra maps; no new hom data or extensionality theorem is introduced. |
| `CommAlgCat.Etale.baseChange` | 5/5 | Tensor product is the canonical base-change construction and gives definitional object and morphism action. The target universe is `max w v`, matching the tensor-product carrier. |
| `CommAlgCat.Etale.reduction` | 5/5 | Quotient reduction is an abbreviation of base change, so downstream equivalence results refer to one canonical functor and retain definitional equality. |

`Algebra.Etale` is an instance on objects because it is exactly the full-subcategory property.
No local notation or local instance is used. `#print axioms` must show no `sorryAx` for every
declaration in this file; the functor laws are supplied by the explicit Mathlib construction.
