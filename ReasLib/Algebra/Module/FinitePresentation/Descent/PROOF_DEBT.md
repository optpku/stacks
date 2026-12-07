# Proof Debt: faithfully flat descent of module finite presentation

| Owner | Statement | Intended proof / API reason |
|---|---|---|
| `Module.FinitePresentation` | `of_tensorProduct_of_faithfullyFlat` | Descend finite generation of `M`; choose a finite free cover; identify its base-changed kernel via `LinearMap.tensorKerEquiv`; descend finite generation of that kernel; conclude with `Module.finitePresentation_of_surjective`.  Only the canonical module class is an implicit parameter. |
| `RingHom.FaithfullyFlat` | `moduleFinitePresentation_of_tensorProduct` | Transport the explicit proof through `RingHom.faithfullyFlat_algebraMap_iff` and apply the module-class owner internally.  This interface removes repeated downstream `letI` blocks when faithful flatness is carried as a ring-hom proposition. |

The former long name is retained only as a deprecated compatibility theorem.  The canonical name
does not repeat `FinitePresentation` after entering the `Module.FinitePresentation` namespace.
