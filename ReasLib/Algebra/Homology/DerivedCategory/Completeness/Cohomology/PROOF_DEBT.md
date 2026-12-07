# Proof debt: cohomology of derived completion

The comparison map is explicit: it is
`AdicCompletion.mapToComplete` applied to the cohomology map induced by the
derived-completion unit.  The inverse-facing isomorphism is explicitly bundled
from this map once its invertibility proposition is installed.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `DerivedCategory.DerivedCompletion.Cohomology.target_isAdicComplete` | `:= sorry` | pending |
| `DerivedCategory.DerivedCompletion.Cohomology.of_comp_comparison` | `:= sorry` | pending |
| `DerivedCategory.DerivedCompletion.Cohomology.comparison_isIso` | `:= sorry` | pending |

`comparison` and `iso` may inherit `sorryAx` through the proposition-valued
completeness and invertibility fields above, but neither map nor either carrier
is replaced by a placeholder.
