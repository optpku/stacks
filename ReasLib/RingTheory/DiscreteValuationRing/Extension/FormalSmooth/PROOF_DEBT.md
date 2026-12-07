# Proof debt: formal smoothness for DVR extensions

This leaf contains the single reusable adic formal-smoothness criterion for an
extension of discrete valuation rings.  All ring, residue-field, and extension
objects are canonical consequences of the class assumptions.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `formally_smooth_for_maximalIdeal_adic_iff_weakly_unramified_and_separable_residueField` | Source-faithful iff (tag `09E7`) between formal smoothness for the target maximal-ideal topology and the independent ramification/residue-separability conditions.  The maximal ideal is explicit in the formal-smoothness predicate and no auxiliary topology is introduced. | `:= sorry` |

The theorem is root-namespaced because its conclusion relates three existing
owners rather than defining a new DVR structure.  No finite-dimensional or
completeness assumption is added beyond the DVR extension hypotheses.

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `formally_smooth_for_maximalIdeal_adic_iff_weakly_unramified_and_separable_residueField` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/FormalSmooth.lean` |
