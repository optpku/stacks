# Definition 15.28.1 API rationale

This chapter file is a tagged recall of the canonical commutative Koszul DGA and its differential
interface; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `KoszulComplex.commMon` | Bundles the exterior Koszul complex as a commutative monoid object once, so multiplication and unit laws are shared by all later DGA arguments. |
| `KoszulComplex.commMon_X` | States how the bundled multiplication acts on degree-one generators, the computation needed to connect the categorical product with exterior multiplication. |
| `KoszulComplex.X` | Names the canonical degree-one generator map independently of any finite-family encoding. |
| `KoszulComplex.mulHom_component` | Exposes the componentwise multiplication morphism for chain-level calculations without unfolding the commutative monoid object. |
| `koszulDifferential` | Names the adjacent-degree contraction map as the core differential datum for an arbitrary linear form. |
| `KoszulDifferential.zero_oneEquiv` | Identifies the degree-zero/one differential data with the original linear form, making the extension property explicit. |
| `koszulDifferential_mul` | Records the graded Leibniz rule directly, the property that upgrades the chain differential to the source's DGA differential. |
| `CliffordAlgebra.contractLeft_unique` | Supplies the uniqueness principle for contraction-derived differentials, avoiding a second chapter-specific extensionality theorem. |
| `koszulDifferentialLinearMap_apply_ιMulti_eq_sum` | Gives the explicit generator-sum formula used in finite calculations while retaining the general linear-map construction as owner. |

The DGA data, generator maps, computation rules, derivation law, and uniqueness theorem remain
separate. This keeps concrete data auditable and avoids deriving it from deferred propositions.
