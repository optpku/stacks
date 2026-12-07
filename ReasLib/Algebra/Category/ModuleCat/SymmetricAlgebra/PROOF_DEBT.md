# Proof Debt: Symmetric-Algebra Adjunction

The functor and hom-set equivalence contain explicit data. Deferred terms are
only the naturality proof fields required by `Adjunction.mkOfHomEquiv`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `SymmetricAlgebra/Adjunction` | `CommAlgCat.symmetricAlgebra.adj` naturality fields | Evaluate both sides on degree-one generators and use `SymmetricAlgebra.lift_ι_apply`; the inverse laws are already proved in `homEquiv`. |
