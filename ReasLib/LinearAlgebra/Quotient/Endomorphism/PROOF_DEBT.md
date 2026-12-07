# Proof debt: quotient endomorphisms

This manifest covers `ReasLib/LinearAlgebra/Quotient/Endomorphism.lean`.

Direct `sorry` proof units:

- `LinearMap.bijective_of_id_on_submodule_quotient`: prove bijectivity from identity on a
  submodule and its quotient.
- `LinearMap.eq_on_of_id_on_quotient`: prove pointwise identity on one of two submodules with
  zero intersection.

Both proof units are proposition-valued. The public statements expose no proof-stage choices.
