# Basis proof debt

| File | Declaration | Deferred obligation |
| --- | --- | --- |
| `Jacobson.lean` | `Module.Basis.exists_mem_of_quotient_basis` | Prove the finite-free Nakayama lifting argument for a basis of `M / J M` when `J ≤ Ring.jacobson R`, including the chosen lifts and their membership in the source set. |
| `Quotient.lean` | `Module.Basis.quotientByIdeal_apply`, `Module.Basis.quotientByIdeal_repr` | Prove the representative and coordinate formulas by unfolding `Basis.baseChange` and `Ideal.Quotient.tensorModuleEquiv`. |
| `Nilpotent.lean` | `Module.Basis.Nilpotent.of_quotient_basis`, `Module.Basis.Nilpotent.of_quotient_basis_of_tor_one` | Lift the quotient basis using injectivity of ideal tensor multiplication; derive the source-facing `Tor₁` form from the quotient-first ideal-tensor criterion. |
| `LocalRing.lean` | `Module.Basis.LocalRing.basis_mod_maximalIdeal_iff` | Specialize the nilpotent quotient-basis lifting argument to the maximal ideal of a local ring, using flatness to obtain the required `Tor₁` vanishing. |
