# Proof Debt: Discrete Prime Spectra from the Jacobson Radical

The only public data in this leaf is
`MaximalSpectrum.Jacobson.toPiLocalizationEquiv`.  Its forward map is the
canonical maximal-localization map, and its inverse is selected by Mathlib's
existing equivalence after installing the Prop-valued discrete-topology
witness.  The two specification theorems prevent downstream users from
depending on that choice.

| Proof unit | Required mathematical content |
|---|---|
| `PrimeSpectrum.Jacobson.discreteTopology_iff_finite` | Rewrite Mathlib's finite-maximal-spectrum criterion using `MaximalSpectrum.equivSubtype`, `Ring.jacobson_eq_sInf_isMaximal`, and `Ideal.IsLocallyNilpotent`. |
| `PrimeSpectrum.Jacobson.discreteTopology` | Apply the forward direction of `discreteTopology_iff_finite`. |
| `PrimeSpectrum.Jacobson.krullDimLE_zero` | Extract `Ring.KrullDimLE 0 R` from the discrete-spectrum criterion in Mathlib. |
| `PrimeSpectrum.Jacobson.isMaximal` | Apply `Ring.krullDimLE_zero_iff` to the preceding zero-dimensionality theorem. |
| `MaximalSpectrum.Jacobson.toPiLocalizationEquiv_toAlgHom` | Unfold the proof-local discrete-topology instance and identify the forward hom with `MaximalSpectrum.toPiLocalization R`. |
| `MaximalSpectrum.Jacobson.toPiLocalizationEquiv_apply` | Evaluate the preceding homomorphism equality at an element. |
