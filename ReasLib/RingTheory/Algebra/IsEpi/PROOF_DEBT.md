# Proof Debt: Algebra Epimorphisms

| Owner | Declarations | Remaining proof work |
| --- | --- | --- |
| `TensorSquare` | `Algebra.IsEpi.iff_includeLeft_eq_includeRight`, `Algebra.IsEpi.iff_bijective_lmul`, `Algebra.IsEpi.iff_bijective_includeLeft`, `Algebra.IsEpi.tensorSquare_tfae` | Derive the equality criterion from `Algebra.isEpi_iff_forall_one_tmul_eq`, identify tensor-square multiplication as the inverse of either canonical map, and assemble the four-way `List.TFAE`. |
| `Localization` | `Algebra.IsEpi.of_forall_atMaximal`, `Algebra.IsEpi.iff_forall_atMaximal`, `Algebra.IsEpi.iff_forall_atPrime` | Compare algebra maps after localization, use `Module.eq_zero_of_localization_maximal` for maximal detection, combine with `Algebra.IsEpi.baseChange`, and specialize the maximal criterion to all prime localizations. |
| `ModuleCat` | `Algebra.IsEpi.full_of_isEpi`, `Algebra.IsEpi.iff_restrictScalars_fullyFaithful`, `RingHom.epi_iff_restrictScalars_fullyFaithful`, `RingHom.full_of_epi` | Build the full preimage of a restricted module morphism from the tensor-collapse equivalence, identify the converse with equality of the two tensor-factor maps, and bridge `CommRingCat` epimorphisms through `CommRingCat.epi_iff_epi`. |

## Root owner rationale

| Declaration | Role and design reason | Proof status |
| --- | --- | --- |
| `Algebra.IsEpi.algHom_ext` | Universal mapping consequence at the `AlgHom` layer.  It avoids repeatedly translating `Algebra.IsEpi` through tensor-square equality when proving uniqueness. | `:= sorry` |
| `Algebra.IsEpi.baseChange` | Tensor-product base-change stability (tag `04VQ`), stated under `CommSemiring` assumptions so ring-only hypotheses are not imposed on the generic owner. | `:= sorry` |
| `Algebra.IsEpi.faithfullyFlat_bijective` | Map-level bijectivity criterion (tag `04VU`); faithful flatness remains an explicit proof because it is a property of the selected algebra map. | `:= sorry` |
| `Algebra.IsEpi.subsingleton_or_nonempty_algEquiv` | Field-source dichotomy (tag `04VV`).  `Nonempty (k ≃ₐ[k] S)` is genuine source existence and deliberately avoids publishing a chosen equivalence. | `:= sorry` |

The root file now imports `CrossRefAttribute` directly rather than relying on
the deprecated `StacksAttribute` compatibility import.

## Root proof-unit manifest

1. `Algebra.IsEpi.algHom_ext` --
   `ReasLib/RingTheory/Algebra/IsEpi.lean`.
2. `Algebra.IsEpi.baseChange` -- same file.
3. `Algebra.IsEpi.faithfullyFlat_bijective` -- same file.
4. `Algebra.IsEpi.subsingleton_or_nonempty_algEquiv` -- same file.
