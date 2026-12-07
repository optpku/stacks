# Proof debt: ideal inertia groups

This leaf owns the reusable wild/tame inertia, quotient-action, exact-sequence,
and decomposition-conjugation API for an ideal with a semiring action.

## Concrete data audit

- `Ideal.wildInertia` has the explicit carrier `Ideal.IsWild`; its only deferred
  content is the three subgroup-law proofs.
- `Ideal.inertiaQuotientAction` is the named quotient action constructed by
  `Ideal.Quotient.action`; no new action map is selected by a proof witness.
- `Ideal.tameExtension` explicitly uses the subgroup inclusion and
  `QuotientGroup.mk'`.  Its sole deferred structure field is the Prop-valued
  range/kernel equality.
- `Ideal.inertiaConjHom` is the explicit composite of `MulAut.conjNormal` with
  `Subgroup.subgroupOfEquivOfLe`; its computational map is not a placeholder.

Consequently, `#print axioms` may report `sorryAx` for law or instance fields,
but not for an unspecified carrier, map, quotient, or action.

## Proof-unit manifest

| Declaration or Prop field | Canonical route | Proof status |
| --- | --- | --- |
| `Ideal.map_eq_self_of_mem_inertia` | `Ideal.inertia_le_stabilizer` and the pointwise ideal-action formula. | `:= sorry` |
| `Ideal.smul_mem_of_mem_inertia` | Image membership followed by `map_eq_self_of_mem_inertia`. | `:= sorry` |
| `Ideal.inertia_le_comap` | Pointwise comap membership using `smul_mem_of_mem_inertia`. | `:= sorry` |
| `Ideal.mem_inertia_iff` | `AddSubgroup.mem_inertia` after unfolding the ideal inertia abbreviation. | `:= sorry` |
| `Ideal.isWild_one` | Identity membership and `one_smul`. | `:= sorry` |
| `Ideal.isWild_mul` | Inertia closure plus additivity and stability of `I ^ 2`. | `:= sorry` |
| `Ideal.isWild_inv` | Inertia inversion plus transport of the cotangent displacement through the inverse action. | `:= sorry` |
| `Ideal.mem_wildInertia_iff` | Unfold the explicit subgroup carrier and `Ideal.IsWild`. | `:= sorry` |
| `Ideal.mem_wildInertia_iff_trivial_on_associatedGraded` | Induction over ideal powers, with the reverse direction read at degrees zero and one. | `:= sorry` |
| `Ideal.mem_modSquareInertia_iff` | `Ideal.mem_inertia_iff` applied to `I ^ 2`. | `:= sorry` |
| `Ideal.mem_modSquareInertia_quotient_iff` | `Ideal.Quotient.mk_eq_mk_iff_sub_mem`. | `:= sorry` |
| `Ideal.modSquareInertia_le_wildInertia` | `I ^ 2 ≤ I` and the two membership criteria. | `:= sorry` |
| `Ideal.inertia_isStable` | `Ideal.map_eq_self_of_mem_inertia` for each inertia element. | `:= sorry` |
| `Ideal.inertiaQuotientAction_mk` | `Ideal.Quotient.smulHom_mk` for the named quotient action. | `:= sorry` |
| `Ideal.wildInertia_le_inertia` | First projection of `Ideal.mem_wildInertia_iff`. | `:= sorry` |
| `Ideal.wildInertia_le_stabilizer` | Compose with `Ideal.inertia_le_stabilizer`. | `:= sorry` |
| `Ideal.wildInertia_normal_in_inertia` | Conjugation preserves `I` and `I ^ 2`, via `Subgroup.normal_subgroupOf_iff`. | `:= sorry` Prop instance |
| `Ideal.wildInertia_normal_in_stabilizer` | The same conjugation argument for the full decomposition group. | `:= sorry` Prop instance |
| `Ideal.tameExtension.range_inl_eq_ker_rightHom` | `Subgroup.range_subtype` and `QuotientGroup.ker_mk'`. | `:= sorry` Prop field |
| `Ideal.tameExtension_inl_apply` | Reduction of the explicit subgroup-subtype projection. | `:= sorry` |
| `Ideal.tameExtension_rightHom_apply` | Reduction of the explicit `QuotientGroup.mk'` projection. | `:= sorry` |
| `Ideal.inertiaSubgroup_normal` | Transport Mathlib's inertia normality across `subgroupOfEquivOfLe`. | `:= sorry` Prop instance |
| `Ideal.inertiaConjHom_apply` | `MulAut.conjNormal_apply` after unfolding the explicit transport composite. | `:= sorry` |

## Owner file

All proof units above are owned by
`ReasLib/RingTheory/Ideal/Inertia.lean`.
