module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Inclusions between fixed fields

This leaf packages the contravariant algebra map on fixed fields induced by an inclusion of
subgroups.  Naming the construction avoids repeatedly unfolding `IntermediateField.inclusion`
when a tower of fixed fields is used downstream.
@stack 0BU6
-/

universe u v

namespace IntermediateField

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- A subgroup inclusion `H ≤ H'` induces the canonical algebra structure of `E^H` over
`E^H'`. -/
@[reducible, stacks 0BU6 "fixed-field algebra map along subgroup inclusion"]
def fixedFieldAlgebraOfLe {H H' : Subgroup Gal(E / F)} (h : H ≤ H') :
    Algebra (fixedField H') (fixedField H) :=
  ((inclusion (fixedField_le h)).toRingHom).toAlgebra

/-- The algebra map of `fixedFieldAlgebraOfLe` is the canonical intermediate-field inclusion. -/
@[stacks 0BU6 "algebra map of the fixed-field inclusion"]
theorem algebraMap_fixedFieldAlgebraOfLe {H H' : Subgroup Gal(E / F)} (h : H ≤ H') :
    @algebraMap (fixedField H') (fixedField H) _ _ (fixedFieldAlgebraOfLe h) =
      (inclusion (fixedField_le h)).toRingHom := rfl

-- Proof strategy: unfold `fixedFieldAlgebraOfLe`; the algebra map of
-- `RingHom.toAlgebra` is definitionally the ring homomorphism induced by the intermediate-field
-- inclusion.

section FiniteGalois

variable [FiniteDimensional F E] [IsGalois F E]

/-- The canonical inclusion tower `E^H' → E^H → E` is compatible for `H ≤ H'`. -/
@[stacks 0BU6 "scalar tower for nested fixed fields"]
theorem fixedField_isScalarTower_of_le {H H' : Subgroup Gal(E / F)} (h : H ≤ H') :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    IsScalarTower (fixedField H') (fixedField H) E := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  apply IsScalarTower.of_algebraMap_smul
  intro x y
  rw [algebraMap_fixedFieldAlgebraOfLe h]
  rfl

-- Proof strategy: install `fixedFieldAlgebraOfLe h`, rewrite its algebra map with
-- `algebraMap_fixedFieldAlgebraOfLe`, and prove the scalar-tower algebra-map identity by
-- extensionality in the ambient field `E`.

/-- If `H` is normal in `H'`, then `E^H / E^H'` is a normal extension.  The displayed algebra
structure is the canonical inclusion selected by `fixedFieldAlgebraOfLe`. -/
@[stacks 0BU6 "normality between nested fixed fields"]
theorem fixedField_normal_of_normal {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    Normal (fixedField H') (fixedField H) := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  let K : IntermediateField (fixedField H') E := extendScalars (fixedField_le h)
  have hK : Normal (fixedField H') K := by
    apply normal_iff_forall_map_le'.mpr
    rintro σ x ⟨a, ha, rfl⟩
    change ∀ τ : H, (τ : Gal(E / F)) (σ a) = σ a
    intro τ
    let s : H' := (subgroupEquivAlgEquiv H').symm σ
    let t : H' := ⟨τ.1, h τ.2⟩
    have ht : t ∈ H.subgroupOf H' := τ.2
    have hc : ((s⁻¹ * t * s : H') : Gal(E / F)) ∈ H :=
      Subgroup.Normal.conj_mem' inferInstance t ht s
    have ha' : ((s⁻¹ * t * s : H') : Gal(E / F)) a = a :=
      (mem_fixedField_iff H a).mp ha _ hc
    have hσ : σ.symm ((τ : Gal(E / F)) (σ a)) = a := ha'
    exact (AlgEquiv.symm_apply_eq σ).mp hσ
  exact hK

-- Proof strategy: use the finite Galois correspondence: normality of `H` inside `H'` makes the
-- fixed field of `H` stable under every automorphism over the fixed field of `H'`.  Regard it
-- as an intermediate field via `extendScalars`, and use the normality criterion by stability.

/-- If `H` is normal in `H'`, the relative fixed-field extension `E^H / E^H'` is Galois. -/
@[stacks 0BU6 "Galois extension between nested fixed fields"]
theorem fixedField_isGalois_of_normal {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    IsGalois (fixedField H') (fixedField H) := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  letI : IsScalarTower (fixedField H') (fixedField H) E :=
    fixedField_isScalarTower_of_le h
  letI : Normal (fixedField H') (fixedField H) := fixedField_normal_of_normal h
  letI : IsGalois (fixedField H') E :=
    IsGalois.tower_top_of_isGalois F (fixedField H') E
  letI : Algebra.IsSeparable (fixedField H') (fixedField H) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (fixedField H') (fixedField H) E
  exact ⟨⟩

-- Proof strategy: install `fixedField_isScalarTower_of_le` and
-- `fixedField_normal_of_normal`; finite-dimensionality and separability descend to intermediate
-- fields, so the standard `IsGalois` constructor gives the relative fixed-field extension.

/-- Restriction of `H'` to `E^H`, viewed as automorphisms over `E^H'`.

The local algebra and normality instances are definitional pins for the canonical fixed-field
inclusion; they are not ambient competing instances. -/
@[reducible, stacks 0BU6 "restriction homomorphism between nested fixed fields"]
noncomputable def fixedFieldRestrictHom {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    H' →* Gal(fixedField H / fixedField H') :=
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  letI : IsScalarTower (fixedField H') (fixedField H) E :=
    fixedField_isScalarTower_of_le h
  letI : Normal (fixedField H') (fixedField H) := fixedField_normal_of_normal h
  (AlgEquiv.restrictNormalHom (fixedField H)).comp
    (subgroupEquivAlgEquiv H').toMonoidHom

/-- Restriction acts on the ambient field by the original subgroup element. -/
theorem fixedFieldRestrictHom_apply
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] (σ : H') (x : fixedField H) :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    (fixedFieldRestrictHom h σ x : E) = (σ : Gal(E / F)) x := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  letI : IsScalarTower (fixedField H') (fixedField H) E :=
    fixedField_isScalarTower_of_le h
  letI : Normal (fixedField H') (fixedField H) := fixedField_normal_of_normal h
  exact AlgEquiv.restrictNormal_commutes (subgroupEquivAlgEquiv H' σ) (fixedField H) x

/-- The subgroup `H`, regarded as a subgroup of `H'`, lies in the kernel of restriction to
`E^H`. -/
@[stacks 0BU6 "kernel inclusion for nested fixed-field restriction"]
theorem subgroupOf_le_ker_fixedFieldRestrictHom
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    H.subgroupOf H' ≤ (fixedFieldRestrictHom h).ker := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  intro σ hσ
  apply MonoidHom.mem_ker.mpr
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [fixedFieldRestrictHom_apply]
  exact (mem_fixedField_iff H (x : E)).mp x.2 σ.1 hσ

-- Proof strategy: unfold membership in `H.subgroupOf H'` and the kernel.  Elements of `H` fix
-- every element of `fixedField H`; evaluate `AlgEquiv.restrictNormalHom` on an arbitrary fixed
-- element and use `IntermediateField.mem_fixedField_iff`.

/-- The kernel of restriction from `H'` to `Gal(E^H/E^H')` is exactly `H`. -/
@[stacks 0BU6 "kernel of nested fixed-field restriction"]
theorem fixedFieldRestrictHom_ker {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    (fixedFieldRestrictHom h).ker = H.subgroupOf H' := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  apply le_antisymm
  · intro σ hσ
    change (σ : Gal(E / F)) ∈ H
    rw [← fixingSubgroup_fixedField H]
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have hx' := congrArg
      (fun g : Gal(fixedField H / fixedField H') => (g ⟨x, hx⟩ : E))
      (MonoidHom.mem_ker.mp hσ)
    rw [fixedFieldRestrictHom_apply] at hx'
    exact hx'
  · exact subgroupOf_le_ker_fixedFieldRestrictHom h

-- Proof strategy: the preceding lemma gives one inclusion.  Conversely, a kernel element fixes
-- every element of `fixedField H`; identify its fixing subgroup with `H` using
-- `IntermediateField.fixingSubgroup_fixedField`.

/-- Restriction from `H'` onto `Gal(E^H/E^H')` is surjective. -/
@[stacks 0BU6 "surjectivity of nested fixed-field restriction"]
theorem fixedFieldRestrictHom_surjective
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    Function.Surjective (fixedFieldRestrictHom h) := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  letI : IsScalarTower (fixedField H') (fixedField H) E :=
    fixedField_isScalarTower_of_le h
  letI : Normal (fixedField H') (fixedField H) := fixedField_normal_of_normal h
  exact (AlgEquiv.restrictNormalHom_surjective
    (F := fixedField H') (K₁ := fixedField H) (E := E)).comp
    (subgroupEquivAlgEquiv H').surjective

-- Proof strategy: apply `AlgEquiv.restrictNormalHom_surjective` to the normal relative extension
-- `fixedField H / fixedField H'`; use the Galois correspondence to lift the resulting ambient
-- automorphism to an element of `H'` and simplify the defining composite.

/-- The restriction homomorphism descends canonically from `H' / H` to
`Gal(E^H/E^H')`. -/
@[reducible, stacks 0BU6 "quotient homomorphism for nested fixed fields"]
noncomputable def fixedFieldQuotientHom {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    H' ⧸ H.subgroupOf H' →* Gal(fixedField H / fixedField H') :=
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  QuotientGroup.lift (H.subgroupOf H') (fixedFieldRestrictHom h)
    (subgroupOf_le_ker_fixedFieldRestrictHom h)

/-- The quotient restriction map identifies `H' / H` with `Gal(E^H/E^H')`. -/
@[stacks 0BU6 "bijectivity of the nested fixed-field quotient map"]
theorem fixedFieldQuotientHom_bijective
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    Function.Bijective (fixedFieldQuotientHom h) := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  constructor
  · rw [QuotientGroup.injective_lift_iff]
    exact (fixedFieldRestrictHom_ker h).symm
  · apply QuotientGroup.lift_surjective_of_surjective
    · exact fixedFieldRestrictHom_surjective h

-- Proof strategy: use `QuotientGroup.injective_lift_iff` with
-- `fixedFieldRestrictHom_ker` for injectivity and
-- `QuotientGroup.lift_surjective_of_surjective` with
-- `fixedFieldRestrictHom_surjective` for surjectivity.

/-- The Galois group of `E^H / E^H'` and the quotient `H' / H` have the same cardinality. -/
@[stacks 0BU6 "cardinality of the nested fixed-field Galois group"]
theorem natCard_gal_fixedField_eq_quotient
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    Nat.card (Gal(fixedField H / fixedField H')) =
    Nat.card (H' ⧸ H.subgroupOf H') := by
  letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
  exact (Nat.card_congr
    (Equiv.ofBijective (fixedFieldQuotientHom h) (fixedFieldQuotientHom_bijective h))).symm

-- Proof strategy: apply `Nat.card_congr` to the equivalence obtained from
-- `Equiv.ofBijective (fixedFieldQuotientHom h) (fixedFieldQuotientHom_bijective h)` and orient
-- the resulting equality as displayed.

/-- On quotient representatives, the fixed-field quotient map is the restriction homomorphism. -/
@[stacks 0BU6 "nested fixed-field quotient map on representatives"]
theorem fixedFieldQuotientHom_mk
    {H H' : Subgroup Gal(E / F)} (h : H ≤ H')
    [Subgroup.Normal (H.subgroupOf H')] (sigma : H') :
    letI : Algebra (fixedField H') (fixedField H) := fixedFieldAlgebraOfLe h
    fixedFieldQuotientHom h (QuotientGroup.mk sigma) = fixedFieldRestrictHom h sigma := by
  rfl

-- Proof strategy: unfold `fixedFieldQuotientHom` and apply `QuotientGroup.lift_mk`; no choice of
-- quotient representative is involved.

end FiniteGalois

end IntermediateField
