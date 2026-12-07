module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.KrullTopology

@[expose] public section

universe u

noncomputable section

namespace AlgEquiv

/-- Restriction to a separable closure determines an algebraic-closure automorphism,
because the remaining extension is purely inseparable. -/
theorem restrictNormal_injective_of_isAlgClosure (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosure K Kbar] [IsSepClosure K Ksep] :
    Function.Injective (AlgEquiv.restrictNormalHom (F := K) (K₁ := Kbar) Ksep) := by
  letI : IsSepClosed Ksep := IsSepClosure.sep_closed K
  letI : Algebra.IsAlgebraic Ksep Kbar := Algebra.IsAlgebraic.tower_top (K := K) Ksep
  intro σ τ h
  have he : σ.toRingHom = τ.toRingHom :=
    IsPurelyInseparable.injective_comp_algebraMap Ksep Kbar Kbar (by
      ext x
      change σ (algebraMap Ksep Kbar x) = τ (algebraMap Ksep Kbar x)
      rw [← σ.restrictNormal_commutes Ksep, ← τ.restrictNormal_commutes Ksep]
      exact congrArg (fun e : Gal(Ksep/K) ↦ algebraMap Ksep Kbar (e x)) h)
  ext x
  exact congrArg (fun e : Kbar →+* Kbar ↦ e x) he

/-- The unique extension of a separable-closure automorphism to an algebraic closure is inverse
to restriction along the closure tower. -/
theorem liftNormal_restrictNormal_of_isAlgClosure (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosure K Kbar] [IsSepClosure K Ksep]
    (σ : Gal(Kbar/K)) :
    (σ.restrictNormal Ksep).liftNormal Kbar = σ := by
  apply restrictNormal_injective_of_isAlgClosure K Kbar Ksep
  exact AlgEquiv.restrict_liftNormal Kbar (σ.restrictNormal Ksep)

/-- Unique extension of separable-closure automorphisms to an algebraic closure preserves
multiplication. -/
theorem liftNormal_mul_of_isAlgClosure (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosure K Kbar] [IsSepClosure K Ksep]
    (σ τ : Gal(Ksep/K)) :
    (σ * τ).liftNormal Kbar = σ.liftNormal Kbar * τ.liftNormal Kbar := by
  apply restrictNormal_injective_of_isAlgClosure K Kbar Ksep
  change ((σ * τ).liftNormal Kbar).restrictNormal Ksep =
    (AlgEquiv.restrictNormalHom Ksep) (σ.liftNormal Kbar * τ.liftNormal Kbar)
  rw [map_mul]
  change ((σ * τ).liftNormal Kbar).restrictNormal Ksep =
    (σ.liftNormal Kbar).restrictNormal Ksep * (τ.liftNormal Kbar).restrictNormal Ksep
  rw [AlgEquiv.restrict_liftNormal, AlgEquiv.restrict_liftNormal,
    AlgEquiv.restrict_liftNormal]

/-- The automorphism groups of a separable closure and an algebraic closure are equivalent by
unique extension and restriction. -/
noncomputable def sepClosureEquivAlgClosure (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosure K Kbar] [IsSepClosure K Ksep] :
    Gal(Ksep/K) ≃* Gal(Kbar/K) where
  toFun σ := σ.liftNormal Kbar
  invFun σ := AlgEquiv.restrictNormalHom Ksep σ
  left_inv σ := by
    change (σ.liftNormal Kbar).restrictNormal Ksep = σ
    exact AlgEquiv.restrict_liftNormal Kbar σ
  right_inv σ := AlgEquiv.liftNormal_restrictNormal_of_isAlgClosure K Kbar Ksep σ
  map_mul' σ τ := AlgEquiv.liftNormal_mul_of_isAlgClosure K Kbar Ksep σ τ

/-- Restriction is the inverse component of the closure automorphism equivalence. -/
theorem sepClosureEquivAlgClosure_symm_apply (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosure K Kbar] [IsSepClosure K Ksep]
    (σ : Gal(Kbar/K)) :
    (sepClosureEquivAlgClosure K Kbar Ksep).symm σ =
      AlgEquiv.restrictNormalHom Ksep σ := rfl

end AlgEquiv

namespace IntermediateField

/-- An open automorphism subgroup contains the fixing subgroup of a finite
separable subextension, including when the ambient field is not separable. -/
theorem exists_finite_separable_fixingSubgroup_le
    (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
    (H : OpenSubgroup Gal(Ω/K)) :
    ∃ L : IntermediateField K Ω,
      FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧ L.fixingSubgroup ≤ H.toSubgroup := by
  obtain ⟨E, hE, hEH⟩ := (krullTopology_mem_nhds_one_iff K Ω (H : Set Gal(Ω/K))).mp
    (H.isOpen.mem_nhds H.one_mem)
  letI : FiniteDimensional K E := hE
  let S := separableClosure K E
  let L := S.map E.val
  have hL : FiniteDimensional K L :=
    LinearEquiv.finiteDimensional (S.equivMap E.val).toLinearEquiv
  have hsep : Algebra.IsSeparable K L := AlgEquiv.Algebra.isSeparable (S.equivMap E.val)
  refine ⟨L, hL, hsep, ?_⟩
  intro σ hσ
  apply hEH
  have hfix : ∀ x ∈ L, σ x = x := (mem_fixingSubgroup_iff L σ).mp hσ
  have he : σ.toRingHom.comp E.val.toRingHom = E.val.toRingHom :=
    IsPurelyInseparable.injective_comp_algebraMap S E Ω (by
      ext x
      change σ (E.val (x : E)) = E.val (x : E)
      exact hfix _ ⟨x.val, x.property, rfl⟩)
  apply (mem_fixingSubgroup_iff E σ).mpr
  intro x hx
  exact congrArg (fun r : E →+* Ω ↦ r ⟨x, hx⟩) he

end IntermediateField

end
