module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.FreeRing

/-!
# Sheaf composition on slice sites

This leaf records sheaf composition on a slice for functors preserving limits
of the size of the site.  Sheaf composition on the base site alone does not
imply sheaf composition on its slices.
-/

@[expose] public section

universe uC vC uA vA uB vB

open CategoryTheory

namespace CommRingCat

/-- Forgetting commutativity preserves existing limits of arbitrary size. -/
theorem forget₂Ring_preservesLimitsOfArbitrarySize :
    Limits.PreservesLimitsOfSize.{vC, uC} (forget₂ CommRingCat.{uA} RingCat.{uA}) := by
  constructor
  intro I _
  constructor
  intro F
  constructor
  intro c hc
  let e : coyoneda.obj
      (Opposite.op (CommRingCat.of (MvPolynomial PUnit.{uA + 1} ℤ))) ≅
      forget CommRingCat.{uA} :=
    NatIso.ofComponents (fun R ↦ Equiv.toIso
      { toFun := fun α ↦ MvPolynomial.homEquiv α.hom PUnit.unit
        invFun := fun r ↦ CommRingCat.ofHom (MvPolynomial.homEquiv.symm (fun _ ↦ r))
        left_inv := fun α ↦ by
          apply CommRingCat.hom_ext
          apply MvPolynomial.homEquiv.injective
          change MvPolynomial.homEquiv
            (MvPolynomial.homEquiv.symm (fun _ ↦ MvPolynomial.homEquiv α.hom PUnit.unit)) = _
          rw [MvPolynomial.homEquiv.apply_symm_apply]
        right_inv := fun r ↦
          congrFun (MvPolynomial.homEquiv.apply_symm_apply (fun _ ↦ r)) PUnit.unit })
      (fun α ↦ by ext g; rfl)
  letI : Limits.PreservesLimitsOfSize.{vC, uC} (forget CommRingCat.{uA}) :=
    Limits.preservesLimits_of_natIso e
  letI : Limits.HasLimit F := ⟨⟨c, hc⟩⟩
  letI : Limits.HasLimit (F ⋙ forget CommRingCat.{uA}) :=
    ⟨⟨_, Limits.isLimitOfPreserves (forget CommRingCat.{uA}) hc⟩⟩
  letI : Small.{uA} (F ⋙ forget CommRingCat.{uA}).sections :=
    (Limits.Types.hasLimit_iff_small_sections _).mp inferInstance
  letI : Small.{uA}
      ((F ⋙ forget₂ CommRingCat.{uA} RingCat.{uA}) ⋙ forget RingCat.{uA}).sections :=
    inferInstanceAs <| Small.{uA} (F ⋙ forget CommRingCat.{uA}).sections
  letI : Limits.PreservesLimit F (forget₂ CommRingCat.{uA} RingCat.{uA}) :=
    Limits.preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit F)
      (RingCat.limitConeIsLimit (F ⋙ forget₂ CommRingCat.{uA} RingCat.{uA}))
  exact ⟨Limits.isLimitOfPreserves (forget₂ CommRingCat.{uA} RingCat.{uA}) hc⟩

end CommRingCat

namespace CategoryTheory.GrothendieckTopology

/-- A functor preserving limits of the size of the site preserves sheaves after
composition on every slice site.  No existence of limits in the coefficient
categories is required. -/
theorem hasSheafCompose_over
    {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C)
    {A : Type uA} {B : Type uB}
    [Category.{vA} A] [Category.{vB} B]
    (F : A ⥤ B) [Limits.PreservesLimitsOfSize.{vC, max uC vC} F] (U : C) :
    (J.over U).HasSheafCompose F :=
  hasSheafCompose_of_preservesLimitsOfSize (J.over U) (F := F)

/-- Limit preservation supplies canonical sheaf composition on every slice.
The base-site `HasSheafCompose` property alone is insufficient. -/
instance HasSheafCompose.over
    {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C)
    {A : Type uA} {B : Type uB}
    [Category.{vA} A] [Category.{vB} B]
    (F : A ⥤ B) [Limits.PreservesLimitsOfSize.{vC, max uC vC} F] (U : C) :
    (J.over U).HasSheafCompose F :=
  hasSheafCompose_over J F U

/-- The underlying-set functor preserves sheaves on slices of an arbitrary site. -/
instance HasSheafCompose.overForgetRing
    {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose (forget RingCat.{uA})] (U : C) :
    (J.over U).HasSheafCompose (forget RingCat.{uA}) := by
  let e : coyoneda.obj (Opposite.op (RingCat.of (FreeRing PUnit.{uA + 1}))) ≅
      forget RingCat.{uA} :=
    NatIso.ofComponents (fun R ↦ Equiv.toIso
      { toFun := fun α ↦ α.hom (FreeRing.of PUnit.unit)
        invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
        left_inv := fun α ↦ by
          apply RingCat.hom_ext
          apply FreeRing.hom_ext
          intro x
          cases x
          exact FreeRing.lift_of _ _
        right_inv := fun r ↦ FreeRing.lift_of _ _ })
      (fun α ↦ by ext g; rfl)
  letI : Limits.PreservesLimitsOfSize.{vC, max uC vC} (forget RingCat.{uA}) :=
    Limits.preservesLimits_of_natIso e
  exact hasSheafCompose_over J (forget RingCat.{uA}) U

/-- The underlying-ring functor preserves sheaves on slices of an arbitrary site.
Keeping the base-site evidence explicit preserves the existing ringed-site API. -/
instance HasSheafCompose.overForgetCommRing
    {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose (forget₂ CommRingCat.{uA} RingCat.{uA})] (U : C) :
    (J.over U).HasSheafCompose (forget₂ CommRingCat.{uA} RingCat.{uA}) := by
  letI : Limits.PreservesLimitsOfSize.{vC, max uC vC}
      (forget₂ CommRingCat.{uA} RingCat.{uA}) :=
    CommRingCat.forget₂Ring_preservesLimitsOfArbitrarySize
  exact hasSheafCompose_over J (forget₂ CommRingCat.{uA} RingCat.{uA}) U

end CategoryTheory.GrothendieckTopology
