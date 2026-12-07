module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.KanExtension
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.SmallEtale

/-! The small étale site has universe `u`; coefficient rings and module carriers
are deliberately independent universes.  The following bridge is the concrete
constant-coefficient entry used when a `u`-small module is moved to the
`u + 1` carrier universe. -/

/-- Universe lift of a module together with its coefficient ring. -/
def constantModuleUniverseLift (Λ : Type u) [Ring Λ] :
    ModuleCat.{u} Λ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} Λ) :=
  ModuleCat.uliftFunctor.{u + 1} Λ ⋙
    ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).toRingHom

/-- Carrier lift with the coefficient ring held fixed.  This is the bridge used
when the coefficient universe is independent of the site and carrier
universes. -/
def moduleCarrierUniverseLift (Λ : Type v) [Ring Λ] :
    ModuleCat.{w} Λ ⥤ ModuleCat.{max w u} Λ :=
  ModuleCat.uliftFunctor.{u} Λ

@[simp] theorem constantModuleUniverseLift_obj (Λ : Type u) [Ring Λ]
    (M : ModuleCat.{u} Λ) :
    (constantModuleUniverseLift Λ).obj M =
      (ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).toRingHom).obj
        ((ModuleCat.uliftFunctor.{u + 1} Λ).obj M) := rfl

/-- A pointwise Kan extension certificate for arbitrary module carrier and ring
universes.  The only size assumption is the actual colimit instance required by
the comma index; no `EssentiallySmall` witness is selected here. -/
theorem hasLeftKanExtension_module
    {S T : Scheme.{u}} (f : T ⟶ S)
    {Λ : Type v} [Ring Λ]
    (G : S.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ)
    [HasColimitsOfSize.{u, u + 1} (ModuleCat.{w} Λ)] :
    (Scheme.smallEtalePullback f).op.HasLeftKanExtension G := by
  exact (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (Scheme.smallEtalePullback f).op G (fun U ↦
      @HasColimitsOfShape.has_colimit _ _ _ _
        (HasColimitsOfSize.has_colimits_of_shape (C := ModuleCat.{w} Λ)
          (CostructuredArrow (Scheme.smallEtalePullback f).op U)) _)).hasInitial

/-- The Stacks-facing `u + 1` constant-module entrance. -/
theorem hasLeftKanExtension_module_uSucc
    {S T : Scheme.{u}} (f : T ⟶ S) {Λ : Type (u + 1)} [Ring Λ]
    (G : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    [HasColimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} Λ)] :
    (Scheme.smallEtalePullback f).op.HasLeftKanExtension G := by
  exact hasLeftKanExtension_module f G

end AlgebraicGeometry.Scheme.Etale.SmallEtale

end
