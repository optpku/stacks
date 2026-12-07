module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback

/-!
# Module pullback between standard big sites

This module records the adjunction used to form inverse images of module
sheaves along canonical pullback morphisms of standard big ringed sites.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u w

namespace AlgebraicGeometry.StandardTopology.Big

/-- Postcomposition preserves sheaves for each standard slice topology. -/
instance moduleMap_isContinuous (τ : StandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) :
    (Over.map f).IsContinuous (τ.overTopology T) (τ.overTopology S) := by
  cases τ <;> infer_instance

/-- The identity on global sections identifies the structure sheaf on `T` with
restriction of the structure sheaf on `S` along postcomposition. -/
def moduleInverseImageStructureMap (τ : StandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) :
    structureSheaf τ T ⟶
      ((Over.map f).sheafPushforwardContinuous RingCat.{u}
        (τ.overTopology T) (τ.overTopology S)).obj (structureSheaf τ S) :=
  ⟨𝟙 (structureSheaf τ T).obj⟩

/-- The canonical inverse image of modules on big sites is restriction along
postcomposition. In particular its values stay in the original module universe. -/
def siteModuleInverseImage (τ : StandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) :
    SheafOfModules.{w} (structureSheaf τ S) ⥤
      SheafOfModules.{w} (structureSheaf τ T) :=
  SheafOfModules.pushforward (F := Over.map f) (moduleInverseImageStructureMap τ f)

/-- On underlying additive presheaves, the inverse image is literal restriction. -/
theorem siteModuleInverseImage_obj_presheaf (τ : StandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S)
    (M : SheafOfModules.{w} (structureSheaf τ S)) :
    ((siteModuleInverseImage τ f).obj M).val.presheaf =
      (Over.map f).op ⋙ M.val.presheaf := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition/pullback adjunction induces the module adjunction
without choosing a left adjoint from an existence certificate. -/
def siteModuleAdjunction (τ : StandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) :
    siteModuleInverseImage τ f ⊣ (pullbackRingedHom τ f).modulePushforward.{w} := by
  letI := pullback_isMorphismOfSites τ f
  refine SheafOfModules.pushforwardPushforwardAdj (Over.mapPullbackAdj f)
    (moduleInverseImageStructureMap τ f) (pullbackRingedHom τ f).structureSheafMap ?_ ?_
  · ext U : 2
    change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (CategoryTheory.Limits.pullback.fst U.unop.hom f).op =
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (CategoryTheory.Limits.pullback.fst U.unop.hom f).op ≫ 𝟙 _
    exact (Category.comp_id _).symm
  · ext U : 2
    change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (CategoryTheory.Limits.pullback.fst (U.unop.hom ≫ f) f).op ≫
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (CategoryTheory.Limits.pullback.lift (𝟙 U.unop.left) U.unop.hom (by simp)).op = 𝟙 _
    rw [← Functor.map_comp, ← op_comp, CategoryTheory.Limits.pullback.lift_fst]
    exact (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map_id _


/-- Module pushforward along the canonical same-topology pullback morphism has
the canonical inverse-image left adjoint in every module universe, as supplied
by `siteModuleAdjunction`. -/
@[instance] theorem pullbackRingedHom_modulePushforward_isRightAdjoint
    (τ : StandardTopology) {S T : Scheme.{u}} (f : T ⟶ S) :
    ((pullbackRingedHom τ f).modulePushforward.{w}).IsRightAdjoint :=
  (siteModuleAdjunction τ f).isRightAdjoint

end AlgebraicGeometry.StandardTopology.Big
