module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along a restricted scheme morphism of the restriction of a module is
canonically isomorphic to the restriction of its pullback. -/
def pullbackRestrictIso {X Y : Scheme.{u}} (j : Y ⟶ X) (U : X.Opens)
    (M : X.Modules) :
    (pullback (j ∣_ U)).obj (M.restrict U.ι) ≅
      ((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι :=
  (pullback (j ∣_ U)).mapIso ((restrictFunctorIsoPullback U.ι).app M) ≪≫
    (pullbackComp (j ∣_ U) U.ι).app M ≪≫
    (pullbackCongr (morphismRestrict_ι j U)).app M ≪≫
    ((pullbackComp (j ⁻¹ᵁ U).ι j).app M).symm ≪≫
    ((restrictFunctorIsoPullback (j ⁻¹ᵁ U).ι).app ((pullback j).obj M)).symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical restriction comparison intertwines the pullback units on the
restricted morphism and on the original morphism. -/
theorem pullbackRestrictIso_unit_app {X Y : Scheme.{u}} (j : Y ⟶ X) (U : X.Opens)
    (M : X.Modules) :
    (restrictAdjunction U.ι).unit.app M ≫
        (pushforward U.ι).map
          ((pullbackPushforwardAdjunction (j ∣_ U)).unit.app (M.restrict U.ι) ≫
            (pushforward (j ∣_ U)).map ((pullbackRestrictIso j U M).hom)) ≫
        (pushforwardComp (j ∣_ U) U.ι).hom.app
          (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι) =
      (pullbackPushforwardAdjunction j).unit.app M ≫
        (pushforward j).map ((restrictAdjunction (j ⁻¹ᵁ U).ι).unit.app
          ((pullback j).obj M)) ≫
        (pushforwardComp (j ⁻¹ᵁ U).ι j).hom.app
          (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι) ≫
        (pushforwardCongr (morphismRestrict_ι j U)).inv.app
          (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι) := by
  let f := j ∣_ U
  let g := U.ι
  let i := (j ⁻¹ᵁ U).ι
  let a := (restrictFunctorIsoPullback g).hom.app M
  let N := ((pullback j).obj M).restrict i
  let b : (pullback f).obj ((pullback g).obj M) ⟶ N :=
    (pullbackComp f g).hom.app M ≫
      (pullbackCongr (morphismRestrict_ι j U)).hom.app M ≫
      (pullbackComp i j).inv.app M ≫
      (restrictFunctorIsoPullback i).inv.app ((pullback j).obj M)
  have hn : (pullbackPushforwardAdjunction f).unit.app (M.restrict g) ≫
      (pushforward f).map ((pullback f).map a ≫ b) =
      a ≫ (pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M) ≫
        (pushforward f).map b := by
    have h := congrArg (fun t ↦ t ≫ (pushforward f).map b)
      ((pullbackPushforwardAdjunction f).unit.naturality a).symm
    simpa only [Functor.id_map, Functor.comp_map, Functor.map_comp,
      Category.assoc] using h
  change (restrictAdjunction g).unit.app M ≫
    (pushforward g).map ((pullbackPushforwardAdjunction f).unit.app (M.restrict g) ≫
      (pushforward f).map ((pullback f).map a ≫ b)) ≫
      (pushforwardComp f g).hom.app N = _
  rw [hn, Functor.map_comp]
  simp only [Category.assoc]
  dsimp only [a]
  erw [restrictFunctorIsoPullback_unit_app_assoc]
  have hc := pullbackComp_homEquiv f g M N b
  simp only [Adjunction.homEquiv_unit] at hc
  simp only [Category.assoc] at hc ⊢
  erw [← hc]
  have hb : (pullbackComp f g).inv.app M ≫ b =
      (pullbackCongr (morphismRestrict_ι j U)).hom.app M ≫
        (pullbackComp i j).inv.app M ≫
        (restrictFunctorIsoPullback i).inv.app ((pullback j).obj M) := by
    simp [b, ← Category.assoc]
  change (pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
    ((pullbackComp f g).inv.app M ≫ b) = _
  rw [hb]
  apply Scheme.Modules.hom_ext
  intro V
  rw [pullbackCongr_homEquiv_app]
  have hi := pullbackComp_restrict_adjunct_app i j M ((pullback j).obj M) (𝟙 _) V
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at hi
  erw [hi]
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id,
    Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_inv_app_app, restrictAdjunction_unit_app_app]
  rfl


end AlgebraicGeometry.Scheme.Modules
