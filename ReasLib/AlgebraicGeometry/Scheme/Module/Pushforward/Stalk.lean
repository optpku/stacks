module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Stalks of pushforward modules

This file defines the canonical map from the stalk of a pushforward module to the original
stalk after restriction of scalars and records a singleton-fiber criterion for this map to be an
isomorphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
/-- The additive stalk map from a pushforward module is semilinear for the local-ring map
induced by the scheme morphism. -/
theorem stalkPushforward_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (ℱ : X.Modules) (x : X)
    (r : Y.presheaf.stalk (f x))
    (m : RingedSpace.stalkModuleCat ((pushforward f).obj ℱ) (f x)) :
    TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x (r • m) =
      (f.stalkMap x).hom r •
        TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x m := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
  obtain ⟨V, hVU, hV, b, rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq ((pushforward f).obj ℱ).presheaf m hU
  rw [← Y.presheaf.germ_res_apply (homOfLE hVU) (f x) hV a]
  erw [← PresheafOfModules.germ_smul (R := Y.presheaf)
    ((pushforward f).obj ℱ).val (f x) V hV]
  have hmap (s : Γ((pushforward f).obj ℱ, V)) :
      TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x
          (TopCat.Presheaf.germ ((pushforward f).obj ℱ).presheaf V (f x) hV s) =
        TopCat.Presheaf.germ ℱ.presheaf (f ⁻¹ᵁ V) x hV s :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat f.base ℱ.presheaf V x hV) s
  erw [hmap, hmap, f.germ_stalkMap_apply]
  exact PresheafOfModules.germ_smul (R := X.presheaf) ℱ.val x (f ⁻¹ᵁ V) hV _ _

/-- The canonical map from the stalk of a pushed-forward scheme module to the original stalk,
viewed after restriction of scalars along the local-ring map. -/
noncomputable def stalkPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (ℱ : X.Modules) (x : X) :
    RingedSpace.stalkModuleCat ((pushforward f).obj ℱ) (f x) ⟶
      (ModuleCat.restrictScalars (f.stalkMap x).hom).obj
        (RingedSpace.stalkModuleCat ℱ x) :=
  (ModuleCat.semilinearMapAddEquiv (f.stalkMap x).hom
    (RingedSpace.stalkModuleCat ((pushforward f).obj ℱ) (f x))
    (RingedSpace.stalkModuleCat ℱ x))
    { toFun := TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x
      map_add' :=
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x).hom.map_add
      map_smul' := stalkPushforward_smul f ℱ x }

/-- The underlying function of `stalkPushforward` is the usual presheaf stalk-pushforward map. -/
@[simp]
theorem stalkPushforward_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (ℱ : X.Modules) (x : X)
    (m : RingedSpace.stalkModuleCat ((pushforward f).obj ℱ) (f x)) :
    stalkPushforward f ℱ x m =
      TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.val.presheaf x m := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The module stalk-pushforward map is an isomorphism at a point when the underlying map is
closed and that point is the unique point of its fiber. -/
theorem stalkPushforward_isIso_of_isClosedMap_of_fiber_eq_singleton
    {X Y : Scheme.{u}} (f : X ⟶ Y) (ℱ : X.Modules) (x : X)
    (h_closed : IsClosedMap f) (h_fiber : f ⁻¹' {f x} = {x}) :
    IsIso (stalkPushforward f ℱ x) := by
  have hnbhd (U : X.Opens) (hxU : x ∈ U) :
      ∃ V : Y.Opens, f x ∈ V ∧ f ⁻¹ᵁ V ≤ U := by
    let V : Y.Opens := ⟨(f '' (U : Set X)ᶜ)ᶜ,
      (h_closed _ U.isOpen.isClosed_compl).isOpen_compl⟩
    refine ⟨V, ?_, ?_⟩
    · rintro ⟨z, hzU, hzx⟩
      have hz : z ∈ f ⁻¹' {f x} := hzx
      rw [h_fiber, Set.mem_singleton_iff] at hz
      exact hzU (hz.symm ▸ hxU)
    · intro z hzV
      by_contra hzU
      exact hzV ⟨z, hzU, rfl⟩
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro s t hst
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq ((pushforward f).obj ℱ).presheaf s
    obtain ⟨V, hxV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq ((pushforward f).obj ℱ).presheaf t
    change TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.presheaf x
        (TopCat.Presheaf.germ ((pushforward f).obj ℱ).presheaf U (f x) hxU a) =
      TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.presheaf x
        (TopCat.Presheaf.germ ((pushforward f).obj ℱ).presheaf V (f x) hxV b) at hst
    erw [TopCat.Presheaf.stalkPushforward_germ_apply,
      TopCat.Presheaf.stalkPushforward_germ_apply] at hst
    obtain ⟨W, hxW, iWU, iWV, heq⟩ := ℱ.presheaf.germ_eq x hxU hxV a b hst
    obtain ⟨T₀, hxT₀, hT₀W⟩ := hnbhd W hxW
    let T := T₀ ⊓ U ⊓ V
    have hxT : f x ∈ T := ⟨⟨hxT₀, hxU⟩, hxV⟩
    have hTU : T ≤ U := inf_le_left.trans inf_le_right
    have hTV : T ≤ V := inf_le_right
    have hTW : f ⁻¹ᵁ T ≤ W := fun z hz ↦ hT₀W hz.1.1
    apply TopCat.Presheaf.germ_ext ((pushforward f).obj ℱ).presheaf T hxT
      (homOfLE hTU) (homOfLE hTV)
    change ℱ.presheaf.map ((Opens.map f.base).map (homOfLE hTU)).op a =
      ℱ.presheaf.map ((Opens.map f.base).map (homOfLE hTV)).op b
    have heq' := congrArg (fun m ↦ ℱ.presheaf.map (homOfLE hTW).op m) heq
    simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp] using! heq'
  · intro s
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq ℱ.presheaf s
    obtain ⟨V, hxV, hVU⟩ := hnbhd U hxU
    refine ⟨TopCat.Presheaf.germ ((pushforward f).obj ℱ).presheaf V (f x) hxV
      (ℱ.presheaf.map (homOfLE hVU).op a), ?_⟩
    change TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base ℱ.presheaf x _ = _
    erw [TopCat.Presheaf.stalkPushforward_germ_apply]
    exact ℱ.presheaf.germ_res_apply (homOfLE hVU) x hxV a

end AlgebraicGeometry.Scheme.Modules
