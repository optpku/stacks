module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skyscraper sheaves of modules and stalks

This file bundles the module-presheaf skyscraper as a sheaf and lifts the
stalk-skyscraper adjunction to sheaves of modules.  The construction is the
module-valued counterpart of `TopCat.skyscraperSheaf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf CategoryTheory.Sheaf TopCat TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Skyscraper

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The underlying additive presheaf of the module skyscraper satisfies the sheaf condition. -/
theorem atPoint_isSheaf (R : X.Sheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (atPoint R.presheaf x N).presheaf := by
  classical
  let A := (forget₂ (ModuleCat (R.presheaf.stalk x)) AddCommGrpCat.{u}).obj N
  let e (U : (Opens X)ᵒᵖ) :
      (atPoint R.presheaf x N).presheaf.obj U ≅
        (skyscraperPresheaf x A).obj U :=
    if h : x ∈ U.unop then
      (forget₂ (ModuleCat ((ringPresheafOfComm R.presheaf).obj U))
        AddCommGrpCat.{u}).mapIso (eqToIso (obj_eq_of_mem R.presheaf x N U h)) ≪≫
          eqToIso (by rw [skyscraperPresheaf_obj, if_pos h]; rfl)
    else
      (Functor.map_isZero
        (forget₂ (ModuleCat ((ringPresheafOfComm R.presheaf).obj U)) AddCommGrpCat.{u})
        (obj_isZero_of_not_mem R.presheaf x N U h)).isTerminal.uniqueUpToIso
          (by dsimp [skyscraperPresheaf]; rw [if_neg h]; exact terminalIsTerminal)
  let i : (atPoint R.presheaf x N).presheaf ≅ skyscraperPresheaf x A :=
    NatIso.ofComponents e (by
      intro U V f
      by_cases hV : x ∈ V.unop
      · have hU : x ∈ U.unop := f.unop.le hV
        apply (cancel_mono (eqToHom
          (if_pos hV : (skyscraperPresheaf x A).obj V = A))).1
        simp only [e, dif_pos hU, dif_pos hV, Iso.trans_hom, Functor.mapIso_hom,
          eqToIso.hom, Category.assoc, skyscraperPresheaf_map,
          eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
          Category.comp_id]
        ext m
        change (eqToHom (obj_eq_of_mem R.presheaf x N V hV))
            (map R.presheaf x N f m) =
          (eqToHom (obj_eq_of_mem R.presheaf x N U hU)) m
        rw [map_apply_of_mem R.presheaf x N f hV]
        exact ModuleCat.hom_inv_apply
          (eqToIso (obj_eq_of_mem R.presheaf x N V hV)) _
      · have ht : IsTerminal ((skyscraperPresheaf x A).obj V) := by
          dsimp [skyscraperPresheaf]
          rw [if_neg hV]
          exact terminalIsTerminal
        exact ht.hom_ext _ _)
  exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff i).2
    (skyscraperPresheaf_isSheaf x A)

/-- The skyscraper sheaf of modules over `R`, supported at `x` with stalk-module value `N`. -/
@[stacks 007K "skyscraper sheaf of modules"]
noncomputable def sheafAtPoint (R : X.Sheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R) where
  val := atPoint R.presheaf x N
  isSheaf := atPoint_isSheaf R x N

/-- A map of stalk modules induces a morphism of skyscraper sheaves of modules. -/
noncomputable def sheafMapHom (R : X.Sheaf CommRingCat.{u}) (x : X)
    {N N' : ModuleCat.{u} (R.presheaf.stalk x)} (f : N ⟶ N') :
    sheafAtPoint R x N ⟶ sheafAtPoint R x N' :=
  ⟨mapHom R.presheaf x f⟩

/-- Skyscraper sheaves send identity stalk maps to identity morphisms. -/
theorem sheafMapHom_id (R : X.Sheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    sheafMapHom R x (𝟙 N) = 𝟙 (sheafAtPoint R x N) := by
  apply SheafOfModules.hom_ext
  exact mapHom_id R.presheaf x N

/-- Skyscraper sheaves send composites of stalk maps to composites. -/
theorem sheafMapHom_comp (R : X.Sheaf CommRingCat.{u}) (x : X)
    {N N' N'' : ModuleCat.{u} (R.presheaf.stalk x)} (f : N ⟶ N') (g : N' ⟶ N'') :
    sheafMapHom R x (f ≫ g) = sheafMapHom R x f ≫ sheafMapHom R x g := by
  apply SheafOfModules.hom_ext
  exact mapHom_comp R.presheaf x f g

/-- The skyscraper functor from stalk modules to sheaves of modules. -/
@[stacks 007K "skyscraper functor for sheaves of modules"]
noncomputable def sheafFunctorOfCommRing (R : X.Sheaf CommRingCat.{u}) (x : X) :
    ModuleCat.{u} (R.presheaf.stalk x) ⥤
      SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R) where
  obj := sheafAtPoint R x
  map := sheafMapHom R x
  map_id := sheafMapHom_id R x
  map_comp := sheafMapHom_comp R x

/-- Passing from a sheaf-stalk map to a skyscraper-sheaf map and back recovers the stalk map. -/
theorem sheafFrom_to (R : X.Sheaf CommRingCat.{u}) (x : X)
    {F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R)}
    {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : (SheafOfModules.stalkFunctorOfCommRing R x).obj F ⟶ N) :
    fromHom R.presheaf x (toHom R.presheaf x f) = f := from_to R.presheaf x f

/-- Passing from a skyscraper-sheaf map to a sheaf-stalk map and back recovers the sheaf map. -/
theorem sheafTo_from (R : X.Sheaf CommRingCat.{u}) (x : X)
    {F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R)}
    {N : ModuleCat.{u} (R.presheaf.stalk x)} (g : F ⟶ sheafAtPoint R x N) :
    ⟨toHom R.presheaf x (fromHom R.presheaf x g.val)⟩ = g := by
  apply SheafOfModules.hom_ext
  exact to_from R.presheaf x g.val

/-- Maps from the stalk of a module sheaf to `N` are equivalent to maps from the sheaf to the
skyscraper sheaf of `N`. -/
@[stacks 007K "module-sheaf stalk-skyscraper Hom equivalence"]
noncomputable def sheafHomEquiv (R : X.Sheaf CommRingCat.{u}) (x : X)
    (F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R))
    (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    ((SheafOfModules.stalkFunctorOfCommRing R x).obj F ⟶ N) ≃
      (F ⟶ sheafAtPoint R x N) where
  toFun f := ⟨toHom R.presheaf x f⟩
  invFun g := fromHom R.presheaf x g.val
  left_inv := sheafFrom_to R x
  right_inv := sheafTo_from R x

/-- The inverse sheaf-stalk/skyscraper equivalence is natural in the module sheaf. -/
theorem sheafHomEquiv_naturality_left_symm (R : X.Sheaf CommRingCat.{u}) (x : X)
    {F G : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R)}
    {N : ModuleCat.{u} (R.presheaf.stalk x)} (f : F ⟶ G)
    (g : G ⟶ sheafAtPoint R x N) :
    (sheafHomEquiv R x F N).symm (f ≫ g) =
      (SheafOfModules.stalkFunctorOfCommRing R x).map f ≫
        (sheafHomEquiv R x G N).symm g := homEquiv_naturality_left_symm R.presheaf x f.val g.val

/-- The sheaf-stalk/skyscraper equivalence is natural in the stalk module. -/
theorem sheafHomEquiv_naturality_right (R : X.Sheaf CommRingCat.{u}) (x : X)
    {F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm R)}
    {N N' : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : (SheafOfModules.stalkFunctorOfCommRing R x).obj F ⟶ N) (g : N ⟶ N') :
    sheafHomEquiv R x F N' (f ≫ g) =
      sheafHomEquiv R x F N f ≫ sheafMapHom R x g := by
  apply SheafOfModules.hom_ext
  exact homEquiv_naturality_right R.presheaf x f g

/-- The stalk functor on sheaves of modules is left adjoint to the skyscraper-sheaf functor. -/
@[stacks 007K "module-sheaf stalk-skyscraper adjunction"]
noncomputable def sheafAdjunctionOfCommRing (R : X.Sheaf CommRingCat.{u}) (x : X) :
    SheafOfModules.stalkFunctorOfCommRing R x ⊣ sheafFunctorOfCommRing R x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sheafHomEquiv R x
      homEquiv_naturality_left_symm := sheafHomEquiv_naturality_left_symm R x
      homEquiv_naturality_right := sheafHomEquiv_naturality_right R x }

end PresheafOfModules.Skyscraper
