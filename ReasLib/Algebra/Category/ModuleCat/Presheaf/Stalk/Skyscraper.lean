module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skyscraper module presheaves and stalks

This file constructs the module-presheaf skyscraper at a point.  On an open containing the point,
its value is a stalk module restricted along the germ map; away from the point, its value is the
zero module.  This gives the module-valued refinement of the usual stalk-skyscraper adjunction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite TopCat
  TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Skyscraper

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false

/-- The value on `U` of the skyscraper module presheaf attached to an `Oₓ`-module: restrict
scalars along `O(U) ⟶ Oₓ` when `x ∈ U`, and use the zero module otherwise. -/
@[stacks 007K "module-presheaf skyscraper value"]
noncomputable def obj (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) (U : (Opens X)ᵒᵖ) :
    ModuleCat ((ringPresheafOfComm O).obj U) :=
  @dite (ModuleCat ((ringPresheafOfComm O).obj U))
    (x ∈ U.unop) (Classical.dec _)
    (fun h => (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N)
    (fun _ => ⊤_ ModuleCat.{u} ((ringPresheafOfComm O).obj U))

/-- On an open containing `x`, the skyscraper value is restriction of scalars along the germ
map. -/
theorem obj_eq_of_mem (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) (U : (Opens X)ᵒᵖ) (h : x ∈ U.unop) :
    obj O x N U =
      (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N := by
  simp [obj, h]

/-- On an open not containing `x`, the skyscraper value is a zero module. -/
theorem obj_isZero_of_not_mem (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) (U : (Opens X)ᵒᵖ) (h : x ∉ U.unop) :
    IsZero (obj O x N U) := by
  rw [show obj O x N U = ⊤_ ModuleCat.{u} ((ringPresheafOfComm O).obj U) by simp [obj, h]]
  exact (isZero_zero _).of_iso HasZeroObject.zeroIsoTerminal.symm

/-- Restriction followed by a germ is the germ from the larger open. -/
theorem germ_comp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) (hV : x ∈ V.unop) :
    (O.germ U.unop x (f.unop.le hV)).hom =
      (O.germ V.unop x hV).hom.comp (O.map f).hom := by
  exact congrArg (fun k => k.hom) (O.germ_res' f x hV).symm

/-- The restriction map of a skyscraper module presheaf.  On neighborhoods of `x` it is the
canonical comparison between two successive scalar restrictions; otherwise it is zero. -/
noncomputable def map (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    obj O x N U ⟶
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).obj
        (obj O x N V) :=
  @dite (obj O x N U ⟶
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).obj
        (obj O x N V))
    (x ∈ V.unop) (Classical.dec _)
    (fun hV =>
      let hU : x ∈ U.unop := f.unop.le hV
      eqToHom (dif_pos hU) ≫
        (ModuleCat.restrictScalarsComp'App
          (O.map f).hom (O.germ V.unop x hV).hom
          (O.germ U.unop x hU).hom
          (congrArg (fun k => k.hom) (O.germ_res' f x hV).symm :
            (O.germ U.unop x hU).hom =
              (O.germ V.unop x hV).hom.comp (O.map f).hom) N).hom ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (eqToHom
            (dif_pos hV : obj O x N V =
              (ModuleCat.restrictScalars (O.germ V.unop x hV).hom).obj N).symm))
    (fun _ => 0)

/-- On neighborhoods, restriction transports a section through its stalk-module value. -/
theorem map_apply_of_mem (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V)
    (hV : x ∈ V.unop) (m : obj O x N U) :
    map O x N f m =
      (eqToHom (obj_eq_of_mem O x N V hV).symm)
        ((eqToHom (obj_eq_of_mem O x N U (f.unop.le hV))) m) := by
  simp only [map, dif_pos hV, ConcreteCategory.comp_apply]
  calc
    _ = (eqToHom (obj_eq_of_mem O x N V hV).symm)
        ((ModuleCat.restrictScalarsComp'App (O.map f).hom
          (O.germ V.unop x hV).hom (O.germ U.unop x (f.unop.le hV)).hom
          (germ_comp O x f hV) N).hom
            ((eqToHom (obj_eq_of_mem O x N U (f.unop.le hV))) m)) :=
      ModuleCat.restrictScalars.map_apply (O.map f).hom
        (eqToHom (obj_eq_of_mem O x N V hV).symm) _
    _ = _ := congrArg (fun n : N => (eqToHom (obj_eq_of_mem O x N V hV).symm) n)
      (ModuleCat.restrictScalarsComp'App_hom_apply (O.map f).hom
        (O.germ V.unop x hV).hom (O.germ U.unop x (f.unop.le hV)).hom
        (germ_comp O x f hV) N _)

/-- Skyscraper restriction maps preserve identities. -/
theorem map_id (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) (U : (Opens X)ᵒᵖ) :
    map O x N (𝟙 U) =
      (ModuleCat.restrictScalarsId'
        ((ringPresheafOfComm O).map (𝟙 U)).hom
        (congrArg RingCat.Hom.hom ((ringPresheafOfComm O).map_id U))).inv.app
          (obj O x N U) := by
  classical
  by_cases h : x ∈ U.unop
  · simp only [map, dif_pos h]
    ext m
    exact ModuleCat.inv_hom_apply (eqToIso (obj_eq_of_mem O x N U h)) m
  · apply (obj_isZero_of_not_mem O x N U h).eq_of_src

/-- Skyscraper restriction maps preserve composition. -/
theorem map_comp (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) {U V W : (Opens X)ᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) :
    map O x N (f ≫ g) =
      map O x N f ≫
        (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).map
          (map O x N g) ≫
        (ModuleCat.restrictScalarsComp'
          ((ringPresheafOfComm O).map f).hom
          ((ringPresheafOfComm O).map g).hom
          ((ringPresheafOfComm O).map (f ≫ g)).hom
          (congrArg RingCat.Hom.hom
            ((ringPresheafOfComm O).map_comp f g))).inv.app (obj O x N W) := by
  classical
  by_cases hW : x ∈ W.unop
  · have hV : x ∈ V.unop := g.unop.le hW
    have hU : x ∈ U.unop := f.unop.le hV
    apply ConcreteCategory.ext_apply
    intro m
    simp only [ConcreteCategory.comp_apply]
    calc
      _ = (eqToHom (obj_eq_of_mem O x N W hW).symm)
          ((eqToHom (obj_eq_of_mem O x N U hU)) m) :=
        map_apply_of_mem O x N (f ≫ g) hW m
      _ = map O x N g (map O x N f m) := by
        symm
        calc
          _ = (eqToHom (obj_eq_of_mem O x N W hW).symm)
              ((eqToHom (obj_eq_of_mem O x N V hV)) (map O x N f m)) :=
            map_apply_of_mem O x N g hW _
          _ = (eqToHom (obj_eq_of_mem O x N W hW).symm)
              ((eqToHom (obj_eq_of_mem O x N V hV))
                ((eqToHom (obj_eq_of_mem O x N V hV).symm)
                  ((eqToHom (obj_eq_of_mem O x N U hU)) m))) :=
            congrArg (fun n : obj O x N V =>
              (eqToHom (obj_eq_of_mem O x N W hW).symm)
                ((eqToHom (obj_eq_of_mem O x N V hV)) n))
              (map_apply_of_mem O x N f hV m)
          _ = _ := congrArg (fun n : N => (eqToHom (obj_eq_of_mem O x N W hW).symm) n)
            (ModuleCat.inv_hom_apply (eqToIso (obj_eq_of_mem O x N V hV)).symm _)
      _ = _ := by
        symm
        calc
          _ = (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).map
              (map O x N g) (map O x N f m) :=
            ModuleCat.restrictScalarsComp'App_inv_apply
              ((ringPresheafOfComm O).map f).hom ((ringPresheafOfComm O).map g).hom
              ((ringPresheafOfComm O).map (f ≫ g)).hom
              (congrArg RingCat.Hom.hom ((ringPresheafOfComm O).map_comp f g))
              (obj O x N W) _
          _ = _ := ModuleCat.restrictScalars.map_apply
            ((ringPresheafOfComm O).map f).hom (map O x N g) _
  · apply (Functor.map_isZero
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map (f ≫ g)).hom)
      (obj_isZero_of_not_mem O x N W hW)).eq_of_tgt

/-- The skyscraper presheaf of modules associated to an `Oₓ`-module. -/
@[stacks 007K "module-presheaf skyscraper"]
noncomputable def atPoint (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) : PresheafOfModules (ringPresheafOfComm O) where
  obj := obj O x N
  map := map O x N
  map_id := map_id O x N
  map_comp := map_comp O x N

/-- The component on `U` of the skyscraper morphism induced by a map of stalk modules. -/
noncomputable def mapApp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {N N' : ModuleCat (O.stalk x)} (f : N ⟶ N') (U : (Opens X)ᵒᵖ) :
    obj O x N U ⟶ obj O x N' U :=
  @dite (obj O x N U ⟶ obj O x N' U)
    (x ∈ U.unop) (Classical.dec _)
    (fun h =>
      eqToHom (dif_pos h) ≫
        (ModuleCat.restrictScalars (O.germ U.unop x h).hom).map f ≫
        eqToHom
          (dif_pos h : obj O x N' U =
            (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N').symm)
    (fun _ => 0)

/-- The components induced by a map of stalk modules commute with skyscraper restriction maps. -/
theorem mapApp_naturality (O : X.Presheaf CommRingCat.{u}) (x : X)
    {N N' : ModuleCat (O.stalk x)} (f : N ⟶ N')
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    map O x N i ≫
        (ModuleCat.restrictScalars ((ringPresheafOfComm O).map i).hom).map
          (mapApp O x f V) =
      mapApp O x f U ≫ map O x N' i := by
  classical
  by_cases hV : x ∈ V.unop
  · have hU : x ∈ U.unop := i.unop.le hV
    simp only [map, mapApp, dif_pos hV, dif_pos hU]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    ext m
    simp [obj, hU, hV, ModuleCat.hom_comp, LinearMap.comp_apply, ConcreteCategory.comp_apply] <;> rfl
  · apply (Functor.map_isZero
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map i).hom)
      (obj_isZero_of_not_mem O x N' V hV)).eq_of_tgt

/-- A map of stalk modules induces a morphism of skyscraper module presheaves. -/
noncomputable def mapHom (O : X.Presheaf CommRingCat.{u}) (x : X)
    {N N' : ModuleCat (O.stalk x)} (f : N ⟶ N') :
    atPoint O x N ⟶ atPoint O x N' where
  app := mapApp O x f
  naturality := mapApp_naturality O x f

/-- Skyscraper sends identity maps of stalk modules to identity morphisms. -/
theorem mapHom_id (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) :
    mapHom O x (𝟙 N) = 𝟙 (atPoint O x N) := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases h : x ∈ U.unop
  · ext m
    simp [mapHom, mapApp, h, obj, eqToHom_map, eqToHom_trans]
    rfl
  · apply (obj_isZero_of_not_mem O x N U h).eq_of_src

/-- Skyscraper sends composites of stalk-module maps to composites. -/
theorem mapHom_comp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {N N' N'' : ModuleCat (O.stalk x)} (f : N ⟶ N') (g : N' ⟶ N'') :
    mapHom O x (f ≫ g) = mapHom O x f ≫ mapHom O x g := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases h : x ∈ U.unop
  · change mapApp O x (f ≫ g) U = mapApp O x f U ≫ mapApp O x g U
    simp only [mapApp, dif_pos h, Functor.map_comp, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] <;>
      simp only [Category.assoc]
  · apply (obj_isZero_of_not_mem O x N U h).eq_of_src

/-- The skyscraper functor from modules over `Oₓ` to presheaves of `O`-modules. -/
@[stacks 007K "module-presheaf skyscraper functor"]
noncomputable def functorOfCommRing (O : X.Presheaf CommRingCat.{u}) (x : X) :
    ModuleCat (O.stalk x) ⥤ PresheafOfModules (ringPresheafOfComm O) where
  obj := atPoint O x
  map := mapHom O x
  map_id := mapHom_id O x
  map_comp := mapHom_comp O x

namespace RestrictScalars

/-- Away from `x`, the two zero maps used in the scalar-change comparison compose to the
identity on the restricted skyscraper value. -/
theorem zero_hom_inv_id {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) (U : (Opens X)ᵒᵖ) (h : x ∉ U.unop) :
    (0 : ((PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
          (atPoint O' x N)).obj U ⟶
        (atPoint O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).obj U) ≫
      0 =
        𝟙 (((PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
          (atPoint O' x N)).obj U) := by
  apply (Functor.map_isZero (ModuleCat.restrictScalars (p.app U).hom)
    (obj_isZero_of_not_mem O' x N U h)).eq_of_src

/-- Away from `x`, the two zero maps used in the scalar-change comparison compose to the
identity on the target skyscraper value. -/
theorem zero_inv_hom_id {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) (U : (Opens X)ᵒᵖ) (h : x ∉ U.unop) :
    (0 : (atPoint O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).obj U ⟶
        ((PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
          (atPoint O' x N)).obj U) ≫
      0 =
        𝟙 ((atPoint O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).obj U) := by
  apply (obj_isZero_of_not_mem O x
    ((ModuleCat.restrictScalars
      (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U h).eq_of_src

/-- Restricting a skyscraper along `O ⟶ O'`, evaluated on one open, agrees with restricting
its stalk module along `Oₓ ⟶ O'ₓ` and then forming the `O`-skyscraper. -/
@[stacks 007K "restriction of skyscraper module sections"]
noncomputable def appIso {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) (U : (Opens X)ᵒᵖ) :
    ((PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
      (atPoint O' x N)).obj U ≅
      (atPoint O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).obj U :=
  @dite (_ ≅ _) (x ∈ U.unop) (Classical.dec _)
    (fun h =>
      eqToIso (congrArg
        (fun M : ModuleCat ((ringPresheafOfComm O').obj U) =>
          (ModuleCat.restrictScalars (p.app U).hom).obj M)
        (dif_pos h : obj O' x N U =
          (ModuleCat.restrictScalars (O'.germ U.unop x h).hom).obj N)) ≪≫
      (ModuleCat.restrictScalarsComp'App
        (p.app U).hom (O'.germ U.unop x h).hom
        ((O'.germ U.unop x h).hom.comp (p.app U).hom) rfl N).symm ≪≫
      (ModuleCat.restrictScalarsCongr
        (congrArg (fun k => k.hom)
          (TopCat.Presheaf.stalkFunctor_map_germ U.unop x h p).symm :
          (O'.germ U.unop x h).hom.comp (p.app U).hom =
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom).comp
              (O.germ U.unop x h).hom)).app N ≪≫
      ModuleCat.restrictScalarsComp'App
        (O.germ U.unop x h).hom
        (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)
        ((((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom).comp
          (O.germ U.unop x h).hom) rfl N ≪≫
      eqToIso
        (dif_pos h : obj O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U =
          (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj
            ((ModuleCat.restrictScalars
              (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).symm)
    (fun h =>
      { hom := 0
        inv := 0
        hom_inv_id := zero_hom_inv_id p x N U h
        inv_hom_id := zero_inv_hom_id p x N U h })

/-- Transport of module objects commutes with restriction of scalars on elements. -/
private theorem restrictScalars_eqToHom_apply {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) {M M' : ModuleCat S} (e : M = M')
    (m : (ModuleCat.restrictScalars f).obj M) :
    (eqToHom (congrArg (ModuleCat.restrictScalars f).obj e)) m = (eqToHom e) m := by
  cases e
  rfl

/-- On a neighborhood, scalar change preserves the underlying stalk-module section. -/
theorem appIso_hom_apply_of_mem {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) (U : (Opens X)ᵒᵖ) (h : x ∈ U.unop)
    (m : (ModuleCat.restrictScalars (p.app U).hom).obj (obj O' x N U)) :
    (appIso p x N U).hom m =
      (eqToHom (obj_eq_of_mem O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U h).symm)
        ((eqToHom (obj_eq_of_mem O' x N U h)) m) := by
  simp only [appIso, dif_pos h, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    ConcreteCategory.comp_apply]
  calc
    _ = (eqToHom (obj_eq_of_mem O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U h).symm)
        ((eqToHom (congrArg (ModuleCat.restrictScalars (p.app U).hom).obj
          (obj_eq_of_mem O' x N U h))) m) := by rfl
    _ = _ := congrArg (fun n : N =>
      (eqToHom (obj_eq_of_mem O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U h).symm) n)
      (restrictScalars_eqToHom_apply (p.app U).hom (obj_eq_of_mem O' x N U h) m)

/-- The sectionwise scalar-change isomorphisms for skyscrapers commute with restriction maps. -/
theorem appIso_naturality {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    ((PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
          (atPoint O' x N)).map f ≫
        (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).map
          (appIso p x N V).hom =
      (appIso p x N U).hom ≫
        (atPoint O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N)).map f := by
  classical
  by_cases hV : x ∈ V.unop
  · have hU : x ∈ U.unop := f.unop.le hV
    apply ConcreteCategory.ext_apply
    intro m
    change (appIso p x N V).hom (map O' x N f m) =
      map O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) f
        ((appIso p x N U).hom m)
    rw [appIso_hom_apply_of_mem p x N V hV, map_apply_of_mem O' x N f hV,
      map_apply_of_mem O x _ f hV, appIso_hom_apply_of_mem p x N U hU]
    exact congrArg (fun n : N =>
      (eqToHom (obj_eq_of_mem O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) V hV).symm) n)
      ((ModuleCat.inv_hom_apply (eqToIso (obj_eq_of_mem O' x N V hV)).symm _).trans
        (ModuleCat.inv_hom_apply (eqToIso (obj_eq_of_mem O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) U hU)).symm _).symm)
  · apply (Functor.map_isZero
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom)
      (obj_isZero_of_not_mem O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) V hV)).eq_of_tgt

/-- Restriction of scalars commutes with the skyscraper construction on a fixed stalk module. -/
@[stacks 007K "restriction of a skyscraper module presheaf"]
noncomputable def objIso {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).obj
        (atPoint O' x N) ≅
      atPoint O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).obj N) :=
  PresheafOfModules.isoMk (appIso p x N)
    (fun _ _ f => appIso_naturality p x N f)

/-- The scalar-change isomorphism for skyscrapers is natural in the stalk module. -/
theorem objIso_naturality {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) {N N' : ModuleCat (O'.stalk x)} (f : N ⟶ N') :
    (PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).map
          (mapHom O' x f) ≫
        (objIso p x N').hom =
      (objIso p x N).hom ≫
        mapHom O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).map f) := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases h : x ∈ U.unop
  · change (ModuleCat.restrictScalars (p.app U).hom).map (mapApp O' x f U) ≫
        (appIso p x N' U).hom =
      (appIso p x N U).hom ≫ mapApp O x
        ((ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).map f) U
    simp only [mapApp, appIso, dif_pos h, Iso.trans_hom, Iso.symm_hom,
      eqToIso.hom, Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    ext m
    simp [obj, h, ModuleCat.hom_comp, LinearMap.comp_apply, ConcreteCategory.comp_apply] <;> rfl
  · apply (Functor.map_isZero (ModuleCat.restrictScalars (p.app U).hom)
      (obj_isZero_of_not_mem O' x N U h)).eq_of_src

/-- The inverse scalar-change comparison for skyscrapers is natural in the stalk module. -/
@[stacks 007K "inverse naturality of restriction for a skyscraper module presheaf"]
theorem objIso_inv_naturality {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) {N N' : ModuleCat (O'.stalk x)} (f : N ⟶ N') :
    mapHom O x
          ((ModuleCat.restrictScalars
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom)).map f) ≫
        (objIso p x N').inv =
      (objIso p x N).inv ≫
        (PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).map
          (mapHom O' x f) := by
  rw [← cancel_mono (objIso p x N').hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [objIso_naturality]
  simp

/-- The forward skyscraper scalar-change comparisons form a natural transformation. -/
@[stacks 007K "forward skyscraper scalar-change natural transformation"]
noncomputable def functorNatTrans {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) :
    functorOfCommRing O' x ⋙
        PresheafOfModules.restrictScalars (ringPresheafOfCommMap p) ⟶
      ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom) ⋙
        functorOfCommRing O x where
  app N := (objIso p x N).hom
  naturality _ _ f := objIso_naturality p x f

/-- The inverse skyscraper scalar-change comparisons form the inverse natural transformation. -/
@[stacks 007K "inverse skyscraper scalar-change natural transformation"]
noncomputable def functorInvNatTrans {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) :
    ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom) ⋙
        functorOfCommRing O x ⟶
      functorOfCommRing O' x ⋙
        PresheafOfModules.restrictScalars (ringPresheafOfCommMap p) where
  app N := (objIso p x N).inv
  naturality _ _ f := objIso_inv_naturality p x f

/-- A component of the forward skyscraper scalar-change transformation is `objIso`. -/
@[simp, stacks 007K "forward skyscraper scalar-change natural transformation component"]
theorem functorNatTrans_app {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (functorNatTrans p x).app N = (objIso p x N).hom := by
  rfl

/-- A component of the inverse skyscraper scalar-change transformation is the inverse of
`objIso`. -/
@[simp, stacks 007K "inverse skyscraper scalar-change natural transformation component"]
theorem functorInvNatTrans_app {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (functorInvNatTrans p x).app N = (objIso p x N).inv := by
  rfl

/-- The forward skyscraper scalar-change transformation followed by its inverse is the identity. -/
@[simp, stacks 007K "skyscraper scalar-change natural transformation forward-inverse law"]
theorem functorNatTrans_hom_inv_id {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) :
    functorNatTrans p x ≫ functorInvNatTrans p x = 𝟙 _ := by
  apply NatTrans.ext
  funext N
  dsimp [functorNatTrans, functorInvNatTrans]
  exact (objIso p x N).hom_inv_id

/-- The inverse skyscraper scalar-change transformation followed by its forward map is the
identity. -/
@[simp, stacks 007K "skyscraper scalar-change natural transformation inverse-forward law"]
theorem functorNatTrans_inv_hom_id {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) :
    functorInvNatTrans p x ≫ functorNatTrans p x = 𝟙 _ := by
  apply NatTrans.ext
  funext N
  dsimp [functorNatTrans, functorInvNatTrans]
  exact (objIso p x N).inv_hom_id

/-- Restriction of scalars commutes naturally with the skyscraper functor. -/
@[stacks 007K "restriction commutes with the skyscraper functor"]
noncomputable def functorIso {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) :
    functorOfCommRing O' x ⋙
        PresheafOfModules.restrictScalars (ringPresheafOfCommMap p) ≅
      ModuleCat.restrictScalars
          (((TopCat.Presheaf.stalkFunctor CommRingCat x).map p).hom) ⋙
        functorOfCommRing O x :=
  { hom := functorNatTrans p x
    inv := functorInvNatTrans p x
    hom_inv_id := functorNatTrans_hom_inv_id p x
    inv_hom_id := functorNatTrans_inv_hom_id p x }

/-- The forward natural transformation of `functorIso` is explicit. -/
@[simp, stacks 007K "skyscraper scalar-change natural isomorphism hom"]
theorem functorIso_hom {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O') (x : X) :
    (functorIso p x).hom = functorNatTrans p x := by
  rfl

/-- The inverse natural transformation of `functorIso` is explicit. -/
@[simp, stacks 007K "skyscraper scalar-change natural isomorphism inverse"]
theorem functorIso_inv {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O') (x : X) :
    (functorIso p x).inv = functorInvNatTrans p x := by
  rfl

/-- A component of `functorIso` is the objectwise skyscraper comparison. -/
@[simp, stacks 007K "skyscraper scalar-change natural isomorphism component"]
theorem functorIso_app {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (functorIso p x).app N = objIso p x N := by
  rfl

/-- The forward component of `functorIso` is the objectwise comparison map. -/
@[simp, stacks 007K "skyscraper scalar-change natural isomorphism hom component"]
theorem functorIso_hom_app {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (functorIso p x).hom.app N = (objIso p x N).hom := by
  rfl

/-- The inverse component of `functorIso` is the objectwise inverse comparison map. -/
@[simp, stacks 007K "skyscraper scalar-change natural isomorphism inverse component"]
theorem functorIso_inv_app {O O' : X.Presheaf CommRingCat.{u}} (p : O ⟶ O')
    (x : X) (N : ModuleCat (O'.stalk x)) :
    (functorIso p x).inv.app N = (objIso p x N).inv := by
  rfl

end RestrictScalars

/-- The component of the adjunction map from a module presheaf to a skyscraper.  On a
neighborhood it is the germ map followed by the given map of stalk modules, and away from the
point it is zero. -/
noncomputable def toApp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N)
    (U : (Opens X)ᵒᵖ) : F.obj U ⟶ obj O x N U :=
  @dite (F.obj U ⟶ obj O x N U) (x ∈ U.unop) (Classical.dec _)
    (fun h =>
      PresheafOfModules.germToStalk F x U.unop h ≫
        (ModuleCat.restrictScalars (O.germ U.unop x h).hom).map f ≫
        eqToHom
          (dif_pos h : obj O x N U =
            (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N).symm)
    (fun _ => 0)

/-- On a neighborhood of `x`, `toApp` is the germ map followed by the given stalk-module map. -/
theorem toApp_of_mem (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N)
    (U : (Opens X)ᵒᵖ) (h : x ∈ U.unop) :
    toApp O x f U =
      PresheafOfModules.germToStalk F x U.unop h ≫
        (ModuleCat.restrictScalars (O.germ U.unop x h).hom).map f ≫
        eqToHom (obj_eq_of_mem O x N U h).symm := by
  simp [toApp, h, obj_eq_of_mem]

/-- The components of the map to a skyscraper commute with restriction. -/
theorem toApp_naturality (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    F.map i ≫
        (ModuleCat.restrictScalars ((ringPresheafOfComm O).map i).hom).map
          (toApp O x f V) =
      toApp O x f U ≫ map O x N i := by
  classical
  by_cases hV : x ∈ V.unop
  · have hU : x ∈ U.unop := i.unop.le hV
    rw [← cancel_mono ((ModuleCat.restrictScalars (O.map i).hom).map
      (eqToHom (obj_eq_of_mem O x N V hV)))]
    simp only [toApp, map, dif_pos hV, dif_pos hU, Functor.map_comp,
      Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    ext m
    change f (TopCat.Presheaf.germ F.presheaf V.unop x hV (F.presheaf.map i m)) =
      f (TopCat.Presheaf.germ F.presheaf U.unop x hU m)
    rw [TopCat.Presheaf.germ_res_apply']
  · apply (Functor.map_isZero
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map i).hom)
      (obj_isZero_of_not_mem O x N V hV)).eq_of_tgt

/-- A map from a module-presheaf stalk to `N` induces a map of the presheaf into the skyscraper
of `N`. -/
noncomputable def toHom (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N) :
    F ⟶ atPoint O x N where
  app := toApp O x f
  naturality := toApp_naturality O x f

/-- The neighborhood leg associated to a map into a skyscraper, with codomain the underlying
additive group of its stalk-module value. -/
noncomputable def leg (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) (U : (OpenNhds x)ᵒᵖ) :
    (((OpenNhds.inclusion x).op ⋙ F.presheaf).obj U) ⟶
      (forget₂ (ModuleCat (O.stalk x)) AddCommGrpCat.{u}).obj N :=
  (forget₂
      (ModuleCat ((ringPresheafOfComm O).obj
        ((OpenNhds.inclusion x).op.obj U))) AddCommGrpCat.{u}).map
    (g.app ((OpenNhds.inclusion x).op.obj U) ≫
      eqToHom (dif_pos U.unop.2))

/-- The neighborhood legs associated to a map into a skyscraper are compatible with
restriction. -/
theorem leg_naturality (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) {U V : (OpenNhds x)ᵒᵖ} (i : U ⟶ V) :
    (((OpenNhds.inclusion x).op ⋙ F.presheaf).map i) ≫ leg O x g V =
      leg O x g U := by
  ext m
  let j := (OpenNhds.inclusion x).op.map i
  have hV : x ∈ ((OpenNhds.inclusion x).op.obj V).unop := V.unop.2
  have hU : x ∈ ((OpenNhds.inclusion x).op.obj U).unop := U.unop.2
  change (eqToHom (obj_eq_of_mem O x N _ hV)) (g.app _ (F.map j m)) =
    (eqToHom (obj_eq_of_mem O x N _ hU)) (g.app _ m)
  rw [PresheafOfModules.naturality_apply g j m]
  change (eqToHom (obj_eq_of_mem O x N _ hV)) (map O x N j (g.app _ m)) = _
  simp only [map, dif_pos hV, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
    ModuleCat.restrictScalarsComp'App_hom_apply]
  exact congrArg (fun k => k ((eqToHom (obj_eq_of_mem O x N _ hU)) (g.app _ m)))
    (show (eqToHom (obj_eq_of_mem O x N _ hV)) ∘
      (eqToHom (obj_eq_of_mem O x N _ hV).symm) = id from by
        funext n
        exact ModuleCat.inv_hom_apply (eqToIso (obj_eq_of_mem O x N _ hV)).symm n)

/-- The cocone from the neighborhood diagram of `F` to the value of a skyscraper. -/
noncomputable def cocone (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) : Cocone ((OpenNhds.inclusion x).op ⋙ F.presheaf) where
  pt := (forget₂ (ModuleCat (O.stalk x)) AddCommGrpCat.{u}).obj N
  ι :=
    { app := leg O x g
      naturality := fun _ _ i => leg_naturality O x g i }

/-- The additive map out of the stalk induced by a morphism into a skyscraper. -/
noncomputable def addMap (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.presheaf x ⟶
      (forget₂ (ModuleCat (O.stalk x)) AddCommGrpCat.{u}).obj N :=
  colimit.desc _ (cocone O x g)

/-- The additive map induced by `g` sends a germ to the corresponding neighborhood component of
`g`. -/
theorem addMap_germ (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) (U : Opens X) (h : x ∈ U) (m : F.obj (op U)) :
    addMap O x g (TopCat.Presheaf.germ F.presheaf U x h m) =
      eqToHom (obj_eq_of_mem O x N (op U) h) (g.app (op U) m) := by
  dsimp [addMap, TopCat.Presheaf.germ]
  exact colimit.ι_desc_apply _ _ _

/-- The additive map induced by a morphism into a skyscraper is linear over `Oₓ`. -/
theorem addMap_smul (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) (r : O.stalk x)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.presheaf x) :
    addMap O x g (r • m) =
      HSMul.hSMul (α := O.stalk x) (β := N) r (addMap O x g m) := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq O r
  obtain ⟨V, hVU, hV, b, rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq F.presheaf m hU
  rw [← O.germ_res_apply (homOfLE hVU) x hV a,
    ← PresheafOfModules.germ_smul F x V hV, addMap_germ, addMap_germ]
  exact (g.app (op V) ≫ eqToHom (obj_eq_of_mem O x N (op V) hV)).hom.map_smul
    (O.map (homOfLE hVU).op a) b

/-- A map from `F` into the skyscraper of `N` induces a linear map `Fₓ ⟶ N`. -/
noncomputable def fromHom (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) :
    PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N :=
  ModuleCat.ofHom
    { toFun := addMap O x g
      map_add' := (addMap O x g).hom.map_add
      map_smul' := addMap_smul O x g }

/-- Passing from a stalk map to a skyscraper map and back recovers the stalk map. -/
theorem from_to (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N) :
    fromHom O x (toHom O x f) = f := by
  apply ModuleCat.hom_ext
  ext m
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  change addMap O x (toHom O x f)
      (TopCat.Presheaf.germ F.presheaf U x hU s) = _
  rw [addMap_germ]
  change (eqToHom (obj_eq_of_mem O x N (op U) hU))
      ((toApp O x f (op U)) s) = _
  rw [toApp_of_mem O x f (op U) hU]
  rw [← ConcreteCategory.comp_apply]
  simp [ConcreteCategory.comp_apply, eqToHom_trans,
    PresheafOfModules.germToStalk_apply]
  rfl

/-- Passing from a skyscraper map to a stalk map and back recovers the skyscraper map. -/
theorem to_from (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (g : F ⟶ atPoint O x N) :
    toHom O x (fromHom O x g) = g := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases h : x ∈ U.unop
  · ext m
    change (ModuleCat.Hom.hom (toApp O x (fromHom O x g) U)) m = _
    rw [toApp_of_mem O x (fromHom O x g) U h]
    change (eqToHom (obj_eq_of_mem O x N U h).symm)
        ((addMap O x g) (TopCat.Presheaf.germ F.presheaf U.unop x h m)) = _
    rw [addMap_germ]
    rw [← ConcreteCategory.comp_apply]
    simp [eqToHom_trans]
  · apply (obj_isZero_of_not_mem O x N U h).eq_of_tgt

/-- Maps from the stalk of `F` to `N` are equivalent to maps from `F` to the skyscraper of
`N`. -/
@[stacks 007K "module-presheaf stalk-skyscraper Hom equivalence"]
noncomputable def homEquiv (O : X.Presheaf CommRingCat.{u}) (x : X)
    (F : PresheafOfModules (ringPresheafOfComm O)) (N : ModuleCat (O.stalk x)) :
    (PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N) ≃
      (F ⟶ atPoint O x N) where
  toFun := toHom O x
  invFun := fromHom O x
  left_inv := from_to O x
  right_inv := to_from O x

/-- The inverse stalk-skyscraper Hom equivalence is natural in the module presheaf. -/
theorem homEquiv_naturality_left_symm (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F G : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : F ⟶ G) (g : G ⟶ atPoint O x N) :
    (homEquiv O x F N).symm (f ≫ g) =
      PresheafOfModules.stalkMapOfCommRing f x ≫
        (homEquiv O x G N).symm g := by
  apply ModuleCat.hom_ext
  ext m
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  have hs : PresheafOfModules.stalkMapOfCommRing f x
      (TopCat.Presheaf.germ F.presheaf U x hU s) =
      TopCat.Presheaf.germ G.presheaf U x hU (f.app (op U) s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU
      ((PresheafOfModules.toPresheaf _).map f) s
  change addMap O x (f ≫ g) (TopCat.Presheaf.germ F.presheaf U x hU s) =
    addMap O x g ((PresheafOfModules.stalkMapOfCommRing f x)
      (TopCat.Presheaf.germ F.presheaf U x hU s))
  rw [hs, addMap_germ, addMap_germ]
  rfl

/-- The stalk-skyscraper Hom equivalence is natural in the stalk module. -/
theorem homEquiv_naturality_right (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N N' : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N) (g : N ⟶ N') :
    homEquiv O x F N' (f ≫ g) =
      homEquiv O x F N f ≫ mapHom O x g := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases h : x ∈ U.unop
  · change toApp O x (f ≫ g) U = toApp O x f U ≫ mapApp O x g U
    simp only [toApp, mapApp, dif_pos h, Functor.map_comp, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] <;>
      simp only [Category.assoc]
  · apply (obj_isZero_of_not_mem O x N' U h).eq_of_tgt

/-- The stalk functor for module presheaves over a commutative-ring presheaf is left adjoint to
the skyscraper functor. -/
noncomputable def adjunctionOfCommRing (O : X.Presheaf CommRingCat.{u}) (x : X) :
    PresheafOfModules.stalkFunctorOfCommRing O x ⊣ functorOfCommRing O x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv O x
      homEquiv_naturality_left_symm := homEquiv_naturality_left_symm O x
      homEquiv_naturality_right := homEquiv_naturality_right O x }

end PresheafOfModules.Skyscraper
