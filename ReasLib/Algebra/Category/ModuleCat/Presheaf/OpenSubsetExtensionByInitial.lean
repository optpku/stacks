module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Colimits
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Properties
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PushforwardAdjunction
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Extension by zero for presheaves of modules on open subspaces

This module owns the module-presheaf specialization of extension by an initial object along an
open subspace inclusion. The coefficient-category-generic construction and its presheaf
adjunction are owned by `TopCat.Presheaf.ExtensionByInitial`; sheafification and the sheaf-level
adjunction live in the corresponding `TopCat.Sheaf.ExtensionByInitial` owner.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace TopologicalSpace.Opens
open CategoryTheory.Limits
open TopCat.Opens.Subspace
open scoped ZeroObject

noncomputable section

universe u w

section Modules

variable {X : TopCat.{u}}

namespace PresheafOfModules.OpenSubset.ExtensionByZero

/-- The chosen initial object of `AddCommGrpCat` has a subsingleton carrier. -/
-- Local instance justification (instance diamond): keep the initial-object carrier fact scoped
-- to the extension construction instead of competing globally with zero-object instances.
local instance instSubsingletonInitialAddCommGrpCat :
    Subsingleton (⊥_ AddCommGrpCat.{u}) :=
  AddCommGrpCat.subsingleton_of_isZero initialIsInitial.isZero

/-- The chosen zero object of `AddCommGrpCat` has a subsingleton carrier. -/
-- Local instance justification (instance diamond): keep the zero-object carrier fact scoped to
-- the extension construction instead of competing globally with initial-object instances.
local instance instSubsingletonZeroAddCommGrpCat :
    Subsingleton (0 : AddCommGrpCat.{u}) :=
  AddCommGrpCat.subsingleton_of_isZero (isZero_zero _)

/-- The objectwise ambient-ring module structure on additive extension by zero, obtained by
restriction of scalars on opens contained in `U` and by the unique action on the zero object
otherwise. -/
@[reducible] noncomputable def moduleStructure
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) (V : (Opens X)ᵒᵖ) :
    Module (𝒪X.obj V) (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) := by
  classical
  by_cases hV : V.unop ≤ U
  · let αV : 𝒪X.obj V ⟶ 𝒪U.obj (op (TopCat.Opens.Subspace.preimageOpen U V.unop)) := by
      simpa using α.app V
    -- Local instance justification (defeq pin): the returned action must use restriction of
    -- scalars along the component `αV` on this exact preimage open.
    letI : Module (𝒪X.obj V) (ℱ.presheaf.obj (op (TopCat.Opens.Subspace.preimageOpen U V.unop))) :=
      Module.compHom (ℱ.presheaf.obj (op (TopCat.Opens.Subspace.preimageOpen U V.unop))) αV.hom
    change Module (𝒪X.obj V)
      (TopCat.Presheaf.ExtensionByInitial.value (C := AddCommGrpCat.{u}) U ℱ.presheaf V)
    rw [TopCat.Presheaf.ExtensionByInitial.value_eq_of_le (C := AddCommGrpCat.{u}) U ℱ.presheaf hV]
    infer_instance
  · change Module (𝒪X.obj V)
      (TopCat.Presheaf.ExtensionByInitial.value (C := AddCommGrpCat.{u}) U ℱ.presheaf V)
    rw [TopCat.Presheaf.ExtensionByInitial.value_eq_of_not_le (C := AddCommGrpCat.{u}) U ℱ.presheaf hV]
    exact
      { smul := fun _ _ ↦ 0
        one_smul := fun _ ↦ Subsingleton.elim _ _
        mul_smul := fun _ _ _ ↦ Subsingleton.elim _ _
        smul_zero := fun _ ↦ Subsingleton.elim _ _
        smul_add := fun _ _ _ ↦ Subsingleton.elim _ _
        add_smul := fun _ _ _ ↦ Subsingleton.elim _ _
        zero_smul := fun _ ↦ Subsingleton.elim _ _ }

end PresheafOfModules.OpenSubset.ExtensionByZero

namespace PresheafOfModules.OpenSubset.ExtensionByZero
/-- Outside the open subspace, the additive extension restriction map is zero. -/
private theorem presheafMap_eq_zero_of_not_le
    (U : Opens X) (ℱ : (TopCat.Opens.Subspace.space U).Presheaf AddCommGrpCat.{u})
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) (hV : ¬ V.unop ≤ U) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).map i = 0 := by
  classical
  change TopCat.Presheaf.ExtensionByInitial.map U ℱ i = 0
  simp only [TopCat.Presheaf.ExtensionByInitial.map, dif_neg hV]
  rw [initialIsInitial.isZero.eq_of_src (initial.to _) 0, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Transporting both module structures and a semilinear map across object equalities
preserves semilinearity. -/
private theorem eqToHom_conjugate_smul
    {R S : Type u} [Ring R] [Ring S]
    {A A' B B' : AddCommGrpCat.{u}} (eA : A = A') (eB : B = B')
    [Module R A'] [Module S B'] (ρ : R →+* S) (f : A' ⟶ B')
    (hf : ∀ (r : R) (x : A'), f (r • x) = ρ r • f x) (r : R) (x : A) :
    letI : Module R A := (congrArg (fun C : AddCommGrpCat.{u} ↦ Module R C) eA).mpr
      (inferInstanceAs (Module R A'))
    letI : Module S B := (congrArg (fun C : AddCommGrpCat.{u} ↦ Module S C) eB).mpr
      (inferInstanceAs (Module S B'))
    (eqToHom eA ≫ f ≫ eqToHom eB.symm) (r • x) =
      ρ r • (eqToHom eA ≫ f ≫ eqToHom eB.symm) x := by
  subst A
  subst B
  simpa using hf r x

set_option backward.isDefEq.respectTransparency false in
/-- Restriction maps of the extended module presheaf are semilinear on opens contained in `U`. -/
private theorem presheafMap_smul_of_le
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) (hV : V.unop ≤ U)
    (hW : W.unop ≤ U) (r : 𝒪X.obj V)
    (m : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) :
    -- Local instance justification (defeq pin): semilinearity compares the two explicitly
    -- transported module actions selected by `moduleStructure`.
    letI := PresheafOfModules.OpenSubset.ExtensionByZero.moduleStructure U α ℱ V
    -- Local instance justification (defeq pin): the target action must be the corresponding
    -- transported action on `W`.
    letI := PresheafOfModules.OpenSubset.ExtensionByZero.moduleStructure U α ℱ W
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).map i (r • m) =
      (𝒪X.map i) r • ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).map i m := by
  classical
  let αV : 𝒪X.obj V ⟶ 𝒪U.obj (op (preimageOpen U V.unop)) := by simpa using α.app V
  let αW : 𝒪X.obj W ⟶ 𝒪U.obj (op (preimageOpen U W.unop)) := by simpa using α.app W
  letI : Module (𝒪X.obj V) (ℱ.presheaf.obj (op (preimageOpen U V.unop))) :=
    Module.compHom _ αV.hom
  letI : Module (𝒪X.obj W) (ℱ.presheaf.obj (op (preimageOpen U W.unop))) :=
    Module.compHom _ αW.hom
  have hf : ∀ (s : 𝒪X.obj V) (x : ℱ.presheaf.obj (op (preimageOpen U V.unop))),
      ℱ.presheaf.map ((Opens.map (inclusion U)).map i.unop).op (s • x) =
        (𝒪X.map i) s • ℱ.presheaf.map ((Opens.map (inclusion U)).map i.unop).op x := by
    intro s x
    change ℱ.map ((Opens.map (inclusion U)).map i.unop).op ((αV s) • x) =
      (αW ((𝒪X.map i) s)) • ℱ.map ((Opens.map (inclusion U)).map i.unop).op x
    rw [ℱ.map_smul]
    have hα := CategoryTheory.congr_fun (α.naturality i) s
    exact congrArg (fun t ↦ t • ℱ.map ((Opens.map (inclusion U)).map i.unop).op x) hα.symm
  have h := eqToHom_conjugate_smul
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hV)
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hW)
    (𝒪X.map i).hom (ℱ.presheaf.map ((Opens.map (inclusion U)).map i.unop).op) hf r m
  simpa +instances only [moduleStructure, TopCat.Presheaf.ExtensionByInitial.functor,
    TopCat.Presheaf.ExtensionByInitial.presheaf, TopCat.Presheaf.ExtensionByInitial.map,
    dif_pos hV, dif_pos hW] using h

/-- The presheaf of ambient-ring modules obtained by extending a module presheaf by zero along
the open inclusion and restricting scalars through `α`. -/
noncomputable def obj
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) :
    PresheafOfModules.{u} 𝒪X :=
  -- Local instance justification (defeq pin): `ofPresheaf` must use the objectwise actions
  -- constructed by `moduleStructure` as its definitional module instances.
  letI : ∀ V : (Opens X)ᵒᵖ,
      Module (𝒪X.obj V) (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) :=
    fun V ↦ PresheafOfModules.OpenSubset.ExtensionByZero.moduleStructure U α ℱ V
  PresheafOfModules.ofPresheaf
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf)
    (by
      intro V W i r m
      classical
      by_cases hV : V.unop ≤ U
      · have hW : W.unop ≤ U := le_trans i.unop.le hV
        -- Inside `U`, semilinearity is the dedicated scalar-transport lemma above.
        exact presheafMap_smul_of_le U α ℱ i hV hW r m
      · -- Outside `U`, the restriction map is zero, so both sides reduce by `map_zero` and
        -- `smul_zero`.
        rw [presheafMap_eq_zero_of_not_le U ℱ.presheaf i hV]
        letI : Module (𝒪X.obj V)
            (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) :=
          moduleStructure U α ℱ V
        letI : Module (𝒪X.obj W)
            (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj W) :=
          moduleStructure U α ℱ W
        change (0 :
            (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) →+
              (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj W)) (r • m) =
          (𝒪X.map i) r • (0 :
            (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) →+
              (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj W)) m
        simp only [AddMonoidHom.zero_apply, smul_zero])

/-- The component over an ambient open of the module extension-by-zero map. -/
noncomputable def mapApp
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) (V : (Opens X)ᵒᵖ) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V ⟶
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).obj V :=
  TopCat.Presheaf.ExtensionByInitial.homApp U
    ((PresheafOfModules.toPresheaf _).map η) V

/-- Forgetting the module structure, `mapApp` is the canonical
extension-by-initial component. -/
@[simp]
theorem mapApp_eq
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) (V : (Opens X)ᵒᵖ) :
    mapApp U η V =
      TopCat.Presheaf.ExtensionByInitial.homApp U
        ((PresheafOfModules.toPresheaf _).map η) V := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each component of the module extension-by-zero map is linear for the transported action. -/
private theorem mapApp_smul
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) (V : (Opens X)ᵒᵖ) (r : 𝒪X.obj V)
    (m : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) :
    -- Local instance justification (defeq pin): linearity uses the source action selected by
    -- `moduleStructure` on the fixed open `V`.
    letI := PresheafOfModules.OpenSubset.ExtensionByZero.moduleStructure U α ℱ V
    -- Local instance justification (defeq pin): linearity uses the target action selected by
    -- `moduleStructure` on the same fixed open `V`.
    letI := PresheafOfModules.OpenSubset.ExtensionByZero.moduleStructure U α 𝒢 V
    mapApp U η V (r • m) =
      r • mapApp U η V m := by
  classical
  by_cases hV : V.unop ≤ U
  · let αV : 𝒪X.obj V ⟶ 𝒪U.obj (op (preimageOpen U V.unop)) := by simpa using α.app V
    letI : Module (𝒪X.obj V) (ℱ.presheaf.obj (op (preimageOpen U V.unop))) :=
      Module.compHom _ αV.hom
    letI : Module (𝒪X.obj V) (𝒢.presheaf.obj (op (preimageOpen U V.unop))) :=
      Module.compHom _ αV.hom
    have h := eqToHom_conjugate_smul
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hV)
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U 𝒢.presheaf hV)
      (RingHom.id (𝒪X.obj V)) (((PresheafOfModules.toPresheaf _).map η).app
        (op (preimageOpen U V.unop)))
      (fun s x ↦ (η.app (op (preimageOpen U V.unop))).hom.map_smul (αV s) x) r m
    simpa +instances only [mapApp, moduleStructure, TopCat.Presheaf.ExtensionByInitial.homApp,
      TopCat.Presheaf.ExtensionByInitial.functor, TopCat.Presheaf.ExtensionByInitial.presheaf,
      dif_pos hV, RingHom.id_apply] using h
  · have hObj : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).obj V =
        ⊥_ AddCommGrpCat.{u} :=
      TopCat.Presheaf.ExtensionByInitial.value_eq_of_not_le U 𝒢.presheaf hV
    haveI : Subsingleton
        (((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).obj V) := by
      rw [hObj]
      exact AddCommGrpCat.subsingleton_of_isZero initialIsInitial.isZero
    exact Subsingleton.elim _ _

/-- Components of a module extension-by-zero map commute with ambient restrictions. -/
theorem mapApp_naturality
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).map i ≫
        mapApp U η W =
      mapApp U η V ≫
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).map i := by
  exact (TopCat.Presheaf.ExtensionByInitial.hom U
    ((PresheafOfModules.toPresheaf _).map η)).naturality i

/-- The morphism of ambient module presheaves obtained by extending a source morphism by zero. -/
noncomputable def map
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) :
    obj U α ℱ ⟶
      obj U α 𝒢 :=
  set_option backward.isDefEq.respectTransparency false in
    PresheafOfModules.homMk
      { app := mapApp U η
        naturality := fun {_ _} i ↦ mapApp_naturality U η i }
      (fun V r m ↦ by
        exact mapApp_smul U α η V r m)

/-- After forgetting the module structure, an extension-by-zero morphism is the
presheaf-level extension-by-initial-object morphism on the underlying additive presheaves. -/
@[simp]
theorem map_toPresheaf_eq
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) :
    (PresheafOfModules.toPresheaf 𝒪X).map (map U α η) =
    TopCat.Presheaf.ExtensionByInitial.hom U ((PresheafOfModules.toPresheaf _).map η) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extending the identity morphism by zero gives the identity on the extended module
presheaf. -/
theorem map_id
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) :
    map U α (𝟙 ℱ) =
      𝟙 (obj U α ℱ) := by
  apply (PresheafOfModules.toPresheaf 𝒪X).map_injective
  rw [map_toPresheaf_eq, CategoryTheory.Functor.map_id,
    TopCat.Presheaf.ExtensionByInitial.functor_map_id, CategoryTheory.Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero respects composition of module-presheaf morphisms. -/
theorem map_comp
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    {ℱ 𝒢 ℋ : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) (θ : 𝒢 ⟶ ℋ) :
    map U α (η ≫ θ) =
      map U α η ≫
        map U α θ := by
  apply (PresheafOfModules.toPresheaf 𝒪X).map_injective
  rw [Functor.map_comp, map_toPresheaf_eq, map_toPresheaf_eq, map_toPresheaf_eq,
    Functor.map_comp, TopCat.Presheaf.ExtensionByInitial.functor_map_comp]

end PresheafOfModules.OpenSubset.ExtensionByZero

namespace PresheafOfModules.OpenSubset.ExtensionByZero

/-- Forgetting `obj U α ℱ` recovers the canonical additive extension-by-initial presheaf. -/
@[simp]
theorem obj_presheaf
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) :
    (obj U α ℱ).presheaf =
      (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf := by
  rfl

/-- Extension by zero for module presheaves relative to a ring-presheaf map into the
open-subset pushforward. -/
noncomputable def functor
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U) :
    PresheafOfModules.{u} 𝒪U ⥤ PresheafOfModules.{u} 𝒪X where
  obj := obj U α
  map := fun η ↦ map U α η
  map_id := map_id U α
  map_comp := map_comp U α

/-- The object of the extension-by-zero functor is `obj`. -/
@[simp]
theorem functor_obj
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules.{u} 𝒪U) :
    (functor U α).obj ℱ = obj U α ℱ := by
  rfl

/-- The map of the extension-by-zero functor is `map`. -/
@[simp]
theorem functor_map
    (U : Opens X) {𝒪U : (TopCat.Opens.Subspace.space U).Presheaf RingCat.{u}}
    {𝒪X : X.Presheaf RingCat.{u}}
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪U)
    {ℱ 𝒢 : PresheafOfModules.{u} 𝒪U} (η : ℱ ⟶ 𝒢) :
    (functor U α).map η = map U α η := by
  rfl

/-- Extension by zero along the canonical pullback-pushforward unit for a ring presheaf. -/
noncomputable abbrev functorOfPullback
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{u}) :
    PresheafOfModules ((TopCat.Presheaf.pullback RingCat (TopCat.Opens.Subspace.inclusion U)).obj 𝒪) ⥤
      PresheafOfModules 𝒪 :=
  functor U
    ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat
      (TopCat.Opens.Subspace.inclusion U)).unit.app 𝒪)

end PresheafOfModules.OpenSubset.ExtensionByZero

end Modules

section ModuleAdjunction

variable {X : TopCat.{w}}

namespace PresheafOfModules.OpenSubset.ExtensionByZero

/-- A pair of coefficient-ring maps for an open subspace inclusion that are mates for the
open-image/open-preimage adjunction.  This is the coefficient data needed to identify
extension by zero with the left adjoint of restriction on module presheaves. -/
@[ext]
structure RingMapMate
    (U : Opens X) (𝒪X : X.Presheaf RingCat.{w})
    (𝒪U : (space U).Presheaf RingCat.{w}) where
  /-- The ambient coefficient map into the open-subset pushforward. -/
  toPushforward :
    𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (inclusion U)).obj 𝒪U
  /-- The subspace coefficient map into the pullback of the ambient coefficients. -/
  toPullback : 𝒪U ⟶ U.isOpenEmbedding.functor.op ⋙ 𝒪X
  /-- The counit-side mate identity. -/
  counit_eq :
    Functor.whiskerRight
        (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) 𝒪X =
      toPushforward ≫ (Opens.map (inclusion U)).op.whiskerLeft toPullback
  /-- The unit-side mate identity. -/
  unit_eq :
    toPullback ≫ U.isOpenEmbedding.functor.op.whiskerLeft toPushforward ≫
        Functor.whiskerRight
          (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit) 𝒪U =
      𝟙 𝒪U

namespace RingMapMate

variable {U : Opens X} {𝒪U : (space U).Presheaf RingCat.{w}}
  {𝒪X : X.Presheaf RingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- On an open contained in the subspace, the action is restriction of scalars followed by
transport along the equality of section objects. -/
private theorem moduleStructure_eq_of_le
    (α : 𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (inclusion U)).obj 𝒪U)
    (ℱ : PresheafOfModules 𝒪U) (V : (Opens X)ᵒᵖ) (hV : V.unop ≤ U) :
    moduleStructure U α ℱ V =
      let αV : 𝒪X.obj V ⟶ 𝒪U.obj (op (preimageOpen U V.unop)) := by
        simpa using α.app V
      (congrArg (fun C : AddCommGrpCat.{w} ↦ Module (𝒪X.obj V) C)
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hV)).mpr
        (Module.compHom (ℱ.presheaf.obj (op (preimageOpen U V.unop))) αV.hom) := by
  classical
  unfold moduleStructure
  rw [dif_pos hV]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A scalar-linear map remains linear after undoing a scalar restriction with a right inverse,
including the equality transports used by extension by zero. -/
private theorem conjugate_restriction_smul
    (ℱ : PresheafOfModules 𝒪U) {V W : (Opens (space U))ᵒᵖ} (e : W = V)
    {S : RingCat.{w}} {A B : AddCommGrpCat.{w}} (eA : A = ℱ.presheaf.obj W)
    [Module S B] (α : S →+* 𝒪U.obj W) (β : 𝒪U.obj V →+* S)
    (h : ∀ s, 𝒪U.map (eqToHom e) (α (β s)) = s) (f : A ⟶ B)
    (hf :
      letI : Module S A :=
        (congrArg (fun C : AddCommGrpCat.{w} ↦ Module S C) eA).mpr
          (Module.compHom (ℱ.presheaf.obj W) α)
      ∀ (r : S) (x : A), f (r • x) = r • f x)
    (s : 𝒪U.obj V) (x : ℱ.presheaf.obj V) :
    (eqToHom (eA.trans (congrArg ℱ.presheaf.obj e)).symm ≫ f) (s • x) =
      β s • (eqToHom (eA.trans (congrArg ℱ.presheaf.obj e)).symm ≫ f) x := by
  subst W
  subst A
  simp only [eqToHom_refl, 𝒪U.map_id] at h
  change ∀ s, α (β s) = s at h
  change f (s • x) = β s • f x
  have hh := hf (β s) x
  change f (α (β s) • x) = β s • f x at hh
  rw [h s] at hh
  exact hh

/-- The objectwise additive map of the transpose associated to a coefficient-ring mate. -/
noncomputable def toRestrictionApp
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : (functor U m.toPushforward).obj ℱ ⟶ 𝒢) (V : (Opens (space U))ᵒᵖ) :
    ℱ.presheaf.obj V ⟶
      ((PresheafOfModules.pushforward m.toPullback).obj 𝒢).presheaf.obj V :=
  TopCat.Presheaf.ExtensionByInitial.Properties.unitApp U ℱ.presheaf V ≫
    ((TopCat.Presheaf.pullback AddCommGrpCat (inclusion U)).map
        ((PresheafOfModules.toPresheaf 𝒪X).map η)).app V ≫
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom.app V

set_option backward.isDefEq.respectTransparency false in
/-- The unit mate identity makes the transpose linear over the subspace rings. -/
theorem toRestrictionApp_smul
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : (functor U m.toPushforward).obj ℱ ⟶ 𝒢)
    (V : (Opens (space U))ᵒᵖ) (s : 𝒪U.obj V) (x : ℱ.obj V) :
    toRestrictionApp m η V (s • x) =
      s • toRestrictionApp m η V x := by
  classical
  let T := U.isOpenEmbedding.functor.op.obj V
  let W := op (preimageOpen U T.unop)
  have hT : T.unop ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let e : W = V := congrArg op (Opens.map_functor_eq V.unop)
  let αT : 𝒪X.obj T →+* 𝒪U.obj W := (m.toPushforward.app T).hom
  let βV : 𝒪U.obj V →+* 𝒪X.obj T := (m.toPullback.app V).hom
  have hs : ∀ s, 𝒪U.map (eqToHom e) (αT (βV s)) = s := by
    intro s
    have h := CategoryTheory.congr_fun (NatTrans.congr_app m.unit_eq V) s
    change 𝒪U.map (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op
      (αT (βV s)) = s at h
    exact h
  letI : Module (𝒪X.obj T) (𝒢.presheaf.obj T) :=
    inferInstanceAs (Module (𝒪X.obj T) (𝒢.obj T))
  let f : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj T ⟶
      𝒢.presheaf.obj T := ((PresheafOfModules.toPresheaf _).map η).app T
  have hf :
      letI : Module (𝒪X.obj T) (((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj T) :=
        moduleStructure U m.toPushforward ℱ T
      ∀ (r : 𝒪X.obj T)
        (y : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj T),
        f (r • y) = r • f y := by
    intro r y
    exact (η.app T).hom.map_smul r y
  simp +instances only [moduleStructure_eq_of_le _ _ _ hT] at hf
  have h := conjugate_restriction_smul ℱ e
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hT)
    αT βV hs f hf s x
  have hn := NatTrans.congr_app
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso_hom_naturality
      ((PresheafOfModules.toPresheaf _).map η)) V
  change ((TopCat.Presheaf.pullback AddCommGrpCat (inclusion U)).map
      ((PresheafOfModules.toPresheaf _).map η)).app V ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom.app V =
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf)).hom.app V ≫
      ((PresheafOfModules.toPresheaf _).map η).app T at hn
  have he : toRestrictionApp m η V =
      eqToHom ((TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hT).trans
        (congrArg ℱ.presheaf.obj e)).symm ≫
      ((PresheafOfModules.toPresheaf _).map η).app T := by
    unfold toRestrictionApp TopCat.Presheaf.ExtensionByInitial.Properties.unitApp
    rw [Category.assoc, hn]
    simp only [Iso.inv_hom_id_app_assoc]
  rw [he]
  exact h

/-- Transpose a morphism out of extension by zero using a coefficient-ring mate. -/
noncomputable def toRestriction
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : (functor U m.toPushforward).obj ℱ ⟶ 𝒢) :
    ℱ ⟶ (PresheafOfModules.pushforward m.toPullback).obj 𝒢 :=
  PresheafOfModules.homMk
    { app := toRestrictionApp m η
      naturality := by
        intro V W i
        exact (TopCat.Presheaf.ExtensionByInitial.Properties.unit U ℱ.presheaf ≫
          (TopCat.Presheaf.pullback AddCommGrpCat (inclusion U)).map
            ((PresheafOfModules.toPresheaf 𝒪X).map η) ≫
          (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom).naturality i }
    (toRestrictionApp_smul m η)

/-- The objectwise additive map of the inverse transpose associated to a coefficient-ring
mate. -/
noncomputable def liftApp
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : ℱ ⟶ (PresheafOfModules.pushforward m.toPullback).obj 𝒢) (V : (Opens X)ᵒᵖ) :
    ((functor U m.toPushforward).obj ℱ).presheaf.obj V ⟶ 𝒢.presheaf.obj V :=
  TopCat.Presheaf.ExtensionByInitial.Properties.liftApp U
    ((PresheafOfModules.toPresheaf _).map η ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv) V

set_option backward.isDefEq.respectTransparency false in
/-- The counit mate identity makes the inverse transpose linear over the ambient rings. -/
theorem liftApp_smul
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : ℱ ⟶ (PresheafOfModules.pushforward m.toPullback).obj 𝒢)
    (V : (Opens X)ᵒᵖ) (r : 𝒪X.obj V)
    (x : ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf).obj V) :
    letI := moduleStructure U m.toPushforward ℱ V
    liftApp m η V (r • x) = r • liftApp m η V x := by
  classical
  by_cases hV : V.unop ≤ U
  · let W := op (preimageOpen U V.unop)
    let e : U.isOpenEmbedding.functor.op.obj W = V :=
      congrArg op ((Opens.functor_map_eq_inf U V.unop).trans (inf_eq_left.mpr hV))
    let αV : 𝒪X.obj V ⟶ 𝒪U.obj W := m.toPushforward.app V
    letI : Module (𝒪X.obj V) (ℱ.presheaf.obj W) := Module.compHom _ αV.hom
    have hs (s : 𝒪X.obj V) :
        𝒪X.map (eqToHom e) ((m.toPullback.app W) (αV s)) = s := by
      have hc := CategoryTheory.congr_fun (NatTrans.congr_app m.counit_eq V) s
      change 𝒪X.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op s =
        (m.toPullback.app W) (αV s) at hc
      rw [← hc]
      have he : (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op ≫
          eqToHom e = 𝟙 V := Subsingleton.elim _ _
      have hi : 𝒪X.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op ≫
          𝒪X.map (eqToHom e) = 𝟙 (𝒪X.obj V) := by
        rw [← CategoryTheory.Functor.map_comp, he]
        exact 𝒪X.map_id V
      exact CategoryTheory.congr_fun hi s
    have hf : ∀ (s : 𝒪X.obj V) (y : ℱ.presheaf.obj W),
        (((PresheafOfModules.toPresheaf _).map η).app W ≫ 𝒢.presheaf.map (eqToHom e)) (s • y) =
          s • (((PresheafOfModules.toPresheaf _).map η).app W ≫ 𝒢.presheaf.map (eqToHom e)) y := by
      intro s y
      change 𝒢.map (eqToHom e) ((η.app W).hom ((αV s) • y)) = _
      rw [(η.app W).hom.map_smul]
      change 𝒢.map (eqToHom e)
        ((m.toPullback.app W (αV s)) •
          (show 𝒢.obj (U.isOpenEmbedding.functor.op.obj W) from (η.app W).hom y)) = _
      rw [𝒢.map_smul, hs]
      rfl
    have h := eqToHom_conjugate_smul
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hV)
      (rfl : 𝒢.presheaf.obj V = 𝒢.presheaf.obj V)
      (RingHom.id (𝒪X.obj V))
      (((PresheafOfModules.toPresheaf _).map η).app W ≫ 𝒢.presheaf.map (eqToHom e))
      hf r x
    have he : liftApp m η V =
        eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ.presheaf hV) ≫
          ((PresheafOfModules.toPresheaf _).map η).app W ≫
          𝒢.presheaf.map (eqToHom e) := by
      unfold liftApp TopCat.Presheaf.ExtensionByInitial.Properties.liftApp
      rw [dif_pos hV]
      change _ ≫ (((PresheafOfModules.toPresheaf _).map η).app W ≫
        (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv.app W) ≫
        (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom.app W ≫ _ = _
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [he]
    simp +instances only [Category.comp_id, eqToHom_refl, RingHom.id_apply] at h
    convert h using 1 <;>
      simp +instances only [moduleStructure_eq_of_le _ _ _ hV] <;> rfl
  · have hz : liftApp m η V = 0 := by
      unfold liftApp TopCat.Presheaf.ExtensionByInitial.Properties.liftApp
      rw [dif_neg hV, initialIsInitial.isZero.eq_of_src (initial.to _) 0, comp_zero]
    rw [hz]
    change (0 : 𝒢.obj V) = r • (0 : 𝒢.obj V)
    exact (smul_zero r).symm

/-- Invert the transpose associated to a coefficient-ring mate. -/
noncomputable def lift
    (m : RingMapMate U 𝒪X 𝒪U)
    {ℱ : PresheafOfModules 𝒪U} {𝒢 : PresheafOfModules 𝒪X}
    (η : ℱ ⟶ (PresheafOfModules.pushforward m.toPullback).obj 𝒢) :
    (functor U m.toPushforward).obj ℱ ⟶ 𝒢 :=
  PresheafOfModules.homMk
    { app := liftApp m η
      naturality := by
        intro V W i
        exact TopCat.Presheaf.ExtensionByInitial.Properties.liftApp_naturality U
          ((PresheafOfModules.toPresheaf _).map η ≫
            (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv) i }
    (liftApp_smul m η)

set_option backward.isDefEq.respectTransparency false in
/-- The bifunctorial Hom equivalence induced by a coefficient-ring mate. -/
noncomputable def homEquiv
    (m : RingMapMate U 𝒪X 𝒪U) (ℱ : PresheafOfModules 𝒪U)
    (𝒢 : PresheafOfModules 𝒪X) :
    ((functor U m.toPushforward).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (PresheafOfModules.pushforward m.toPullback).obj 𝒢) :=
  { toFun := toRestriction m
    invFun := lift m
    left_inv := by
      intro η
      apply (PresheafOfModules.toPresheaf 𝒪X).map_injective
      change TopCat.Presheaf.ExtensionByInitial.Properties.lift U
        ((TopCat.Presheaf.ExtensionByInitial.Properties.toPullback U
          ((PresheafOfModules.toPresheaf 𝒪X).map η) ≫
          (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom) ≫
          (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv) = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
        TopCat.Presheaf.ExtensionByInitial.Properties.lift_toPullback]
    right_inv := by
      intro η
      apply (PresheafOfModules.toPresheaf 𝒪U).map_injective
      change (TopCat.Presheaf.ExtensionByInitial.Properties.unit U ℱ.presheaf ≫
        (TopCat.Presheaf.pullback AddCommGrpCat (inclusion U)).map
          (TopCat.Presheaf.ExtensionByInitial.Properties.lift U
            ((PresheafOfModules.toPresheaf 𝒪U).map η ≫
              (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv))) ≫
        (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom = _
      rw [TopCat.Presheaf.ExtensionByInitial.Properties.unit_comp_lift,
        Category.assoc, Iso.inv_hom_id, Category.comp_id] }

set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero is left adjoint to restriction for a coefficient-ring mate. -/
noncomputable def adjunction (m : RingMapMate U 𝒪X 𝒪U) :
    functor U m.toPushforward ⊣ PresheafOfModules.pushforward m.toPullback :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv m
      homEquiv_naturality_left_symm := by
        intro ℱ' ℱ 𝒢 f g
        apply (PresheafOfModules.toPresheaf 𝒪X).map_injective
        change TopCat.Presheaf.ExtensionByInitial.Properties.lift U
          ((PresheafOfModules.toPresheaf 𝒪U).map (f ≫ g) ≫
            (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv) =
          TopCat.Presheaf.ExtensionByInitial.hom U
            ((PresheafOfModules.toPresheaf 𝒪U).map f) ≫
          TopCat.Presheaf.ExtensionByInitial.Properties.lift U
            ((PresheafOfModules.toPresheaf 𝒪U).map g ≫
              (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).inv)
        rw [Functor.map_comp, Category.assoc,
          TopCat.Presheaf.ExtensionByInitial.Properties.lift_naturality_left]
        rfl
      homEquiv_naturality_right := by
        intro ℱ 𝒢 𝒢' f g
        apply (PresheafOfModules.toPresheaf 𝒪U).map_injective
        change TopCat.Presheaf.ExtensionByInitial.Properties.toPullback U
          ((PresheafOfModules.toPresheaf 𝒪X).map (f ≫ g)) ≫
            (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢'.presheaf).hom =
          (TopCat.Presheaf.ExtensionByInitial.Properties.toPullback U
            ((PresheafOfModules.toPresheaf 𝒪X).map f) ≫
            (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢.presheaf).hom) ≫
          Functor.whiskerLeft U.isOpenEmbedding.functor.op
            ((PresheafOfModules.toPresheaf 𝒪X).map g)
        rw [Functor.map_comp,
          TopCat.Presheaf.ExtensionByInitial.Properties.toPullback_naturality_right,
          Category.assoc, Category.assoc]
        exact congrArg
          (fun t ↦ TopCat.Presheaf.ExtensionByInitial.Properties.toPullback U
            ((PresheafOfModules.toPresheaf 𝒪X).map f) ≫ t)
          (U.isOpenEmbedding.isOpenMap.pullbackObjIso_hom_naturality
            ((PresheafOfModules.toPresheaf 𝒪X).map g)) }

/-- Restriction of scalars along a coefficient-ring mate is left adjoint to direct image along
its ambient coefficient map. -/
noncomputable def restrictionPushforwardAdjunction (m : RingMapMate U 𝒪X 𝒪U) :
    PresheafOfModules.pushforward m.toPullback ⊣
      PresheafOfModules.pushforward m.toPushforward :=
  PresheafOfModules.pushforwardPushforwardAdj
    U.isOpenEmbedding.isOpenMap.adjunction
    m.toPullback m.toPushforward m.counit_eq m.unit_eq

end RingMapMate

/-- The explicit restriction of presheaves of modules to an open subspace, obtained by
precomposition with the ambient-image functor and restriction of scalars along the open-map
pullback comparison. -/
noncomputable def restriction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    PresheafOfModules 𝒪 ⥤
      PresheafOfModules ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪) :=
  PresheafOfModules.pushforward
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom

set_option backward.isDefEq.respectTransparency false in
/-- The canonical presheaf pullback unit and the open-map pullback comparison satisfy the
counit-side mate identity for the adjunction on opens. -/
theorem pullbackRingMap_counit
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    Functor.whiskerRight
        (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) 𝒪 =
      (TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
          (inclusion U)).unit.app 𝒪 ≫
        (Opens.map (inclusion U)).op.whiskerLeft
          (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom := by
  apply NatTrans.ext
  funext V
  change 𝒪.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op =
    ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪).app V ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
        ((Opens.map (inclusion U)).op.obj V)
  rw [TopCat.Presheaf.pullbackPushforwardAdjunction, Functor.lanAdjunction_unit]
  change _ = ((Opens.map (inclusion U)).op.leftKanExtensionUnit 𝒪).app V ≫ _
  symm
  trans ((Functor.LeftExtension.mk
      ((Opens.map (inclusion U)).op.leftKanExtension 𝒪)
      ((Opens.map (inclusion U)).op.leftKanExtensionUnit 𝒪)).coconeAt
      ((Opens.map (inclusion U)).op.obj V)).ι.app (CostructuredArrow.mk (𝟙 _)) ≫
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
      ((Opens.map (inclusion U)).op.obj V)
  · change _ = (((Opens.map (inclusion U)).op.leftKanExtensionUnit 𝒪).app V ≫
      ((Opens.map (inclusion U)).op.leftKanExtension 𝒪).map
        (𝟙 ((Opens.map (inclusion U)).op.obj V))) ≫ _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg
      (fun k ↦ k ≫ (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
        ((Opens.map (inclusion U)).op.obj V))
      (Category.comp_id (((Opens.map (inclusion U)).op.leftKanExtensionUnit 𝒪).app V)).symm
  · dsimp only [IsOpenMap.pullbackObjIso]
    simp only [NatIso.ofComponents_hom_app]
    dsimp only [TopCat.Presheaf.pullbackObjObjOfImageOpen]
    rw [Limits.IsColimit.comp_coconePointUniqueUpToIso_hom]
    dsimp [Limits.coconeOfDiagramTerminal]
    congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The canonical presheaf pullback unit and the open-map pullback comparison satisfy the
unit-side mate identity for the adjunction on opens. -/
theorem pullbackRingMap_unit
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom ≫
        U.isOpenEmbedding.functor.op.whiskerLeft
          ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
            (inclusion U)).unit.app 𝒪) ≫
        Functor.whiskerRight
          (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit)
          ((TopCat.Presheaf.pullback RingCat.{w} (inclusion U)).obj 𝒪) =
      𝟙 ((TopCat.Presheaf.pullback RingCat.{w} (inclusion U)).obj 𝒪) := by
  apply NatTrans.ext
  funext V
  apply (cancel_mono ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V)).1
  change ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V ≫
    ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪).app
      (U.isOpenEmbedding.functor.op.obj V) ≫
    ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪).map
      (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op) ≫
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V =
      𝟙 _ ≫ (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V
  have hn := (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.naturality
    (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op
  change ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪).map
      (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V =
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
      ((Opens.map (inclusion U)).op.obj (U.isOpenEmbedding.functor.op.obj V)) ≫
      𝒪.map (U.isOpenEmbedding.functor.map
        (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop)).op at hn
  rw [Category.assoc, Category.assoc, hn]
  have hc := NatTrans.congr_app (pullbackRingMap_counit U 𝒪)
    (U.isOpenEmbedding.functor.op.obj V)
  change 𝒪.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
    (U.isOpenEmbedding.functor.obj V.unop)).op =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪).app
        (U.isOpenEmbedding.functor.op.obj V) ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
        ((Opens.map (inclusion U)).op.obj (U.isOpenEmbedding.functor.op.obj V)) at hc
  have ht :
      ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪).app
          (U.isOpenEmbedding.functor.op.obj V) ≫
        (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app
          ((Opens.map (inclusion U)).op.obj (U.isOpenEmbedding.functor.op.obj V)) ≫
        𝒪.map (U.isOpenEmbedding.functor.map
          (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop)).op = 𝟙 _ := by
    rw [← Category.assoc, ← hc, ← Functor.map_comp, ← op_comp]
    rw [U.isOpenEmbedding.isOpenMap.adjunction.left_triangle_components V.unop]
    exact 𝒪.map_id _
  rw [ht]
  exact (Category.comp_id ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V)).trans
    (Category.id_comp ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom.app V)).symm

/-- The canonical coefficient-ring mate for the pullback and pushforward along an open-subspace
inclusion. -/
noncomputable def pullbackRingMapMate
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    RingMapMate U 𝒪
      ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪) where
  toPushforward :=
    (TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪
  toPullback := (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom
  counit_eq := pullbackRingMap_counit U 𝒪
  unit_eq := pullbackRingMap_unit U 𝒪

/-- The pushforward map of `pullbackRingMapMate U 𝒪` is the canonical presheaf pullback unit. -/
@[simp]
theorem pullbackRingMapMate_toPushforward
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    (pullbackRingMapMate U 𝒪).toPushforward =
      (TopCat.Presheaf.pullbackPushforwardAdjunction RingCat (inclusion U)).unit.app 𝒪 := by
  rfl

/-- The pullback map of `pullbackRingMapMate U 𝒪` is the open-map pullback comparison. -/
@[simp]
theorem pullbackRingMapMate_toPullback
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    (pullbackRingMapMate U 𝒪).toPullback =
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom := by
  rfl

/-- Transpose a morphism out of module-presheaf extension by zero to a morphism into the
explicit open-subspace restriction. -/
noncomputable def toRestriction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w})
    {ℱ : PresheafOfModules
      ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪)}
    {𝒢 : PresheafOfModules 𝒪}
    (η : (functorOfPullback U 𝒪).obj ℱ ⟶ 𝒢) :
    ℱ ⟶ (restriction U 𝒪).obj 𝒢 :=
  RingMapMate.toRestriction (pullbackRingMapMate U 𝒪) η

/-- Transpose a morphism into the explicit open-subspace restriction to a morphism out of
module-presheaf extension by zero. -/
noncomputable def lift
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w})
    {ℱ : PresheafOfModules
      ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪)}
    {𝒢 : PresheafOfModules 𝒪}
    (η : ℱ ⟶ (restriction U 𝒪).obj 𝒢) :
    (functorOfPullback U 𝒪).obj ℱ ⟶ 𝒢 :=
  RingMapMate.lift (pullbackRingMapMate U 𝒪) η

/-- The bifunctorial Hom equivalence between module-presheaf extension by zero and the explicit
open-subspace restriction. -/
noncomputable def homEquiv
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w})
    (ℱ : PresheafOfModules
      ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪))
    (𝒢 : PresheafOfModules 𝒪) :
    ((functorOfPullback U 𝒪).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (restriction U 𝒪).obj 𝒢) :=
  RingMapMate.homEquiv (pullbackRingMapMate U 𝒪) ℱ 𝒢

/-- Module-presheaf extension by zero is left adjoint to the explicit restriction model for an
open-subspace inclusion. -/
noncomputable def restrictionAdjunction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    functorOfPullback U 𝒪 ⊣ restriction U 𝒪 :=
  RingMapMate.adjunction (pullbackRingMapMate U 𝒪)

/-- The explicit open-subspace restriction of module presheaves is left adjoint to the canonical
module direct-image functor. -/
noncomputable def restrictionPushforwardAdjunction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    restriction U 𝒪 ⊣
      PresheafOfModules.pushforward
        ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
          (inclusion U)).unit.app 𝒪) :=
  RingMapMate.restrictionPushforwardAdjunction (pullbackRingMapMate U 𝒪)

/-- The explicit open-subspace restriction model for module presheaves is canonically isomorphic
to mathlib's pullback owner. -/
noncomputable def restrictionIsoPullback
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    restriction U 𝒪 ≅
      PresheafOfModules.pullback
        ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
          (inclusion U)).unit.app 𝒪) :=
  Adjunction.leftAdjointUniq
    (restrictionPushforwardAdjunction U 𝒪)
    (PresheafOfModules.pullbackPushforwardAdjunction
      ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
        (inclusion U)).unit.app 𝒪))

/-! ### Commutative-ring coefficients -/

namespace CommRing

/-- Restriction of modules over a commutative-ring presheaf to an open subspace.

The scalar presheaf on the subspace is the underlying ring presheaf of the commutative-ring
pullback.  The coefficient comparison
`TopCat.Presheaf.ringPresheafOfCommPullbackIso` relates this scalar presheaf to the
`RingCat` pullback used by the generic explicit restriction model. -/
noncomputable abbrev restriction
    (U : Opens X) (𝒪 : X.Presheaf CommRingCat.{w}) :
    PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm 𝒪) ⥤
      PresheafOfModules
        (CategoryTheory.Presheaf.ringPresheafOfComm
          ((TopCat.Presheaf.pullback CommRingCat (inclusion U)).obj 𝒪)) :=
  PresheafOfModules.pullback
    (TopCat.Presheaf.commRingPresheafPullbackUnit (inclusion U) 𝒪)

end CommRing

/-- Module-presheaf extension by zero is canonically left adjoint to mathlib's module restriction
functor along an open-subspace inclusion. -/
noncomputable def adjunction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    functorOfPullback U 𝒪 ⊣
      PresheafOfModules.pullback
        ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{w}
          (inclusion U)).unit.app 𝒪) :=
  (restrictionAdjunction U 𝒪).ofNatIsoRight
    (restrictionIsoPullback U 𝒪)

end PresheafOfModules.OpenSubset.ExtensionByZero

end ModuleAdjunction
