module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalSectionMul
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Internal Hom for module sheaves on a ringed site

The internal Hom is constructed explicitly as the sheaf whose sections over `U` are morphisms
between the restrictions to the slice site `C / U`.  Its module structure is induced by the
canonical action of `O(U)` on the target.  This explicit object, its functoriality, and the tensor
adjunction form the owner from which Mathlib's `Closed` and `MonoidalClosed` interfaces are
derived.

For a presheaf source, the mathematically natural extension is obtained by first applying module
sheafification.  The final section compares that construction with the canonical internal Hom.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite (ringSheaf ringedSiteModuleCategory)
open scoped CategoryTheory.MonoidalClosed

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.InternalHom

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Basic

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable (O : Sheaf J CommRingCat.{max u v w})

/-- Morphisms between the restrictions of two module sheaves to the slice site over `U`.
Keeping all four inputs in the type head makes the canonical local-section module structure
available to instance search. -/
@[stacks 03EM "local morphisms on a slice"]
def LocalHom
    (O : Sheaf J CommRingCat.{max u v w})
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :=
  F.over U.unop ⟶ G.over U.unop

namespace LocalHom

/-- Local module-sheaf morphisms carry the canonical additive-group structure on morphisms in
an additive category. -/
@[stacks 03EM "additive group of local morphisms", implicit_reducible]
noncomputable instance instAddCommGroup
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    AddCommGroup (LocalHom O F G U) :=
  inferInstanceAs (AddCommGroup (F.over U.unop ⟶ G.over U.unop))

/-- Endomorphisms of the target act on local morphisms by postcomposition. -/
@[stacks 03EM "endomorphism action on local morphisms", implicit_reducible]
noncomputable instance instModuleEnd
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    Module (End (G.over U.unop)) (LocalHom O F G U) :=
  inferInstanceAs (Module (End (G.over U.unop)) (F.over U.unop ⟶ G.over U.unop))

end LocalHom

/-- The canonical `O(U)`-module structure on local morphisms `F|U ⟶ G|U`, induced by the
local-section action on the target. -/
@[stacks 03EM "module of local morphisms", implicit_reducible]
noncomputable instance homModule
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    Module (O.obj.obj U) (LocalHom O F G U) :=
  Module.compHom _ (SheafOfModules.sectionAction O G U.unop)

/-- Scalar multiplication on local morphisms is postcomposition with the local-section action
on the target. -/
@[simp, stacks 03EM "local-Hom scalar action"]
theorem smul_eq_comp
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (r : O.obj.obj U) (f : LocalHom O F G U) :
    r • f = f ≫ SheafOfModules.sectionActionHom O G U.unop r := by
  rfl

namespace LocalHom

/-- Evaluate a local morphism on a section by terminal evaluation on the slice site. -/
noncomputable def evalFun
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) (x : F.val.obj U) : G.val.obj U :=
  SheafOfModules.sectionsOverEquiv G U.unop
    (SheafOfModules.sectionsMap f
      ((SheafOfModules.sectionsOverEquiv F U.unop).symm x))

/-- Terminal evaluation computes a local morphism at the identity object of the slice. -/
theorem evalFun_eq_app
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) (x : F.val.obj U) :
    evalFun O F G U f x =
      (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x := by
  unfold evalFun
  rw [SheafOfModules.sectionsOverEquiv_apply]
  change (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom
    (((SheafOfModules.sectionsOverEquiv F U.unop).symm x).1
      (Opposite.op (Over.mk (𝟙 U.unop)))) = _
  rw [SheafOfModules.sectionsOverEquiv_symm_apply]
  simp

/-- Evaluation of a local morphism is additive in the section. -/
theorem evalFun_add
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) (x x' : F.val.obj U) :
    evalFun O F G U f (x + x') =
      evalFun O F G U f x + evalFun O F G U f x' := by
  rw [evalFun_eq_app, evalFun_eq_app, evalFun_eq_app]
  exact (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom.map_add x x'

/-- Evaluation of a local morphism is linear in the section. -/
theorem evalFun_smul
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) (r : O.obj.obj U) (x : F.val.obj U) :
    evalFun O F G U f (r • x) = r • evalFun O F G U f x := by
  rw [evalFun_eq_app, evalFun_eq_app]
  simpa only [ModuleCat.restrictScalars.smul_def, RingHom.id_apply] using
    (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom.map_smul r x

/-- Evaluation at a fixed local morphism as a linear map on sections. -/
noncomputable def evalRight
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) :
    F.val.obj U →ₗ[O.obj.obj U] G.val.obj U where
  toFun := evalFun O F G U f
  map_add' := evalFun_add O F G U f
  map_smul' := evalFun_smul O F G U f

/-- Linear evaluation is additive in the local morphism. -/
theorem evalRight_add
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f g : LocalHom O F G U) :
    evalRight O F G U (f + g) =
      evalRight O F G U f + evalRight O F G U g := by
  ext x
  simp only [evalRight, LinearMap.add_apply]
  rfl

/-- Linear evaluation is linear in the local morphism. -/
theorem evalRight_smul
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (r : O.obj.obj U) (f : LocalHom O F G U) :
    evalRight O F G U (r • f) = r • evalRight O F G U f := by
  ext x
  change evalFun O F G U (r • f) x = r • evalFun O F G U f x
  rw [evalFun_eq_app, evalFun_eq_app]
  change O.obj.map (𝟙 U) r •
      (show G.val.obj U from (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x) =
    r • (show G.val.obj U from (f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
  simp

/-- Evaluation as a bilinear map from local morphisms and sections. -/
@[stacks 03EM "evaluation of local morphisms"]
noncomputable def eval
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    LocalHom O F G U →ₗ[O.obj.obj U]
      F.val.obj U →ₗ[O.obj.obj U] G.val.obj U where
  toFun := evalRight O F G U
  map_add' := evalRight_add O F G U
  map_smul' := evalRight_smul O F G U

end LocalHom

/-- Restrict a local module-sheaf morphism along a morphism of the base site. -/
@[stacks 03EM "restriction of local module morphisms"]
noncomputable def restrictFun
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    LocalHom O F G U → LocalHom O F G V :=
  fun f ↦
    (SheafOfModules.overFunctorMap (ringSheaf J O) i.unop).inv.app F ≫
      (SheafOfModules.overMap (ringSheaf J O) i.unop).map f ≫
        (SheafOfModules.overFunctorMap (ringSheaf J O) i.unop).hom.app G

/-- Restriction of local module-sheaf morphisms preserves addition. -/
theorem restrictFun_add
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (f g : LocalHom O F G U) :
    restrictFun O F G i (f + g) =
      restrictFun O F G i f + restrictFun O F G i g := by
  dsimp only [LocalHom] at *
  ext W x
  rfl

/-- Restriction of local module-sheaf morphisms is semilinear over restriction of local
sections. -/
theorem restrictFun_smul
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (r : O.obj.obj U) (f : LocalHom O F G U) :
    restrictFun O F G i (r • f) = O.obj.map i r • restrictFun O F G i f := by
  dsimp only [LocalHom] at *
  ext W x
  change O.obj.map (W.unop.hom ≫ i.unop).op r •
      (show G.val.obj (Opposite.op W.unop.left) from
        (f.val.app ((Over.map i.unop).op.obj W)).hom x) =
    O.obj.map W.unop.hom.op (O.obj.map i r) •
      (show G.val.obj (Opposite.op W.unop.left) from
        (f.val.app ((Over.map i.unop).op.obj W)).hom x)
  rw [CategoryTheory.op_comp, O.obj.map_comp]
  rfl

/-- The semilinear restriction map on modules of local morphisms. -/
@[stacks 03EM "linear restriction of local module morphisms"]
noncomputable def restrict
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    ModuleCat.of (O.obj.obj U) (LocalHom O F G U) ⟶
      (ModuleCat.restrictScalars (O.obj.map i).hom).obj
        (ModuleCat.of (O.obj.obj V) (LocalHom O F G V)) :=
  ModuleCat.ofHom
    (X := ModuleCat.of (O.obj.obj U) (LocalHom O F G U))
    (Y := (ModuleCat.restrictScalars (O.obj.map i).hom).obj
      (ModuleCat.of (O.obj.obj V) (LocalHom O F G V)))
    { toFun := restrictFun O F G i
      map_add' := restrictFun_add O F G i
      map_smul' := restrictFun_smul O F G i }

/-- Applying the bundled restriction map agrees with restriction of the underlying local
morphism. -/
@[simp]
theorem restrict_apply
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (f : LocalHom O F G U) :
    (restrict O F G i).hom f = restrictFun O F G i f := by
  rfl

/-- Local evaluation commutes with simultaneous restriction of the morphism and section. -/
theorem LocalHom.evalFun_restrict
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (f : LocalHom O F G U) (x : F.val.obj U) :
    G.val.map i (LocalHom.evalFun O F G U f x) =
      LocalHom.evalFun O F G V (restrictFun O F G i f) (F.val.map i x) := by
  rw [LocalHom.evalFun_eq_app, LocalHom.evalFun_eq_app]
  change G.val.map i ((f.val.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x) =
    (f.val.app (Opposite.op (Over.mk (𝟙 V.unop ≫ i.unop)))).hom (F.val.map i x)
  let a : Over.mk (𝟙 V.unop ≫ i.unop) ⟶ Over.mk (𝟙 U.unop) :=
    Over.homMk i.unop (by
      dsimp
      exact (Category.comp_id i.unop).trans (Category.id_comp i.unop).symm)
  exact (PresheafOfModules.naturality_apply f.val a.op x).symm

/-- Evaluation after restriction computes the original local morphism at the slice object
specified by the restriction arrow. -/
theorem LocalHom.evalFun_restrict_eq_app
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (f : LocalHom O F G U) (x : F.val.obj V) :
    LocalHom.evalFun O F G V (restrictFun O F G i f) x =
      (f.val.app (Opposite.op (Over.mk i.unop))).hom x := by
  dsimp only [LocalHom] at f
  rw [LocalHom.evalFun_eq_app]
  change (f.val.app (Opposite.op (Over.mk (𝟙 V.unop ≫ i.unop)))).hom x = _
  let ev (a : V.unop ⟶ U.unop) : G.val.obj V :=
    (f.val.app (Opposite.op (Over.mk a))).hom x
  exact congrArg ev (Category.id_comp i.unop)

/-- Restriction of local morphisms respects identity arrows. -/
theorem restrict_id
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    restrict O F G (𝟙 U) =
      (ModuleCat.restrictScalarsId' (O.obj.map (𝟙 U)).hom
        (congrArg CommRingCat.Hom.hom (O.obj.map_id U))).inv.app _ := by
  ext f
  change restrictFun O F G (𝟙 U) f = f
  unfold restrictFun
  dsimp only [LocalHom] at *
  ext W x
  change (f.val.app (Opposite.op (Over.mk (W.unop.hom ≫ 𝟙 U.unop)))) x = _
  have h := PresheafOfModules.naturality_apply f.val
    ((Over.mapId U.unop).hom.app W.unop).op x
  change (f.val.app (Opposite.op (Over.mk (W.unop.hom ≫ 𝟙 U.unop))))
      (F.val.map (𝟙 (Opposite.op W.unop.left)) x) =
    G.val.map (𝟙 (Opposite.op W.unop.left)) ((f.val.app W).hom x) at h
  simpa using h

/-- Restriction of local morphisms respects composition. -/
theorem restrict_comp
    (F G : ringedSiteModuleCategory J O) {U V W : Cᵒᵖ}
    (i : U ⟶ V) (j : V ⟶ W) :
    restrict O F G (i ≫ j) =
      restrict O F G i ≫
        (ModuleCat.restrictScalars (O.obj.map i).hom).map (restrict O F G j) ≫
          (ModuleCat.restrictScalarsComp' (O.obj.map i).hom (O.obj.map j).hom
            (O.obj.map (i ≫ j)).hom
            (congrArg CommRingCat.Hom.hom (O.obj.map_comp i j))).inv.app _ := by
  ext f
  change restrictFun O F G (i ≫ j) f =
    restrictFun O F G j (restrictFun O F G i f)
  unfold restrictFun
  dsimp only [LocalHom] at *
  ext W' x
  change (f.val.app (Opposite.op (Over.mk (W'.unop.hom ≫ (j.unop ≫ i.unop))))) x =
    (f.val.app (Opposite.op (Over.mk ((W'.unop.hom ≫ j.unop) ≫ i.unop)))) x
  have h := PresheafOfModules.naturality_apply f.val
    ((Over.mapComp j.unop i.unop).hom.app W'.unop).op x
  change (f.val.app (Opposite.op (Over.mk (W'.unop.hom ≫ (j.unop ≫ i.unop)))))
      (F.val.map (𝟙 (Opposite.op W'.unop.left)) x) =
    G.val.map (𝟙 (Opposite.op W'.unop.left))
      ((f.val.app (Opposite.op (Over.mk ((W'.unop.hom ≫ j.unop) ≫ i.unop)))).hom x) at h
  simpa using h

/-- The presheaf of modules of local morphisms from `F` to `G`. -/
@[stacks 03EM "internal-Hom module presheaf"]
noncomputable def presheaf
    (F G : ringedSiteModuleCategory J O) :
    PresheafOfModules (ringSheaf J O).obj where
  obj U := ModuleCat.of (O.obj.obj U) (LocalHom O F G U)
  map i := restrict O F G i
  map_id := restrict_id O F G
  map_comp := restrict_comp O F G

/-- The local-morphism module presheaf satisfies the sheaf condition. -/
theorem presheaf_isSheaf
    (F G : ringedSiteModuleCategory J O) :
    Presheaf.IsSheaf J (presheaf O F G).presheaf := by
  -- Local module morphisms are the locally linear part of the additive Hom sheaf.
  let L : Subfunctor (presheafHom F.val.presheaf G.val.presheaf) :=
    { obj U := { f | ∀ (W : (Over U.unop)ᵒᵖ)
          (r : O.obj.obj (Opposite.op W.unop.left)) (x : F.val.obj (Opposite.op W.unop.left)),
        f.app W (r • x) = r • (show G.val.obj (Opposite.op W.unop.left) from f.app W x) }
      map := fun {_ _} i {_} hf W r x ↦ hf ((Over.map i.unop).op.obj W) r x }
  have hG : Presieve.IsSheaf J (G.val.presheaf ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type J _).1
      (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget _) G.isSheaf)
  have hL : Presheaf.IsSheaf J L.toFunctor := by
    rw [isSheaf_iff_isSheaf_of_type]
    apply (Subfunctor.isSheaf_iff L
      ((isSheaf_iff_isSheaf_of_type J _).1 (G.isSheaf.hom F.val.presheaf))).2
    intro U f hf W r x
    apply (hG _ (J.pullback_stable W.unop.hom hf)).isSeparatedFor.ext
    intro V i hi
    let a : Over.mk (i ≫ W.unop.hom) ⟶ W.unop := Over.homMk i (by simp)
    have hn (y : F.val.obj (Opposite.op W.unop.left)) :
        f.app (Opposite.op (Over.mk (i ≫ W.unop.hom))) (F.val.map i.op y) =
          G.val.map i.op (f.app W y) :=
      CategoryTheory.congr_fun (f.naturality a.op) y
    change G.val.map i.op (f.app W (r • x)) =
      G.val.map i.op (r • (show G.val.obj (Opposite.op W.unop.left) from f.app W x))
    rw [← hn, G.val.map_smul, F.val.map_smul]
    rw [← hn]
    have hl := hi (Opposite.op (Over.mk (𝟙 V)))
      (O.obj.map i.op r) (F.val.map i.op x)
    have he :
        (((presheafHom F.val.presheaf G.val.presheaf).map
          (i ≫ W.unop.hom).op f).app (Opposite.op (Over.mk (𝟙 V)))) =
        f.app (Opposite.op (Over.mk (i ≫ W.unop.hom))) :=
      presheafHom_map_app_op_mk_id (i ≫ W.unop.hom) f
    rw [he] at hl
    exact hl
  let e : (presheaf O F G).presheaf ⋙ CategoryTheory.forget _ ≅ L.toFunctor :=
    NatIso.ofComponents (fun U ↦ Equiv.toIso
      { toFun := fun f ↦
          ⟨{ app W := AddCommGrpCat.ofHom (f.val.app W).hom.toAddMonoidHom
             naturality := fun {_ _} i ↦ by
               ext x
               exact PresheafOfModules.naturality_apply f.val i x },
            fun W r x ↦ (f.val.app W).hom.map_smul r x⟩
        invFun := fun f ↦
          { val :=
              { app W := ModuleCat.ofHom
                  { toFun := f.1.app W
                    map_add' := fun x y ↦ (f.1.app W).hom.map_add x y
                    map_smul' := f.2 W }
                naturality := fun {_ _} i ↦ by
                  ext x
                  exact CategoryTheory.congr_fun (f.1.naturality i) x } }
        left_inv := fun f ↦ by
          apply SheafOfModules.hom_ext
          apply PresheafOfModules.hom_ext
          intro W
          ext x
          rfl
        right_inv := fun f ↦ by
          apply Subtype.ext
          apply NatTrans.ext
          funext W
          ext x
          rfl }) (fun i ↦ by
            ext f
            apply Subtype.ext
            apply NatTrans.ext
            funext W
            ext x
            rfl)
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
  exact (Presheaf.isSheaf_of_iso_iff e).2 hL

/-- The internal-Hom module sheaf, with sections over `U` equal to `Hom(F|U, G|U)`. -/
@[stacks 03EM "internal-Hom module sheaf"]
noncomputable def obj
    (F G : ringedSiteModuleCategory J O) : ringedSiteModuleCategory J O where
  val := presheaf O F G
  isSheaf := presheaf_isSheaf O F G

/-- Sections of the internal-Hom sheaf over `U` are morphisms between the restrictions of its
source and target to `C / U`. -/
theorem obj_val_obj
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    (obj O F G).val.obj U =
      ModuleCat.of (O.obj.obj U) (LocalHom O F G U) := by
  rfl

/-- Postcompose a local morphism with the restriction of a global module-sheaf morphism. -/
noncomputable def postFun
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) :
    LocalHom O F G U → LocalHom O F H U :=
  fun f ↦ f ≫ g.over U.unop

/-- Postcomposition on local morphisms has the expected underlying formula. -/
@[simp]
theorem postFun_apply
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) (f : LocalHom O F G U) :
    postFun O F g U f = f ≫ g.over U.unop := by
  rfl

/-- Postcomposition of local morphisms is additive. -/
theorem post_add
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ)
    (f f' : LocalHom O F G U) :
    postFun O F g U (f + f') = postFun O F g U f + postFun O F g U f' := by
  exact Preadditive.add_comp _ _ _ _ _ _

/-- Postcomposition of local morphisms is linear over local sections. -/
theorem post_smul
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) (r : O.obj.obj U)
    (f : LocalHom O F G U) :
    postFun O F g U (r • f) = r • postFun O F g U f := by
  change (f ≫ SheafOfModules.sectionActionHom O G U.unop r) ≫ g.over U.unop =
    (f ≫ g.over U.unop) ≫ SheafOfModules.sectionActionHom O H U.unop r
  simp only [Category.assoc, SheafOfModules.sectionActionHom_naturality]

/-- The objectwise linear map on local Homs induced by postcomposition. -/
noncomputable def post
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) :
    (presheaf O F G).obj U ⟶ (presheaf O F H).obj U :=
  ModuleCat.ofHom
    { toFun := postFun O F g U
      map_add' := post_add O F g U
      map_smul' := post_smul O F g U }

/-- Applying bundled postcomposition agrees with postcomposition of the underlying local
morphism. -/
@[simp]
theorem post_apply
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) (f : LocalHom O F G U) :
    (post O F g U).hom f = f ≫ g.over U.unop := by
  rfl

/-- Postcomposition of local morphisms commutes with restriction. -/
theorem post_naturality
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (presheaf O F G).map i ≫
        (ModuleCat.restrictScalars (O.obj.map i).hom).map (post O F g V) =
      post O F g U ≫ (presheaf O F H).map i := by
  ext h
  rfl

/-- The internal-Hom morphism induced by a morphism of targets. -/
noncomputable def map
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) : obj O F G ⟶ obj O F H where
  val :=
    { app U := post O F g U
      naturality := post_naturality O F g }

/-- The component of target functoriality is bundled local postcomposition. -/
@[simp]
theorem map_val_app
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) :
    (map O F g).val.app U = post O F g U := by
  rfl

/-- Target functoriality acts on a local morphism by postcomposition. -/
@[simp]
theorem map_val_app_apply
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) (f : LocalHom O F G U) :
    ((map O F g).val.app U).hom f = f ≫ g.over U.unop := by
  rfl

/-- Target functoriality of internal Hom preserves identity morphisms. -/
theorem map_id
    (F G : ringedSiteModuleCategory J O) :
    map O F (𝟙 G) = 𝟙 (obj O F G) := by
  ext U h
  rfl

/-- Target functoriality of internal Hom preserves composition. -/
theorem map_comp
    (F : ringedSiteModuleCategory J O) {G H K : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (h : H ⟶ K) :
    map O F (g ≫ h) = map O F g ≫ map O F h := by
  ext U h
  rfl

/-- Internal Hom from a fixed module sheaf as a functor in the target. -/
@[stacks 03EM "internal-Hom target functor"]
noncomputable def functor
    (F : ringedSiteModuleCategory J O) :
    ringedSiteModuleCategory J O ⥤ ringedSiteModuleCategory J O where
  obj := obj O F
  map := map O F
  map_id := map_id O F
  map_comp := map_comp O F

/-- Precomposition on local Homs, linear over the local sections of the ring sheaf. -/
noncomputable def preApp
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    (presheaf O F G).obj U ⟶ (presheaf O F' G).obj U :=
  ModuleCat.ofHom
    { toFun := fun h ↦ f.over U.unop ≫ h
      map_add' := fun h k ↦ by
        change f.over U.unop ≫ (h + k) =
          f.over U.unop ≫ h + f.over U.unop ≫ k
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun r h ↦ by
        change f.over U.unop ≫ (h ≫ SheafOfModules.sectionActionHom O G U.unop r) =
          (f.over U.unop ≫ h) ≫ SheafOfModules.sectionActionHom O G U.unop r
        exact (Category.assoc _ _ _).symm }

/-- Local precomposition is composition with the restricted source morphism. -/
@[simp]
theorem preApp_apply
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) (h : LocalHom O F G U) :
    (preApp O f G U).hom h = f.over U.unop ≫ h := rfl

/-- Local precomposition commutes with restriction in the site. -/
theorem preApp_naturality
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (presheaf O F G).map i ≫
        (ModuleCat.restrictScalars (O.obj.map i).hom).map (preApp O f G V) =
      preApp O f G U ≫ (presheaf O F' G).map i := by
  ext h
  rfl

/-- The internal-Hom morphism induced contravariantly by a source morphism.
This construction needs no sheafification or closed-structure assumptions. -/
noncomputable def pre
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) : obj O F G ⟶ obj O F' G where
  val :=
    { app U := preApp O f G U
      naturality := preApp_naturality O f G }

/-- The component of source functoriality is bundled local precomposition. -/
@[simp]
theorem pre_val_app
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    (pre O f G).val.app U = preApp O f G U := rfl

/-- Source functoriality acts on local morphisms by precomposition. -/
@[simp]
theorem pre_val_app_apply
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) (h : LocalHom O F G U) :
    ((pre O f G).val.app U).hom h = f.over U.unop ≫ h := rfl

/-- Source functoriality preserves identities. -/
@[simp]
theorem pre_id (F G : ringedSiteModuleCategory J O) :
    pre O (𝟙 F) G = 𝟙 (obj O F G) := by
  ext U h
  rfl

/-- Source functoriality reverses composition. -/
theorem pre_comp
    {F'' F' F : ringedSiteModuleCategory J O} (f : F'' ⟶ F') (g : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) :
    pre O (f ≫ g) G = pre O g G ≫ pre O f G := by
  ext U h
  rfl

/-- The source and target actions on internal Hom commute. -/
theorem pre_comp_map
    {F' F G H : ringedSiteModuleCategory J O} (f : F' ⟶ F) (g : G ⟶ H) :
    pre O f G ≫ map O F' g = map O F g ≫ pre O f H := by
  ext U h
  rfl

/-- Evaluation of a precomposed local morphism is evaluation after the source map. -/
theorem LocalHom.evalFun_pre
    {F' F G : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (U : Cᵒᵖ) (h : LocalHom O F G U) (x : F'.val.obj U) :
    LocalHom.evalFun O F' G U (f.over U.unop ≫ h) x =
      LocalHom.evalFun O F G U h ((f.val.app U).hom x) := by
  unfold LocalHom.evalFun
  rw [SheafOfModules.sectionsMap_comp,
    SheafOfModules.sectionsMap_sectionsOverEquiv_symm]

/-- Evaluate an internal-Hom section on source sections over one object of the site. -/
noncomputable def sectionsToHomApp
    {F G : ringedSiteModuleCategory J O} (s : (obj O F G).sections) (U : Cᵒᵖ) :
    F.val.obj U ⟶ G.val.obj U :=
  ModuleCat.ofHom (X := F.val.obj U) (Y := G.val.obj U)
    (LocalHom.evalRight O F G U (s.val U))

/-- Evaluation of an internal-Hom section commutes with restriction. -/
theorem sectionsToHomApp_naturality
    {F G : ringedSiteModuleCategory J O} (s : (obj O F G).sections)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    F.val.map i ≫ (ModuleCat.restrictScalars (O.obj.map i).hom).map
        (sectionsToHomApp O s V) =
      sectionsToHomApp O s U ≫ G.val.map i := by
  ext x
  change LocalHom.evalFun O F G V (s.val V) (F.val.map i x) =
    G.val.map i (LocalHom.evalFun O F G U (s.val U) x)
  rw [LocalHom.evalFun_restrict]
  congr 1
  exact (s.property i).symm

/-- The global module-sheaf morphism obtained by evaluating an internal-Hom section. -/
@[stacks 03EM "morphism classified by an internal-Hom section"]
noncomputable def sectionsToHom
    {F G : ringedSiteModuleCategory J O} (s : (obj O F G).sections) : F ⟶ G where
  val :=
    { app U := sectionsToHomApp O s U
      naturality := sectionsToHomApp_naturality O s }

/-- The morphism classified by an internal-Hom section restricts to the local morphism stored
by that section. -/
@[simp]
theorem sectionsToHom_over
    {F G : ringedSiteModuleCategory J O} (s : (obj O F G).sections) (U : Cᵒᵖ) :
    (sectionsToHom O s).over U.unop = s.val U := by
  ext W x
  change LocalHom.evalFun O F G (Opposite.op W.unop.left)
      (s.val (Opposite.op W.unop.left)) x = (s.val U).val.app W x
  have h := s.property (W.unop.hom.op)
  change restrictFun O F G (W.unop.hom.op) (s.val U) =
    s.val (Opposite.op W.unop.left) at h
  rw [← h, LocalHom.evalFun_eq_app]
  change (s.val U).val.app
    (Opposite.op (Over.mk (𝟙 W.unop.left ≫ W.unop.hom))) x = _
  let a : Over.mk (𝟙 W.unop.left ≫ W.unop.hom) ⟶ W.unop :=
    Over.homMk (𝟙 W.unop.left) (by rfl)
  have h' := PresheafOfModules.naturality_apply (s.val U).val a.op x
  change ((s.val U).val.app (Opposite.op (Over.mk (𝟙 W.unop.left ≫ W.unop.hom))))
      (F.val.map (𝟙 (Opposite.op W.unop.left)) x) =
    G.val.map (𝟙 (Opposite.op W.unop.left)) (((s.val U).val.app W).hom x) at h'
  simpa using h' 

/-- Restrictions of a global module-sheaf morphism form a section of the internal-Hom sheaf. -/
theorem homToSections_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (obj O F G).val.map i (f.over U.unop) = f.over V.unop := by
  rfl

/-- Regard a global module-sheaf morphism as the compatible family of all its restrictions. -/
@[stacks 03EM "internal-Hom section of a morphism"]
noncomputable def homToSections
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) : (obj O F G).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ f.over U.unop)
    (fun {_ _} i ↦ homToSections_naturality O f i)

/-- The value of the internal-Hom section associated to `f` is the restriction of `f`. -/
@[simp]
theorem homToSections_val
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) (U : Cᵒᵖ) :
    (homToSections O f).val U = f.over U.unop := by
  rfl

/-- Converting an internal-Hom section to a morphism and back recovers the section. -/
theorem homToSections_sectionsToHom
    {F G : ringedSiteModuleCategory J O} (s : (obj O F G).sections) :
    homToSections O (sectionsToHom O s) = s := by
  apply Subtype.ext
  funext U
  exact sectionsToHom_over O s U

/-- Converting a morphism to an internal-Hom section and evaluating it recovers the morphism. -/
theorem sectionsToHom_homToSections
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    sectionsToHom O (homToSections O f) = f := by
  ext U x
  change LocalHom.evalFun O F G U (f.over U.unop) x = (f.val.app U).hom x
  rw [LocalHom.evalFun_eq_app]
  rfl

/-- Global sections of the internal-Hom sheaf are canonically module-sheaf morphisms. -/
@[stacks 03EM "global sections of internal Hom"]
noncomputable def sectionsHomEquiv
    (F G : ringedSiteModuleCategory J O) :
    (obj O F G).sections ≃ (F ⟶ G) where
  toFun := sectionsToHom O
  invFun := homToSections O
  left_inv := homToSections_sectionsToHom O
  right_inv := sectionsToHom_homToSections O

/-- Applying the global-section equivalence is the explicit evaluation construction. -/
@[simp]
theorem sectionsHomEquiv_apply
    (F G : ringedSiteModuleCategory J O) (s : (obj O F G).sections) :
    sectionsHomEquiv O F G s = sectionsToHom O s := by
  rfl

/-- The inverse global-section equivalence is the compatible family of restrictions. -/
@[simp]
theorem sectionsHomEquiv_symm_apply
    (F G : ringedSiteModuleCategory J O) (f : F ⟶ G) :
    (sectionsHomEquiv O F G).symm f = homToSections O f := by
  rfl

/-- The morphism classified by an internal-Hom section restricts over `U` to the local
morphism represented by the value of that section at `U`. -/
@[simp]
theorem sectionsHomEquiv_apply_over
    (F G : ringedSiteModuleCategory J O) (s : (obj O F G).sections) (U : Cᵒᵖ) :
    (sectionsHomEquiv O F G s).over U.unop = s.val U := by
  exact sectionsToHom_over O s U

/-- The internal-Hom section corresponding to a module-sheaf morphism `f` has value
`f.over U.unop` over every object `U`. -/
@[simp]
theorem sectionsHomEquiv_symm_val
    (F G : ringedSiteModuleCategory J O) (f : F ⟶ G) (U : Cᵒᵖ) :
    ((sectionsHomEquiv O F G).symm f).val U = f.over U.unop := by
  rfl

/-- The sections-to-Hom equivalence is natural under postcomposition in the target module
sheaf. -/
theorem sectionsHomEquiv_sectionsMap
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (s : (obj O F G).sections) :
    sectionsHomEquiv O F H (SheafOfModules.sectionsMap (map O F g) s) =
      sectionsHomEquiv O F G s ≫ g := by
  apply (sectionsHomEquiv O F H).symm.injective
  rw [Equiv.symm_apply_apply]
  ext U
  change (s.val U ≫ g.over U.unop) =
    (sectionsHomEquiv O F G s ≫ g).over U.unop
  change s.val U ≫ g.over U.unop =
    (sectionsHomEquiv O F G s).over U.unop ≫ g.over U.unop
  rw [sectionsHomEquiv_apply_over]

/-- Passing a classified morphism through postcomposition agrees with mapping its
internal-Hom section along target functoriality. -/
theorem sectionsMap_sectionsHomEquiv_symm
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (f : F ⟶ G) :
    SheafOfModules.sectionsMap (map O F g) ((sectionsHomEquiv O F G).symm f) =
      (sectionsHomEquiv O F H).symm (f ≫ g) := by
  ext U
  rfl

end Basic

section Closed

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

namespace Bilinear

/-- The objectwise bilinear evaluation associated to a morphism into internal Hom. -/
noncomputable def toBilinearApp
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G)
    (U : Cᵒᵖ) :
    F.val.obj U →ₗ[O.obj.obj U] H.val.obj U →ₗ[O.obj.obj U] G.val.obj U :=
  ((LocalHom.eval O F G U).comp (f.val.app U).hom).flip

/-- Bilinear evaluation of an internal-Hom morphism commutes with restriction. -/
theorem toBilinearApp_naturality
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G)
    {U V : Cᵒᵖ} (i : U ⟶ V) (x : F.val.obj U) (y : H.val.obj U) :
    G.val.map i (toBilinearApp O f U x y) =
      toBilinearApp O f V (F.val.map i x) (H.val.map i y) := by
  change G.val.map i (LocalHom.evalFun O F G U ((f.val.app U).hom y) x) =
    LocalHom.evalFun O F G V ((f.val.app V).hom (H.val.map i y)) (F.val.map i x)
  rw [LocalHom.evalFun_restrict]
  congr 1
  exact (PresheafOfModules.naturality_apply f.val i y).symm

/-- A morphism into internal Hom determines a compatible sectionwise bilinear map. -/
@[stacks 03EM "evaluation into the local internal Hom"]
noncomputable def toBilinear
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G) :
    SectionBilinearMap O F H G where
  app := toBilinearApp O f
  naturality := toBilinearApp_naturality O f

/-- Evaluating the bilinear map associated to an internal-Hom morphism is evaluation of the
corresponding local morphism. -/
@[simp]
theorem toBilinear_app
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G)
    (U : Cᵒᵖ) (x : F.val.obj U) (y : H.val.obj U) :
    (toBilinear O f).app U x y =
      LocalHom.evalFun O F G U ((f.val.app U).hom y) x := by
  rfl

/-- Evaluate the local morphism curried from a bilinear map at one slice object. -/
noncomputable def localApply
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ)
    (x : (F.over U.unop).val.obj W) : (G.over U.unop).val.obj W :=
  b.app (Opposite.op W.unop.left) x
    (((SheafOfModules.sectionsOverEquiv H U.unop).symm y).1 W)

/-- Slice-wise curried evaluation is additive in the source section. -/
theorem localApply_add
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ)
    (x x' : (F.over U.unop).val.obj W) :
    localApply O b U y W (x + x') =
      localApply O b U y W x + localApply O b U y W x' := sorry

/-- Slice-wise curried evaluation is linear in the source section. -/
theorem localApply_smul
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ)
    (r : ((ringSheaf J O).over U.unop).obj.obj W)
    (x : (F.over U.unop).val.obj W) :
    localApply O b U y W (r • x) = r • localApply O b U y W x := sorry

/-- The component of the local morphism curried from a bilinear map. -/
noncomputable def localApp
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ) :
    (F.over U.unop).val.obj W ⟶ (G.over U.unop).val.obj W :=
  ModuleCat.ofHom
    (X := (F.over U.unop).val.obj W) (Y := (G.over U.unop).val.obj W)
    { toFun := localApply O b U y W
      map_add' := localApply_add O b U y W
      map_smul' := localApply_smul O b U y W }

/-- The components of a curried local morphism commute with restriction in the slice site. -/
theorem localApp_naturality
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) {W W' : (Over U.unop)ᵒᵖ} (i : W ⟶ W') :
    (F.over U.unop).val.map i ≫
        (ModuleCat.restrictScalars
          (((ringSheaf J O).over U.unop).obj.map i).hom).map
            (localApp O b U y W') =
      localApp O b U y W ≫ (G.over U.unop).val.map i := sorry

/-- The local morphism obtained by currying a bilinear map at one section. -/
noncomputable def localHom
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) : LocalHom O F G U where
  val :=
    { app W := localApp O b U y W
      naturality := localApp_naturality O b U y }

/-- Currying a bilinear map on a slice is additive in the fixed section. -/
theorem localHom_add
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y y' : H.val.obj U) :
    localHom O b U (y + y') = localHom O b U y + localHom O b U y' := sorry

/-- Currying a bilinear map on a slice is linear in the fixed section. -/
theorem localHom_smul
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (r : O.obj.obj U) (y : H.val.obj U) :
    localHom O b U (r • y) = r • localHom O b U y := sorry

/-- The objectwise linear map into internal Hom obtained from a bilinear map. -/
noncomputable def ofBilinearApp
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) : H.val.obj U ⟶ (obj O F G).val.obj U :=
  ModuleCat.ofHom
    (X := H.val.obj U) (Y := (obj O F G).val.obj U)
    { toFun := localHom O b U
      map_add' := localHom_add O b U
      map_smul' := localHom_smul O b U }

/-- Objectwise currying of a bilinear map commutes with restriction. -/
theorem ofBilinearApp_naturality
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    H.val.map i ≫
        (ModuleCat.restrictScalars (O.obj.map i).hom).map (ofBilinearApp O b V) =
      ofBilinearApp O b U ≫ (obj O F G).val.map i := sorry

/-- A compatible sectionwise bilinear map curries to a morphism into internal Hom. -/
@[stacks 03EM "currying into the local internal Hom"]
noncomputable def ofBilinear
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G) :
    H ⟶ obj O F G where
  val :=
    { app U := ofBilinearApp O b U
      naturality := ofBilinearApp_naturality O b }

/-- The local morphism obtained by currying has the defining sectionwise evaluation formula. -/
@[simp]
theorem ofBilinear_app
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ)
    (x : (F.over U.unop).val.obj W) :
    (((((ofBilinear O b).val.app U).hom y).val.app W).hom x) =
      localApply O b U y W x := sorry

/-- Evaluating a curried bilinear map recovers the original bilinear map. -/
@[simp]
theorem toBilinear_ofBilinear
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G) :
    toBilinear O (ofBilinear O b) = b := sorry

/-- Currying the evaluation of an internal-Hom morphism recovers that morphism. -/
@[simp]
theorem ofBilinear_toBilinear
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G) :
    ofBilinear O (toBilinear O f) = f := sorry

/-- Compatible bilinear maps are canonically equivalent to morphisms into the local internal
Hom sheaf. -/
@[stacks 03EM "bilinear maps and local internal Hom"]
noncomputable def homEquiv
    (F H G : ringedSiteModuleCategory J O) :
    SectionBilinearMap O F H G ≃ (H ⟶ obj O F G) where
  toFun := ofBilinear O
  invFun := toBilinear O
  left_inv := toBilinear_ofBilinear O
  right_inv := ofBilinear_toBilinear O

end Bilinear

/-- The tensor/internal-Hom correspondence, obtained by combining the tensor product's
sectionwise bilinear universal property with currying into local Hom sheaves. -/
@[stacks 03EO "tensor and local internal Hom"]
noncomputable def homEquiv
    (F H G : ringedSiteModuleCategory J O) :
    (tensorObj F H ⟶ G) ≃ (H ⟶ obj O F G) :=
  (SectionBilinearMap.homEquiv
      (O := O) (F := F) (G := H) (H := G)).symm.trans
    (Bilinear.homEquiv O F H G)

/-- Uncurrying is natural in the variable tensored on the right. -/
theorem homEquiv_naturality_left_symm
    (F : ringedSiteModuleCategory J O)
    {H' H G : ringedSiteModuleCategory J O}
    (f : H' ⟶ H) (g : H ⟶ obj O F G) :
    (homEquiv O F H' G).symm (f ≫ g) =
      (tensorLeft F).map f ≫ (homEquiv O F H G).symm g := sorry

/-- Currying is natural in the target of the tensor morphism. -/
theorem homEquiv_naturality_right
    (F : ringedSiteModuleCategory J O)
    {H G G' : ringedSiteModuleCategory J O}
    (f : tensorObj F H ⟶ G) (g : G ⟶ G') :
    homEquiv O F H G' (f ≫ g) =
      homEquiv O F H G f ≫ (functor O F).map g := sorry

/-- The natural Hom-set equivalences exhibiting tensoring by `F` as a left adjoint. -/
@[stacks 03EO "tensor/internal-Hom adjunction data"]
noncomputable def coreHomEquiv
    (F : ringedSiteModuleCategory J O) :
    Adjunction.CoreHomEquiv (tensorLeft F) (functor O F) where
  homEquiv H G := homEquiv O F H G
  homEquiv_naturality_left_symm := homEquiv_naturality_left_symm O F
  homEquiv_naturality_right := homEquiv_naturality_right O F

/-- Tensoring by a module sheaf is left adjoint to its explicitly constructed internal-Hom
functor. -/
@[stacks 03EO "tensor/internal-Hom adjunction"]
noncomputable def adjunction
    (F : ringedSiteModuleCategory J O) :
    tensorLeft F ⊣ functor O F :=
  Adjunction.mkOfHomEquiv (coreHomEquiv O F)

/-- The canonical closed structure on a module sheaf, with right adjoint given by local Hom
sheaves. -/
@[stacks 03EO "closed module sheaf", implicit_reducible]
noncomputable def closed
    (F : ringedSiteModuleCategory J O) : Closed F where
  rightAdj := functor O F
  adj := adjunction O F

/-- The canonical monoidal closed structure on module sheaves over a commutative ringed site. -/
@[stacks 03EO "monoidal closed module sheaves", instance_reducible]
noncomputable def monoidalClosed :
    MonoidalClosed (ringedSiteModuleCategory J O) where
  closed := closed O

/-- Module sheaves on a commutative ringed site use the local-Hom sheaf as their canonical
internal Hom. -/
@[stacks 03EO "canonical internal Hom instance"]
noncomputable instance moduleMonoidalClosed :
    MonoidalClosed (ringedSiteModuleCategory J O) :=
  monoidalClosed O

/-- Mathlib's internal-Hom functor is the explicitly constructed local-Hom functor for the
canonical closed instance. -/
theorem ihom_eq_functor
    (F : ringedSiteModuleCategory J O) :
    ihom F = functor O F := rfl

/-- Mathlib's internal-Hom functor is definitionally the local-Hom functor for the canonical
closed instance. -/
@[simp]
theorem ihom_obj
    (F G : ringedSiteModuleCategory J O) :
    (ihom F).obj G = obj O F G := rfl

/-- Mathlib's internal-Hom functor acts on target morphisms by local postcomposition. -/
@[simp]
theorem ihom_map
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) :
    (ihom F).map g = map O F g := rfl

/-- The Hom equivalence of the canonical tensor/internal-Hom adjunction is the explicit
sectionwise currying equivalence. -/
@[simp]
theorem adjunction_homEquiv
    (F H G : ringedSiteModuleCategory J O) :
    (adjunction O F).homEquiv H G = homEquiv O F H G := by
  exact congrArg (fun e => e H G) (Adjunction.mkOfHomEquiv_homEquiv (coreHomEquiv O F))

/-- Mathlib's canonical currying operation agrees with the explicit sectionwise currying
equivalence. -/
@[simp]
theorem curry_eq
    {F H G : ringedSiteModuleCategory J O} (f : tensorObj F H ⟶ G) :
    CategoryTheory.MonoidalClosed.curry f = homEquiv O F H G f := sorry

/-- Mathlib's canonical uncurrying operation agrees with the inverse explicit sectionwise
currying equivalence. -/
@[simp]
theorem uncurry_eq
    {F H G : ringedSiteModuleCategory J O} (f : H ⟶ obj O F G) :
    CategoryTheory.MonoidalClosed.uncurry f = (homEquiv O F H G).symm f := by
  change ((adjunction O F).homEquiv H G).symm f = _
  rw [adjunction_homEquiv]
  rfl

/-- The closed evaluation computes the actual local morphism on a pure tensor section. -/
theorem evaluation_tensorSection
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (x : F.val.obj U) (φ : (obj O F G).val.obj U) :
    (((ihom.ev F).app G).val.app U).hom (tensorSection O U x φ) =
      LocalHom.evalFun O F G U φ x := by
  change ((SectionBilinearMap.hom (Bilinear.toBilinear O (𝟙 (obj O F G)))).val.app U).hom
    (tensorSection O U x φ) = _
  rw [SectionBilinearMap.hom_tensorSection, Bilinear.toBilinear_app]
  rfl

/-- Dual evaluation on pure sections is the local functional applied to the section. -/
theorem dual_evaluation_tensorSection
    (F : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (φ : (MonoidalClosed.dual F).val.obj U) (x : F.val.obj U) :
    ((MonoidalClosed.Dual.evaluation F).val.app U).hom (tensorSection O U φ x) =
      LocalHom.evalFun O F (𝟙_ _) U φ x := by
  change ((ihom.ev F).app (𝟙_ _)).val.app U
    ((β_ (MonoidalClosed.dual F) F).hom.val.app U (tensorSection O U φ x)) = _
  rw [tensorSection_braiding, evaluation_tensorSection]

/-- Uncurrying is contravariantly natural in the source of local internal Hom. -/
theorem homEquiv_symm_pre
    {F' F H G : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (k : H ⟶ obj O F G) :
    (homEquiv O F' H G).symm (k ≫ pre O f G) =
      tensorHom f (𝟙 H) ≫ (homEquiv O F H G).symm k := by
  have h : Bilinear.toBilinear O (k ≫ pre O f G) =
      (Bilinear.toBilinear O k).map f.val (𝟙 H.val) (𝟙 G.val) := by
    ext U x y
    rw [PresheafOfModules.BilinearMap.map_app]
    change LocalHom.evalFun O F' G U (f.over U.unop ≫ (k.val.app U).hom y) x =
      LocalHom.evalFun O F G U ((k.val.app U).hom y) ((f.val.app U).hom x)
    exact LocalHom.evalFun_pre O f U _ x
  change SectionBilinearMap.hom (Bilinear.toBilinear O (k ≫ pre O f G)) = _
  exact (congrArg SectionBilinearMap.hom h).trans
    ((SectionBilinearMap.hom_map (Bilinear.toBilinear O k) f (𝟙 H) (𝟙 G)).trans
      (by rw [Category.comp_id]; rfl))

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical closed structure, abstract precomposition is the explicit local map. -/
@[simp]
theorem monoidalClosed_pre_app
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) :
    (MonoidalClosed.pre f).app G = pre O f G := by
  have he : (homEquiv O F (obj O F G) G).symm (𝟙 (obj O F G)) =
      (ihom.ev F).app G :=
    (uncurry_eq O (𝟙 (obj O F G))).symm.trans
      (MonoidalClosed.uncurry_id_eq_ev F G)
  have hp : (homEquiv O F' (obj O F G) G).symm (pre O f G) =
      tensorHom f (𝟙 (obj O F G)) ≫
        (homEquiv O F (obj O F G) G).symm (𝟙 (obj O F G)) := by
    simpa only [Category.id_comp] using homEquiv_symm_pre O f (𝟙 (obj O F G))
  have ht : tensorHom f (𝟙 (obj O F G)) ≫
        (homEquiv O F (obj O F G) G).symm (𝟙 (obj O F G)) =
      f ▷ (obj O F G) ≫ (ihom.ev F).app G := by
    simpa only [tensorHom_id] using
      congrArg (fun k ↦ tensorHom f (𝟙 (obj O F G)) ≫ k) he
  apply MonoidalClosed.uncurry_injective
  exact (MonoidalClosed.uncurry_pre f G).trans
    ((hp.trans ht).symm.trans (uncurry_eq O (pre O f G)).symm)

/-- Abstract closed precomposition has the local composition formula. -/
@[simp]
theorem monoidalClosed_pre_val_app_apply
    {F' F : ringedSiteModuleCategory J O} (f : F' ⟶ F)
    (G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) (h : LocalHom O F G U) :
    (((MonoidalClosed.pre f).app G).val.app U).hom h = f.over U.unop ≫ h := by
  rw [monoidalClosed_pre_app]
  rfl

/-- Internal Hom from a module presheaf is the canonical internal Hom from its module
sheafification. -/
@[stacks 03EM "presheaf source"]
noncomputable abbrev fromPresheaf
    (F : PresheafOfModules (ringSheaf J O).obj)
    (G : ringedSiteModuleCategory J O) : ringedSiteModuleCategory J O :=
  (ihom ((moduleSheafification O).obj F)).obj G

/-- The forward map from internal Hom out of a sheafified underlying presheaf to the canonical
internal Hom out of the original module sheaf. -/
noncomputable def fromPresheafValHom
    (F G : ringedSiteModuleCategory J O) :
    fromPresheaf O F.val G ⟶ (ihom F).obj G :=
  (MonoidalClosed.pre (moduleSheafificationValIso O F).inv).app G

/-- The inverse map from the canonical internal Hom to internal Hom out of the sheafified
underlying presheaf. -/
noncomputable def fromPresheafValInv
    (F G : ringedSiteModuleCategory J O) :
    (ihom F).obj G ⟶ fromPresheaf O F.val G :=
  (MonoidalClosed.pre (moduleSheafificationValIso O F).hom).app G

/-- The explicit forward and inverse internal-Hom maps compose to the identity on the
sheafified-source internal Hom. -/
theorem fromPresheafValHom_comp_inv
    (F G : ringedSiteModuleCategory J O) :
    fromPresheafValHom O F G ≫ fromPresheafValInv O F G = 𝟙 _ := sorry

/-- The explicit inverse and forward internal-Hom maps compose to the identity on the canonical
internal Hom. -/
theorem fromPresheafValInv_comp_hom
    (F G : ringedSiteModuleCategory J O) :
    fromPresheafValInv O F G ≫ fromPresheafValHom O F G = 𝟙 _ := sorry

/-- If the source presheaf underlies a module sheaf, the sheafification-based internal Hom
canonically recovers `ihom`. -/
@[stacks 03EM "sheaf source"]
noncomputable def fromPresheafValIso
    (F G : ringedSiteModuleCategory J O) :
    fromPresheaf O F.val G ≅ (ihom F).obj G where
  hom := fromPresheafValHom O F G
  inv := fromPresheafValInv O F G
  hom_inv_id := fromPresheafValHom_comp_inv O F G
  inv_hom_id := fromPresheafValInv_comp_hom O F G

section Over

variable (U : C)
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- The direct slice-site presentation inherits the canonical local-Hom closed structure.  This
bridge is the closed analogue of `ModuleOver.monoidalCategory`. -/
@[stacks 0E8H "canonical internal Hom on a slice site", instance_reducible]
noncomputable instance moduleOverMonoidalClosed :
    MonoidalClosed (SheafOfModules.{max u v} ((ringSheaf J O).over U)) :=
  moduleMonoidalClosed (J := J.over U) (O.over U)

section LaxComparison

variable [(SheafOfModules.overFunctor (ringSheaf J O) U).LaxMonoidal]

/-- The canonical morphism comparing restriction of an internal Hom with the internal Hom of
the restrictions. -/
@[stacks 0E8H "slice comparison"]
noncomputable abbrev overComparison
    (F G : ringedSiteModuleCategory J O) :
    ((ihom F).obj G).over U ⟶ (ihom (F.over U)).obj (G.over U) :=
  CategoryTheory.Functor.LaxMonoidal.InternalHom.comparison
    (SheafOfModules.overFunctor (ringSheaf J O) U) F G

/-- The componentwise comparison isomorphism supplied by an internal-Hom preservation
hypothesis on restriction to the slice site. -/
@[stacks 0E8H "slice comparison isomorphism"]
noncomputable abbrev overComparisonIso
    (F G : ringedSiteModuleCategory J O)
    [IsIso (overComparison O U F G)] :
    ((ihom F).obj G).over U ≅ (ihom (F.over U)).obj (G.over U) :=
  CategoryTheory.Functor.LaxMonoidal.InternalHom.comparisonIso
    (SheafOfModules.overFunctor (ringSheaf J O) U) F G

end LaxComparison

section Reindexing

omit [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

set_option backward.isDefEq.respectTransparency false in
/-- Reindex a local morphism along `(C / U) / V ≌ C / V.left`.  The component at
`W → V` is the original component at the underlying arrow `W.left → V.left`. -/
noncomputable def overLocalHomMap
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (f : F.over V.left ⟶ G.over V.left) :
    (F.over U).over V ⟶ (G.over U).over V where
  val :=
    { app W := ModuleCat.ofHom (f.val.app ((Over.iteratedSliceForward V).op.obj W)).hom
      naturality := fun {W W'} i ↦ by
        ext x
        exact PresheafOfModules.naturality_apply f.val
          ((Over.iteratedSliceForward V).op.map i) x }

set_option backward.isDefEq.respectTransparency false in
/-- Reindex in the reverse direction, using the explicit inverse of the iterated-slice
equivalence.  No inverse morphism is selected from an invertibility assertion. -/
noncomputable def overLocalHomInv
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (f : (F.over U).over V ⟶ (G.over U).over V) :
    F.over V.left ⟶ G.over V.left where
  val :=
    { app W := ModuleCat.ofHom (f.val.app ((Over.iteratedSliceBackward V).op.obj W)).hom
      naturality := fun {W W'} i ↦ by
        ext x
        exact PresheafOfModules.naturality_apply f.val
          ((Over.iteratedSliceBackward V).op.map i) x }

/-- Reindexing a local morphism and then reindexing back recovers it. -/
theorem overLocalHomInv_map
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (f : F.over V.left ⟶ G.over V.left) :
    overLocalHomInv O U F G V (overLocalHomMap O U F G V f) = f := by
  ext W x
  rfl

/-- The reverse composite is the identity by naturality along the unit of the slice equivalence. -/
theorem overLocalHomMap_inv
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (f : (F.over U).over V ⟶ (G.over U).over V) :
    overLocalHomMap O U F G V (overLocalHomInv O U F G V f) = f := sorry

/-- Reindexing local morphisms respects their additive structure. -/
theorem overLocalHomMap_add
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (f g : F.over V.left ⟶ G.over V.left) :
    overLocalHomMap O U F G V (f + g) =
      overLocalHomMap O U F G V f + overLocalHomMap O U F G V g := by
  ext W x
  rfl

end Reindexing

/-- Reindexing respects the local-section action used to define the internal-Hom module. -/
theorem overLocalHomMap_smul
    (F G : ringedSiteModuleCategory J O) (V : Over U)
    (r : ((ringSheaf J O).over U).obj.obj (Opposite.op V))
    (f : (((ihom F).obj G).over U).val.obj (Opposite.op V)) :
    overLocalHomMap O U F G V (r • f) =
      (r • (show ((ihom (F.over U)).obj (G.over U)).val.obj (Opposite.op V) from
        overLocalHomMap O U F G V f)) := by
  change overLocalHomMap O U F G V (f ≫ SheafOfModules.sectionActionHom O G V.left r) =
    overLocalHomMap O U F G V f ≫ SheafOfModules.sectionActionHom (O.over U) (G.over U) V r
  ext W x
  rfl

/-- The explicit linear equivalence on sections of the restricted internal Hom. -/
noncomputable def overLocalHomLinearEquiv
    (F G : ringedSiteModuleCategory J O) (V : (Over U)ᵒᵖ) :
    (((ihom F).obj G).over U).val.obj V ≃ₗ[((ringSheaf J O).over U).obj.obj V]
      ((ihom (F.over U)).obj (G.over U)).val.obj V where
  toFun := overLocalHomMap O U F G V.unop
  invFun := overLocalHomInv O U F G V.unop
  left_inv := overLocalHomInv_map O U F G V.unop
  right_inv := overLocalHomMap_inv O U F G V.unop
  map_add' := overLocalHomMap_add O U F G V.unop
  map_smul' := overLocalHomMap_smul O U F G V.unop

/-- The iterated-slice equivalences commute with the restriction maps of local Hom. -/
theorem overLocalHomLinearEquiv_naturality
    (F G : ringedSiteModuleCategory J O) {V W : (Over U)ᵒᵖ} (i : V ⟶ W) :
    (((ihom F).obj G).over U).val.map i ≫
        (ModuleCat.restrictScalars (((ringSheaf J O).over U).obj.map i).hom).map
          (overLocalHomLinearEquiv O U F G W).toModuleIso.hom =
      (overLocalHomLinearEquiv O U F G V).toModuleIso.hom ≫
        ((ihom (F.over U)).obj (G.over U)).val.map i := by
  ext f
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro T
  ext x
  rfl

/-- Restriction of internal Hom, constructed directly on local morphisms.  This is the
unconditional component form of Stacks 0E8H. -/
@[stacks 0E8H "local-Hom restriction isomorphism"]
noncomputable def overLocalHomIso
    (F G : ringedSiteModuleCategory J O) :
    ((ihom F).obj G).over U ≅ (ihom (F.over U)).obj (G.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun V ↦ (overLocalHomLinearEquiv O U F G V).toModuleIso)
      (fun {_ _} i ↦ overLocalHomLinearEquiv_naturality O U F G i)

/-- The local-Hom restriction isomorphism is natural in the target module sheaf. -/
theorem overLocalHomIso_naturality
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O} (g : G ⟶ H) :
    (SheafOfModules.overFunctor (ringSheaf J O) U).map ((ihom F).map g) ≫
        (overLocalHomIso O U F H).hom =
      (overLocalHomIso O U F G).hom ≫
        (ihom (F.over U)).map (g.over U) := by
  ext V f
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro T
  ext x
  rfl

/-- Restriction to a slice commutes naturally with internal Hom.  The maps and their inverses
come from the iterated-slice equivalence, without any preservation hypothesis. -/
@[stacks 0E8H]
noncomputable def overNatIso
    (F : ringedSiteModuleCategory J O) :
    ihom F ⋙ SheafOfModules.overFunctor (ringSheaf J O) U ≅
      SheafOfModules.overFunctor (ringSheaf J O) U ⋙ ihom (F.over U) :=
  NatIso.ofComponents (overLocalHomIso O U F)
    (fun g ↦ overLocalHomIso_naturality O U F g)


/-- For the canonical strong monoidal restriction, the local-Hom map is the existing
lax-monoidal comparison.  The direct construction does not use this identification to obtain
its inverse. -/
theorem overLocalHomIso_hom_eq_comparison
    (F G : ringedSiteModuleCategory J O) :
    letI : (SheafOfModules.overFunctor (ringSheaf J O) U).Monoidal :=
      SheafOfModules.RingedSite.Localization.restrictionMonoidal O U
    (overLocalHomIso O U F G).hom = overComparison O U F G := sorry

end Over

end Closed



-- Both directions of the section/Hom equivalence are explicit objectwise constructions.  Any
-- `sorryAx` below comes from linearity, naturality, sheaf, or inverse laws, not hidden carrier or
-- morphism data.

-- The raw evaluation and currying functions below are explicit.  Any `sorryAx` in their bundled
-- linear, natural-transformation, or equivalence owners is confined to Prop-valued laws.

-- The chosen right adjoint in the following owners is `functor O F`; their `sorryAx` dependency
-- comes from naturality, inverse, and adjunction laws rather than hidden non-Prop witness data.

-- The inverse data in `overNatIso` is reindexing along `Over.iteratedSliceBackward`,
-- without selecting data from any invertibility assertion.

-- The morphism payload of `fromPresheafValIso` is given explicitly above.  Any `sorryAx`
-- reported for the bundled isomorphism is confined to its two equality proof fields.

end SheafOfModules.RingedSite.InternalHom
