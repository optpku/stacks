module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Properties
public import ReasLib.Topology.Sheaves.Pullback.Forget
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Properties of extension by an initial object

This module is the canonical sheaf-level API for extension by an initial object along an open
subspace inclusion. The construction itself is owned by
`TopCat.Presheaf.ExtensionByInitial` and `TopCat.Sheaf.ExtensionByInitial`; the generic
presheaf adjunction lives in `TopCat.Presheaf.ExtensionByInitial.Properties`. This file owns the
sheaf adjunction, stalk, essential-image, and coefficient-category-specialized properties.

The sheaf API is organized under the construction namespaces:

- `TopCat.Sheaf.ExtensionByInitial.Properties` for the sheaf adjunction and stalks;
- `TopCat.Sheaf.ExtensionByInitial.Type` and `.AddCommGrp` for common coefficients.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w v u

section Sheaf

variable {X : TopCat.{w}}
variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C]
variable [HasLimits C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

namespace TopCat.Sheaf.ExtensionByInitial.Properties

/- The baseline presheaf API predates the ordinary-restriction presentation.  The
componentwise maps below are kept local to this sheaf module so that the weak
adjunction does not depend on the colimit-based presheaf pullback. -/
abbrev restrictionFunctor (U : Opens X) :
    X.Presheaf C ⥤ (space U).Presheaf C :=
  (Functor.whiskeringLeft _ _ C).obj U.isOpenEmbedding.functor.op

noncomputable def restrictionUnitApp (U : Opens X) (ℱ : (space U).Presheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ℱ.obj V ⟶
      ((restrictionFunctor (C := C) U).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).obj V :=
  let hImage : U.isOpenEmbedding.functor.obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let hValue :
      (TopCat.Presheaf.ExtensionByInitial.presheaf U ℱ).obj
          (op (U.isOpenEmbedding.functor.obj (unop V))) =
        ℱ.obj (op (preimageOpen U (U.isOpenEmbedding.functor.obj (unop V)))) := by
    classical
    change (if U.isOpenEmbedding.functor.obj (unop V) ≤ U then
      ℱ.obj (op (preimageOpen U (U.isOpenEmbedding.functor.obj (unop V)))) else ⊥_ C) = _
    rw [if_pos hImage]
  let hObj := hValue.trans
    (congrArg ℱ.obj
      (congrArg op (Opens.map_functor_eq (unop V))))
  eqToHom hObj.symm

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem restrictionUnitApp_naturality (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    ℱ.map i ≫ restrictionUnitApp U ℱ W =
      restrictionUnitApp U ℱ V ≫
        ((restrictionFunctor (C := C) U).obj
          ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i := by
  classical
  have hV : U.isOpenEmbedding.functor.obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  have hW : U.isOpenEmbedding.functor.obj (unop W) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  change ℱ.map i ≫ restrictionUnitApp U ℱ W = restrictionUnitApp U ℱ V ≫
    TopCat.Presheaf.ExtensionByInitial.map U ℱ (U.isOpenEmbedding.functor.op.map i)
  dsimp only [restrictionUnitApp]
  rw [TopCat.Presheaf.ExtensionByInitial.map,
    dif_pos (show unop (U.isOpenEmbedding.functor.op.obj V) ≤ U from hV)]
  apply (cancel_mono (eqToHom
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hW))).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id]
  change ℱ.map i ≫
      eqToHom (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop W)))).symm =
    eqToHom (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop V)))).symm ≫
      ℱ.map ((Opens.map (inclusion U)).map (U.isOpenEmbedding.functor.map i.unop)).op
  rw [← eqToHom_map ℱ (congrArg op (Opens.map_functor_eq (unop W))).symm,
    ← eqToHom_map ℱ (congrArg op (Opens.map_functor_eq (unop V))).symm,
    ← Functor.map_comp, ← Functor.map_comp]
  apply Functor.congr_map
  exact Subsingleton.elim _ _

noncomputable def restrictionUnit (U : Opens X) (ℱ : (space U).Presheaf C) :
    ℱ ⟶ (restrictionFunctor (C := C) U).obj
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) where
  app := restrictionUnitApp U ℱ
  naturality := fun _ _ i => restrictionUnitApp_naturality U ℱ i

noncomputable def restrictionTo (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢 :=
  restrictionUnit U ℱ ≫ (restrictionFunctor (C := C) U).map η

noncomputable def restrictionLiftApp (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢)
    (V : (Opens X)ᵒᵖ) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).obj V ⟶ 𝒢.obj V := by
  classical
  by_cases hV : unop V ≤ U
  · let hImage :
        U.isOpenEmbedding.functor.obj (preimageOpen U (unop V)) = unop V :=
      (Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV)
    exact eqToHom (by
      change (if unop V ≤ U then
        ℱ.obj (op (preimageOpen U (unop V))) else ⊥_ C) = _
      rw [if_pos hV]) ≫
      η.app (op (preimageOpen U (unop V))) ≫
        𝒢.map (eqToHom (congrArg op hImage))
  · exact eqToHom (by
      change (if unop V ≤ U then
        ℱ.obj (op (preimageOpen U (unop V))) else ⊥_ C) = _
      rw [if_neg hV]) ≫ initial.to (𝒢.obj V)

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem restrictionLiftApp_naturality (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢)
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).map i ≫
        restrictionLiftApp U η W =
      restrictionLiftApp U η V ≫ 𝒢.map i := by
  classical
  by_cases hV : unop V ≤ U
  · have hW : unop W ≤ U := i.unop.le.trans hV
    let k := ((Opens.map (inclusion U)).map i.unop).op
    let eV : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))) = V :=
      congrArg op ((Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV))
    let eW : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop W))) = W :=
      congrArg op ((Opens.functor_map_eq_inf U (unop W)).trans (inf_eq_left.mpr hW))
    change TopCat.Presheaf.ExtensionByInitial.map U ℱ i ≫ restrictionLiftApp U η W = _
    rw [TopCat.Presheaf.ExtensionByInitial.map, dif_pos hV]
    simp only [restrictionLiftApp, dif_pos hV, dif_pos hW, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [η.naturality_assoc]
    have hm : 𝒢.map (U.isOpenEmbedding.functor.op.map k) ≫ 𝒢.map (eqToHom eW) =
        𝒢.map (eqToHom eV) ≫ 𝒢.map i := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply Functor.congr_map
      exact Subsingleton.elim _ _
    simpa only [restrictionFunctor, Functor.whiskeringLeft, Functor.comp_map,
      Category.assoc] using congrArg
      (fun f ↦ eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hV) ≫
        η.app (op (preimageOpen U (unop V))) ≫ f) hm
  · apply (cancel_epi (eqToHom
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ hV).symm)).1
    exact initial.hom_ext _ _

noncomputable def restrictionLift (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢) :
    (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢 where
  app := restrictionLiftApp U η
  naturality := fun _ _ i => restrictionLiftApp_naturality U η i

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem restrictionLaws (U : Opens X) :
    (∀ {ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢),
      restrictionLift U (restrictionTo U η) = η) ∧
    (∀ {ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (η : ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢),
      restrictionTo U (restrictionLift U η) = η) ∧
    (∀ {ℱ' ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (f : ℱ' ⟶ ℱ) (g : ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢),
      restrictionLift U (f ≫ g) =
        (TopCat.Presheaf.ExtensionByInitial.functor U).map f ≫
          restrictionLift U g) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ℱ 𝒢 η
    apply NatTrans.ext
    funext V
    by_cases hV : unop V ≤ U
    · let e : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))) = V :=
        congrArg op ((Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV))
      change restrictionLiftApp U (restrictionTo U η) V = η.app V
      simp only [restrictionLiftApp, dif_pos hV]
      change eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hV) ≫
        (restrictionUnitApp U ℱ (op (preimageOpen U (unop V))) ≫
          η.app (op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))))) ≫
            𝒢.map (eqToHom e) = η.app V
      simp only [Category.assoc]
      dsimp only [restrictionUnitApp]
      simp only [eqToHom_trans_assoc]
      change eqToHom (congrArg ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).obj e.symm) ≫
        η.app (op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V)))) ≫
          𝒢.map (eqToHom e) = η.app V
      rw [← eqToHom_map ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) e.symm]
      exact (NatTrans.congr η e.symm).symm
    · apply (cancel_epi (eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ hV).symm)).1
      exact initial.hom_ext _ _
  · intro ℱ 𝒢 η
    apply NatTrans.ext
    funext V
    let A := U.isOpenEmbedding.functor.obj (unop V)
    have hA : A ≤ U :=
      (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
        (Opens.isOpenEmbedding_obj_top U)
    let e : op (preimageOpen U A) = V := congrArg op (Opens.map_functor_eq (unop V))
    let eA : op (U.isOpenEmbedding.functor.obj (preimageOpen U A)) = op A :=
      congrArg op ((Opens.functor_map_eq_inf U A).trans (inf_eq_left.mpr hA))
    change restrictionUnitApp U ℱ V ≫ restrictionLiftApp U η (op A) = η.app V
    simp only [restrictionLiftApp, dif_pos hA]
    dsimp only [restrictionUnitApp]
    simp only [Category.assoc, eqToHom_trans_assoc]
    change eqToHom (congrArg ℱ.obj e.symm) ≫ η.app (op (preimageOpen U A)) ≫
      𝒢.map (eqToHom eA) = η.app V
    rw [← eqToHom_map ℱ e.symm, η.naturality_assoc]
    change η.app V ≫ 𝒢.map (U.isOpenEmbedding.functor.op.map (eqToHom e.symm)) ≫
      𝒢.map (eqToHom eA) = η.app V
    rw [← Functor.map_comp]
    have he : U.isOpenEmbedding.functor.op.map (eqToHom e.symm) ≫ eqToHom eA =
        𝟙 (op A) := Subsingleton.elim _ _
    rw [he]
    exact (congrArg (fun f ↦ η.app V ≫ f) (𝒢.map_id (op A))).trans (Category.comp_id _)
  · intro ℱ' ℱ 𝒢 f g
    apply NatTrans.ext
    funext V
    change restrictionLiftApp U (f ≫ g) V =
      TopCat.Presheaf.ExtensionByInitial.homApp U f V ≫ restrictionLiftApp U g V
    by_cases hV : unop V ≤ U
    · simp [restrictionLiftApp, TopCat.Presheaf.ExtensionByInitial.homApp, hV, Category.assoc]
    · apply (cancel_epi (eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ' hV).symm)).1
      exact initial.hom_ext _ _

noncomputable def restrictionHomEquiv (U : Opens X) (ℱ : (space U).Presheaf C)
    (𝒢 : X.Presheaf C) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (restrictionFunctor (C := C) U).obj 𝒢) where
  toFun := restrictionTo U
  invFun := restrictionLift U
  left_inv := fun η => (restrictionLaws U).1 η
  right_inv := fun η => (restrictionLaws U).2.1 η

/-- The Hom equivalence characterizing sheaf extension by an initial object. -/
noncomputable def homEquiv (U : Opens X) (ℱ : (space U).Sheaf C)
    (𝒢 : X.Sheaf C) :
    ((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (U.isOpenEmbedding.sheafPullback C).obj 𝒢) := by
  letI := U.isOpenEmbedding.functor_isContinuous
  exact
    ((sheafificationAdjunction (Opens.grothendieckTopology X) C).homEquiv
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf) 𝒢).trans
      ((restrictionHomEquiv U ℱ.presheaf 𝒢.presheaf).trans
        ((Iso.homCongr (Iso.refl _)
            ((U.isOpenEmbedding.functor.sheafPushforwardContinuousCompSheafToPresheafIso C
              (Opens.grothendieckTopology (space U))
              (Opens.grothendieckTopology X)).app 𝒢)).symm.trans
          ((fullyFaithfulSheafToPresheaf
            (Opens.grothendieckTopology (space U)) C).homEquiv).symm))

/-- The inverse transpose of a morphism into sheaf pullback. -/
noncomputable def lift (U : Opens X) {ℱ : (space U).Sheaf C} {𝒢 : X.Sheaf C}
    (η : ℱ ⟶ (U.isOpenEmbedding.sheafPullback C).obj 𝒢) :
    (TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢 :=
  (homEquiv U ℱ 𝒢).symm η

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse Hom transpose is natural in its source sheaf. -/
theorem homEquiv_naturality_left_symm (U : Opens X)
    {ℱ' ℱ : (space U).Sheaf C} {𝒢 : X.Sheaf C}
    (f : ℱ' ⟶ ℱ)
    (g : ℱ ⟶ (U.isOpenEmbedding.sheafPullback C).obj 𝒢) :
    (homEquiv U ℱ' 𝒢).symm (f ≫ g) =
      (TopCat.Sheaf.ExtensionByInitial.functor U).map f ≫
        (homEquiv U ℱ 𝒢).symm g := by
  let a := sheafificationAdjunction (Opens.grothendieckTopology X) C
  letI := U.isOpenEmbedding.functor_isContinuous
  let e := U.isOpenEmbedding.functor.sheafPushforwardContinuousCompSheafToPresheafIso C
    (Opens.grothendieckTopology (space U)) (Opens.grothendieckTopology X)
  change (a.homEquiv _ _).symm
      (restrictionLift U (𝟙 _ ≫ (f ≫ g).hom ≫ e.hom.app 𝒢)) =
    (TopCat.Sheaf.ExtensionByInitial.functor U).map f ≫
      (a.homEquiv _ _).symm (restrictionLift U (𝟙 _ ≫ g.hom ≫ e.hom.app 𝒢))
  simp only [Category.id_comp]
  change (a.homEquiv _ _).symm (restrictionLift U ((f.hom ≫ g.hom) ≫ e.hom.app 𝒢)) = _
  rw [Category.assoc, (restrictionLaws U).2.2]
  exact a.homEquiv_naturality_left_symm _ _

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
/-- The forward Hom transpose is natural in its target sheaf. -/
theorem homEquiv_naturality_right (U : Opens X)
    {ℱ : (space U).Sheaf C} {𝒢 𝒢' : X.Sheaf C}
    (f : (TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢)
    (g : 𝒢 ⟶ 𝒢') :
    homEquiv U ℱ 𝒢' (f ≫ g) =
      homEquiv U ℱ 𝒢 f ≫
        (U.isOpenEmbedding.sheafPullback C).map g := by
  apply (sheafToPresheaf (Opens.grothendieckTopology (space U)) C).map_injective
  let a := sheafificationAdjunction (Opens.grothendieckTopology X) C
  letI := U.isOpenEmbedding.functor_isContinuous
  let e := U.isOpenEmbedding.functor.sheafPushforwardContinuousCompSheafToPresheafIso C
    (Opens.grothendieckTopology (space U)) (Opens.grothendieckTopology X)
  change (𝟙 _ ≫ restrictionTo U ((a.homEquiv _ _) (f ≫ g)) ≫ e.inv.app 𝒢') =
    (𝟙 _ ≫ restrictionTo U ((a.homEquiv _ _) f) ≫ e.inv.app 𝒢) ≫
      ((U.isOpenEmbedding.sheafPullback C).map g).hom
  simp only [Category.id_comp]
  rw [a.homEquiv_naturality_right]
  simp only [restrictionTo, Functor.map_comp, Category.assoc]
  erw [e.inv.naturality]
  rfl

/-- The adjunction from sheaf extension by an initial object to sheaf pullback. -/
noncomputable def adjunction (U : Opens X) :
    TopCat.Sheaf.ExtensionByInitial.functor U ⊣
      (U.isOpenEmbedding.sheafPullback C : X.Sheaf C ⥤ (space U).Sheaf C) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv U
      homEquiv_naturality_left_symm := homEquiv_naturality_left_symm U
      homEquiv_naturality_right := homEquiv_naturality_right U }

/-- The Hom equivalence of the canonical adjunction is the explicit sheaf Hom equivalence. -/
theorem adjunction_homEquiv (U : Opens X) (ℱ : (space U).Sheaf C)
    (𝒢 : X.Sheaf C) :
    (adjunction (C := C) U).homEquiv ℱ 𝒢 = homEquiv U ℱ 𝒢 := by
  simp only [adjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The counit component is the inverse transpose of the identity on the pulled-back sheaf. -/
theorem adjunction_counit_app (U : Opens X) (𝒢 : X.Sheaf C) :
    (adjunction (C := C) U).counit.app 𝒢 =
      lift U (𝟙 ((U.isOpenEmbedding.sheafPullback C).obj 𝒢)) := by
  change (adjunction (C := C) U).counit.app 𝒢 =
    (homEquiv U _ 𝒢).symm (𝟙 _)
  rw [← adjunction_homEquiv]
  exact ((adjunction (C := C) U).homEquiv_symm_id 𝒢).symm

/- The general sheaf pullback is related to ordinary open restriction by the
canonical open-map comparison.  This compatibility API keeps the general
pullback available to consumers that need it, while the core adjunction above
only uses ordinary restriction. -/
noncomputable def pullbackAdjunction (U : Opens X) :
    TopCat.Sheaf.ExtensionByInitial.functor U ⊣
      (TopCat.Sheaf.pullback C (inclusion U) : X.Sheaf C ⥤ (space U).Sheaf C) :=
  (adjunction (C := C) U).ofNatIsoRight
    (U.isOpenEmbedding.sheafPullbackIso C).symm

/-- Outside the open subspace, the stalk of extension by an initial object is initial. -/
theorem stalk_isInitial_of_not_mem (U : Opens X) (ℱ : (space U).Sheaf C)
    (x : X) (hx : x ∉ (U : Set X)) :
    IsIso (initial.to
      (((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ).presheaf.stalk x)) := by
  let P := (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf
  let D := (OpenNhds.inclusion x).op ⋙ P
  have hi (V : (OpenNhds x)ᵒᵖ) : IsInitial (D.obj V) := by
    have hV : ¬ V.unop.1 ≤ U := fun h => hx (h V.unop.2)
    exact initialIsInitial.ofIso
      (eqToIso (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le
        U ℱ.presheaf hV)).symm
  let hs : IsInitial (colimit D) := IsInitial.ofUniqueHom
    (fun Y => colimit.desc D
      { pt := Y
        ι :=
          { app := fun V => (hi V).to Y
            naturality := fun V W i => (hi V).hom_ext _ _ } })
    (by
      intro Y f
      apply colimit.hom_ext
      intro V
      exact (hi V).hom_ext _ _)
  exact isIso_of_isInitial initialIsInitial
    (hs.ofIso (TopCat.Presheaf.SheafificationStalk.iso P x)) _

/-- Restricting the presheaf extension `jₚ! ℱ` along the open-subspace inclusion recovers `ℱ`:
the inverse of the presheaf unit, transported along the open-map description of pullback. -/
noncomputable def restrictionIsoInvApp (U : Opens X) (ℱ : (space U).Presheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ((restrictionFunctor (C := C) U).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).obj V ⟶ ℱ.obj V :=
  let hImage : U.isOpenEmbedding.functor.obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let hValue :
      (TopCat.Presheaf.ExtensionByInitial.presheaf U ℱ).obj
          (op (U.isOpenEmbedding.functor.obj (unop V))) =
        ℱ.obj (op (preimageOpen U (U.isOpenEmbedding.functor.obj (unop V)))) := by
    classical
    change (if U.isOpenEmbedding.functor.obj (unop V) ≤ U then
      ℱ.obj (op (preimageOpen U (U.isOpenEmbedding.functor.obj (unop V)))) else ⊥_ C) = _
    rw [if_pos hImage]
  let hObj := hValue.trans
    (congrArg ℱ.obj
      (congrArg op (Opens.map_functor_eq (unop V))))
  eqToHom hObj

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem restrictionIsoInvApp_naturality (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    ((restrictionFunctor (C := C) U).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i ≫
        restrictionIsoInvApp U ℱ W =
      restrictionIsoInvApp U ℱ V ≫ ℱ.map i := by
  haveI : IsIso (restrictionUnitApp U ℱ V) := by
    dsimp only [restrictionUnitApp]
    infer_instance
  apply (cancel_epi (restrictionUnitApp U ℱ V)).1
  rw [← Category.assoc, ← restrictionUnitApp_naturality]
  simp only [restrictionUnitApp, restrictionIsoInvApp, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp]

noncomputable def restrictionIsoInv (U : Opens X) (ℱ : (space U).Presheaf C) :
    (restrictionFunctor (C := C) U).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) ⟶ ℱ where
  app := restrictionIsoInvApp U ℱ
  naturality := fun _ _ i => restrictionIsoInvApp_naturality U ℱ i

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
theorem restrictionIsoInv_comp_unit (U : Opens X) (ℱ : (space U).Presheaf C) :
    restrictionIsoInv U ℱ ≫ restrictionUnit U ℱ = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  change restrictionIsoInvApp U ℱ V ≫ restrictionUnitApp U ℱ V = 𝟙 _
  simp only [restrictionIsoInvApp, restrictionUnitApp, eqToHom_trans,
    eqToHom_refl]

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
theorem restrictionUnit_comp_isoInv (U : Opens X) (ℱ : (space U).Presheaf C) :
    restrictionUnit U ℱ ≫ restrictionIsoInv U ℱ = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  change restrictionUnitApp U ℱ V ≫ restrictionIsoInvApp U ℱ V = 𝟙 _
  simp only [restrictionIsoInvApp, restrictionUnitApp, eqToHom_trans,
    eqToHom_refl]

noncomputable def presheafRestrictIso (U : Opens X) (ℱ : (space U).Presheaf C) :
    U.isOpenEmbedding.functor.op ⋙ (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ≅
      ℱ where
  hom := restrictionIsoInv U ℱ
  inv := restrictionUnit U ℱ
  hom_inv_id := restrictionIsoInv_comp_unit U ℱ
  inv_hom_id := restrictionUnit_comp_isoInv U ℱ

/-- The explicit inverse of the sheaf unit, `j⁻¹ j! ℱ ≅ ℱ`: sheaf pullback along the open
inclusion is restriction along the image functor, restriction commutes with sheafification
(the image functor of an open embedding is continuous and cocontinuous), restriction of
`jₚ! ℱ` recovers `ℱ`, and the sheafification of a sheaf is the sheaf itself. -/
noncomputable def pullbackObjIso (U : Opens X) (ℱ : (space U).Sheaf C) :
    (U.isOpenEmbedding.sheafPullback C).obj
        ((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ) ≅ ℱ :=
  -- Local instance justification (defeq pin): use the continuity witness for the exact
  -- image-open functor occurring in mathlib's `sheafPullback` construction.
  haveI := U.isOpenEmbedding.functor_isContinuous
  -- Local instance justification (defeq pin): use the same image-open functor in the
  -- sheafification comparison, with cocontinuity supplied by its open-map adjunction.
  haveI : U.isOpenEmbedding.functor.IsCocontinuous
      (Opens.grothendieckTopology (space U)) (Opens.grothendieckTopology X) :=
    (U.isOpenEmbedding.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving _ _).mpr
      (coverPreserving_opens_map (inclusion U))
  ((U.isOpenEmbedding.functor.pushforwardContinuousSheafificationCompatibility C
        (Opens.grothendieckTopology (space U)) (Opens.grothendieckTopology X)).app
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf)).symm ≪≫
    (presheafToSheaf _ C).mapIso (presheafRestrictIso U ℱ.presheaf) ≪≫
    (sheafificationIso ℱ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical unit followed by the explicit inverse is the identity. -/
theorem unit_app_comp_pullbackObjIso_hom (U : Opens X) (ℱ : (space U).Sheaf C) :
    (adjunction (C := C) U).unit.app ℱ ≫ (pullbackObjIso U ℱ).hom = 𝟙 ℱ := by
  letI := U.isOpenEmbedding.functor_isContinuous
  letI : U.isOpenEmbedding.functor.IsCocontinuous
      (Opens.grothendieckTopology (space U)) (Opens.grothendieckTopology X) :=
    (U.isOpenEmbedding.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving _ _).mpr
      (coverPreserving_opens_map (inclusion U))
  let P := (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ.presheaf
  let J := Opens.grothendieckTopology (space U)
  let K := Opens.grothendieckTopology X
  let e := U.isOpenEmbedding.functor.pushforwardContinuousSheafificationCompatibility C J K
  have hu : ((adjunction (C := C) U).unit.app ℱ).hom =
      restrictionUnit U ℱ.presheaf ≫
        Functor.whiskerLeft U.isOpenEmbedding.functor.op (toSheafify K P) := by
    rw [← (adjunction (C := C) U).homEquiv_id, adjunction_homEquiv]
    change (𝟙 _ ≫ restrictionTo U (toSheafify K P ≫ 𝟙 _) ≫ 𝟙 _) = _
    simp only [restrictionTo, Category.comp_id, Category.id_comp]
    rfl
  have he : Functor.whiskerLeft U.isOpenEmbedding.functor.op (toSheafify K P) ≫
      (e.inv.app P).hom = toSheafify J (U.isOpenEmbedding.functor.op ⋙ P) := by
    apply (cancel_mono (e.hom.app P).hom).1
    have hi : (e.inv.app P).hom ≫ (e.hom.app P).hom = 𝟙 _ :=
      congrArg (fun f => f.hom) (e.app P).inv_hom_id
    simp only [Category.assoc, hi]
    erw [Category.comp_id]
    exact (U.isOpenEmbedding.functor.toSheafify_pullbackSheafificationCompatibility
      C J K P).symm
  apply (cancel_mono (sheafificationIso ℱ).hom).1
  change ((adjunction (C := C) U).unit.app ℱ ≫
      (e.inv.app P ≫ (presheafToSheaf J C).map (restrictionIsoInv U ℱ.presheaf) ≫
        (sheafificationIso ℱ).inv)) ≫ (sheafificationIso ℱ).hom =
      𝟙 ℱ ≫ (sheafificationIso ℱ).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  apply (sheafToPresheaf J C).map_injective
  change ((adjunction (C := C) U).unit.app ℱ).hom ≫ (e.inv.app P).hom ≫
      sheafifyMap J (restrictionIsoInv U ℱ.presheaf) = toSheafify J ℱ.presheaf
  calc
    _ = restrictionUnit U ℱ.presheaf ≫
        (Functor.whiskerLeft U.isOpenEmbedding.functor.op (toSheafify K P) ≫
          (e.inv.app P).hom) ≫ sheafifyMap J (restrictionIsoInv U ℱ.presheaf) := by
      rw [hu]
      simp only [Category.assoc]
    _ = restrictionUnit U ℱ.presheaf ≫
        toSheafify J (U.isOpenEmbedding.functor.op ⋙ P) ≫
          sheafifyMap J (restrictionIsoInv U ℱ.presheaf) := by rw [he]
    _ = toSheafify J ℱ.presheaf := by
      erw [← toSheafify_naturality]
      rw [← Category.assoc, restrictionUnit_comp_isoInv, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse followed by the canonical unit is the identity. -/
theorem pullbackObjIso_hom_comp_unit_app (U : Opens X) (ℱ : (space U).Sheaf C) :
    (pullbackObjIso U ℱ).hom ≫ (adjunction (C := C) U).unit.app ℱ = 𝟙 _ := by
  apply (cancel_mono (pullbackObjIso U ℱ).hom).1
  rw [Category.assoc, unit_app_comp_pullbackObjIso_hom, Category.comp_id,
    Category.id_comp]

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
/-- The unit component `ℱ ≅ j⁻¹ j! ℱ` of the sheaf adjunction, with explicit inverse. -/
noncomputable def unitIso (U : Opens X) (ℱ : (space U).Sheaf C) :
    ℱ ≅ (U.isOpenEmbedding.sheafPullback C).obj
      ((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ) where
  hom := (adjunction (C := C) U).unit.app ℱ
  inv := (pullbackObjIso U ℱ).hom
  hom_inv_id := unit_app_comp_pullbackObjIso_hom U ℱ
  inv_hom_id := pullbackObjIso_hom_comp_unit_app U ℱ

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
/-- The unit of the canonical sheaf extension-by-initial adjunction is an isomorphism. -/
instance unit_isIso (U : Opens X) :
    IsIso (adjunction (C := C) U).unit :=
  have (ℱ : (space U).Sheaf C) : IsIso ((adjunction (C := C) U).unit.app ℱ) :=
    (unitIso U ℱ).isIso_hom
  NatIso.isIso_of_isIso_app _

/- The full-faithfulness facade below only needs the ordinary sheaf adjunction and direct-image
maps.  In particular, it must not inherit the stronger hypotheses used by `pullbackObjIso`, whose
comparison with the abstract pullback goes through pointwise Kan extensions. -/

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def toPushforwardApp (U : Opens X) (𝒢 : (space U).Sheaf C)
    (V : (Opens X)ᵒᵖ) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).obj V ⟶
      ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf.obj V := by
  classical
  by_cases hV : unop V ≤ U
  · exact eqToHom (by
      change (if unop V ≤ U then
        𝒢.presheaf.obj (op (preimageOpen U (unop V))) else ⊥_ C) =
        𝒢.presheaf.obj (op ((Opens.map (inclusion U)).obj (unop V)))
      rw [if_pos hV])
  · exact eqToHom (by
      change (if unop V ≤ U then
        𝒢.presheaf.obj (op (preimageOpen U (unop V))) else ⊥_ C) = _
      rw [if_neg hV]) ≫ initial.to _

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem toPushforwardApp_naturality (U : Opens X) (𝒢 : (space U).Sheaf C)
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf).map i ≫
        toPushforwardApp U 𝒢 W =
      toPushforwardApp U 𝒢 V ≫
        ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf.map i := by
  classical
  by_cases hV : unop V ≤ U
  · have hW : unop W ≤ U := i.unop.le.trans hV
    change (TopCat.Presheaf.ExtensionByInitial.presheaf U 𝒢.presheaf).map i ≫
      toPushforwardApp U 𝒢 W = toPushforwardApp U 𝒢 V ≫ _
    rw [TopCat.Presheaf.ExtensionByInitial.presheaf_map_eq_of_le U 𝒢.presheaf i hV]
    simp only [toPushforwardApp, dif_pos hV, dif_pos hW]
    change (eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U 𝒢.presheaf hV) ≫
        𝒢.presheaf.map ((Opens.map (inclusion U)).map i.unop).op ≫
          eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U 𝒢.presheaf hW).symm) ≫
        eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U 𝒢.presheaf hW) =
      eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U 𝒢.presheaf hV) ≫
        𝒢.presheaf.map ((Opens.map (inclusion U)).map i.unop).op
    simp
  · apply (cancel_epi (eqToHom
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U 𝒢.presheaf hV).symm)).1
    exact initial.hom_ext _ _

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def toPushforward (U : Opens X) (𝒢 : (space U).Sheaf C) :
    (TopCat.Sheaf.ExtensionByInitial.functor U).obj 𝒢 ⟶
      (TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢 :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) C).homEquiv
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢.presheaf)
      ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢)).symm
    { app := toPushforwardApp U 𝒢
      naturality := fun _ _ i => toPushforwardApp_naturality U 𝒢 i }

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionHomApp (U : Opens X) (𝒢 : (space U).Sheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ((U.isOpenEmbedding.functor.op ⋙
      ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf).obj V) ⟶
      𝒢.presheaf.obj V := by
  exact eqToHom (by
    change 𝒢.presheaf.obj
        (op ((Opens.map (inclusion U)).obj
          (U.isOpenEmbedding.functor.obj (unop V)))) =
      𝒢.presheaf.obj (op (unop V))
    rw [Opens.map_functor_eq])

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionInvApp (U : Opens X) (𝒢 : (space U).Sheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    𝒢.presheaf.obj V ⟶
      ((U.isOpenEmbedding.functor.op ⋙
        ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf).obj V) := by
  exact eqToHom (by
    change 𝒢.presheaf.obj (op (unop V)) =
      𝒢.presheaf.obj
        (op ((Opens.map (inclusion U)).obj
          (U.isOpenEmbedding.functor.obj (unop V))))
    rw [Opens.map_functor_eq])

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem pushforwardRestrictionHomApp_naturality (U : Opens X) (𝒢 : (space U).Sheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    (((U.isOpenEmbedding.functor.op ⋙
      ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf).map i ≫
        pushforwardRestrictionHomApp U 𝒢 W =
      pushforwardRestrictionHomApp U 𝒢 V ≫ 𝒢.presheaf.map i)) := by
  change 𝒢.presheaf.map
      ((Opens.map (inclusion U)).map (U.isOpenEmbedding.functor.map i.unop)).op ≫
        eqToHom _ = eqToHom _ ≫ 𝒢.presheaf.map i
  rw [← eqToHom_map 𝒢.presheaf (congrArg op (Opens.map_functor_eq (unop W))),
    ← eqToHom_map 𝒢.presheaf (congrArg op (Opens.map_functor_eq (unop V))),
    ← Functor.map_comp, ← Functor.map_comp]
  apply Functor.congr_map
  exact Subsingleton.elim _ _

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem pushforwardRestrictionInvApp_naturality (U : Opens X) (𝒢 : (space U).Sheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    (𝒢.presheaf.map i ≫ pushforwardRestrictionInvApp U 𝒢 W =
      pushforwardRestrictionInvApp U 𝒢 V ≫
        ((U.isOpenEmbedding.functor.op ⋙
          ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf).map i)) := by
  haveI : IsIso (pushforwardRestrictionHomApp U 𝒢 W) := by
    dsimp only [pushforwardRestrictionHomApp]
    infer_instance
  apply (cancel_mono (pushforwardRestrictionHomApp U 𝒢 W)).1
  simp only [Category.assoc]
  rw [pushforwardRestrictionHomApp_naturality]
  simp only [pushforwardRestrictionHomApp, pushforwardRestrictionInvApp,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp]

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionPresheafHom (U : Opens X) (𝒢 : (space U).Sheaf C) :
    U.isOpenEmbedding.functor.op ⋙
        ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf ⟶ 𝒢.presheaf where
  app := pushforwardRestrictionHomApp U 𝒢
  naturality := fun _ _ i => pushforwardRestrictionHomApp_naturality U 𝒢 i

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionPresheafInv (U : Opens X) (𝒢 : (space U).Sheaf C) :
    𝒢.presheaf ⟶ U.isOpenEmbedding.functor.op ⋙
      ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf where
  app := pushforwardRestrictionInvApp U 𝒢
  naturality := fun _ _ i => pushforwardRestrictionInvApp_naturality U 𝒢 i

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem pushforwardRestrictionPresheafHomInv (U : Opens X) (𝒢 : (space U).Sheaf C) :
    pushforwardRestrictionPresheafHom U 𝒢 ≫ pushforwardRestrictionPresheafInv U 𝒢 = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  change pushforwardRestrictionHomApp U 𝒢 V ≫ pushforwardRestrictionInvApp U 𝒢 V = 𝟙 _
  simp only [pushforwardRestrictionHomApp, pushforwardRestrictionInvApp,
    eqToHom_trans, eqToHom_refl]

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
set_option backward.isDefEq.respectTransparency false in
theorem pushforwardRestrictionPresheafInvHom (U : Opens X) (𝒢 : (space U).Sheaf C) :
    pushforwardRestrictionPresheafInv U 𝒢 ≫ pushforwardRestrictionPresheafHom U 𝒢 = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  change pushforwardRestrictionInvApp U 𝒢 V ≫ pushforwardRestrictionHomApp U 𝒢 V = 𝟙 _
  simp only [pushforwardRestrictionInvApp, pushforwardRestrictionHomApp,
    eqToHom_trans, eqToHom_refl]

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionPresheafIso (U : Opens X) (𝒢 : (space U).Sheaf C) :
    U.isOpenEmbedding.functor.op ⋙
        ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢).presheaf ≅ 𝒢.presheaf where
  hom := pushforwardRestrictionPresheafHom U 𝒢
  inv := pushforwardRestrictionPresheafInv U 𝒢
  hom_inv_id := pushforwardRestrictionPresheafHomInv U 𝒢
  inv_hom_id := pushforwardRestrictionPresheafInvHom U 𝒢

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
noncomputable def pushforwardRestrictionIso (U : Opens X) (𝒢 : (space U).Sheaf C) :
    (U.isOpenEmbedding.sheafPullback C).obj
        ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢) ≅ 𝒢 := by
  apply (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (space U)) C).preimageIso
  exact pushforwardRestrictionPresheafIso U 𝒢

omit [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  FC CC [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory.{w} C FC] in
/-- Sheaf extension by an initial object is fully faithful; a morphism `j! ℱ ⟶ j! 𝒢` is
transposed along the adjunction and composed with the explicit inverse unit. -/
noncomputable def fullyFaithful (U : Opens X) :
    (TopCat.Sheaf.ExtensionByInitial.functor (C := C) U).FullyFaithful where
  preimage {_ 𝒢} f :=
    homEquiv U _ ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢)
        (f ≫ toPushforward U 𝒢) ≫ (pushforwardRestrictionIso U 𝒢).hom
  map_preimage := sorry
  preimage_map := sorry

/-- The preimage of a morphism is obtained by composing with the canonical map to direct image,
then restricting the direct image back to the open subspace. -/
@[simp] theorem fullyFaithful_preimage (U : Opens X) {ℱ 𝒢 : (space U).Sheaf C}
    (f : (TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ ⟶
      (TopCat.Sheaf.ExtensionByInitial.functor U).obj 𝒢) :
    (fullyFaithful U).preimage f =
      homEquiv U ℱ ((TopCat.Sheaf.pushforward C (inclusion U)).obj 𝒢)
          (f ≫ toPushforward U 𝒢) ≫ (pushforwardRestrictionIso U 𝒢).hom := rfl

/-- At a point of the open subspace, the unit of any such adjunction induces a stalk
isomorphism. -/
theorem stalkIso_of_mem_of_adj (U : Opens X) (ℱ : (space U).Sheaf C)
    (adj : TopCat.Sheaf.ExtensionByInitial.functor U ⊣
      TopCat.Sheaf.pullback C (inclusion U)) (x : space U) :
    IsIso
      ((TopCat.Presheaf.stalkFunctor C x).map
          ((TopCat.Sheaf.forget C (space U)).map (adj.unit.app ℱ)) ≫
        (TopCat.Sheaf.stalkPullbackIso (inclusion U)
          ((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ) x).inv) := by
  letI := (fullyFaithful (C := C) U).full
  letI := (fullyFaithful (C := C) U).faithful
  haveI : IsIso (adj.unit.app ℱ) := by infer_instance
  infer_instance

/-- At a point of the open subspace, the canonical unit induces a stalk isomorphism. -/
theorem stalkIso_of_mem (U : Opens X) (ℱ : (space U).Sheaf C) (x : space U) :
    IsIso
      ((TopCat.Presheaf.stalkFunctor C x).map
          ((TopCat.Sheaf.forget C (space U)).map
            ((pullbackAdjunction (C := C) U).unit.app ℱ)) ≫
        (TopCat.Sheaf.stalkPullbackIso (inclusion U)
          ((TopCat.Sheaf.ExtensionByInitial.functor U).obj ℱ) x).inv) := by
  exact stalkIso_of_mem_of_adj U ℱ (pullbackAdjunction (C := C) U) x

/-- A sheaf is in the essential image of extension by an initial object exactly when every stalk
outside the open subspace is initial. -/
theorem essImage_iff (U : Opens X) (𝒢 : X.Sheaf C) :
    (TopCat.Sheaf.ExtensionByInitial.functor U).essImage 𝒢 ↔
      ∀ x : X, x ∉ (U : Set X) → IsIso (initial.to (𝒢.presheaf.stalk x)) := sorry

end TopCat.Sheaf.ExtensionByInitial.Properties

namespace TopCat.Sheaf.ExtensionByInitial.Type

variable {X : TopCat.{w}}

/-- A `Type`-valued sheaf lies in the essential image exactly when its stalks outside the open
subspace are empty. -/
theorem essImage_iff (U : Opens X) (𝒢 : X.Sheaf (Type w)) :
    (TopCat.Sheaf.ExtensionByInitial.functor U).essImage 𝒢 ↔
      ∀ x : X, x ∉ (U : Set X) → IsEmpty (𝒢.presheaf.stalk x) := by
  rw [Properties.essImage_iff]
  constructor
  · intro h x hx
    letI := h x hx
    exact (Types.initial_iff_empty _).mp
      ⟨initialIsInitial.ofIso (asIso (initial.to (𝒢.presheaf.stalk x)))⟩
  · intro h x hx
    obtain ⟨hi⟩ := (Types.initial_iff_empty _).mpr (h x hx)
    exact isIso_of_isInitial initialIsInitial hi _

/-- Extension by the empty type from a proper open subspace does not preserve terminal
objects. -/
theorem not_preservesTerminal_of_ne_top (U : Opens X) (hU : U ≠ ⊤) :
    ¬ PreservesLimit (Functor.empty.{0} ((space U).Sheaf (Type w)))
      (TopCat.Sheaf.ExtensionByInitial.functor U :
        (space U).Sheaf (Type w) ⥤ X.Sheaf (Type w)) := by
  classical
  intro h
  letI := h
  obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (U : Set X) := by
    by_contra! h
    apply hU
    apply top_unique
    intro x _
    exact h x
  let T := ⊤_ ((space U).Sheaf (Type w))
  let E := TopCat.Sheaf.ExtensionByInitial.functor (C := Type w) U
  let Q := (E.obj T).presheaf
  have ht : IsTerminal (E.obj T) := terminalIsTerminal.isTerminalObj E T
  have ht' : IsTerminal (Q.obj (op ⊤)) :=
    (ht.isTerminalObj (sheafToPresheaf (Opens.grothendieckTopology X) (Type w)) _).isTerminalObj
      ((CategoryTheory.evaluation _ (Type w)).obj (op (⊤ : Opens X))) _
  letI := Properties.stalk_isInitial_of_not_mem U T x hx
  letI : IsEmpty (Q.stalk x) := (Types.initial_iff_empty _).mp
    ⟨initialIsInitial.ofIso (asIso (initial.to (Q.stalk x)))⟩
  exact isEmptyElim (Q.germ ⊤ x (by trivial) ((ht'.from PUnit) PUnit.unit))

/-- Extension by the empty type from a proper open subspace is not left exact. -/
theorem not_leftExact_of_ne_top (U : Opens X) (hU : U ≠ ⊤) :
    ¬ leftExactFunctor ((space U).Sheaf (Type w)) (X.Sheaf (Type w))
      (TopCat.Sheaf.ExtensionByInitial.functor U :
        (space U).Sheaf (Type w) ⥤ X.Sheaf (Type w)) := by
  intro h
  letI : PreservesFiniteLimits (TopCat.Sheaf.ExtensionByInitial.functor
      (C := Type w) U) := h
  exact not_preservesTerminal_of_ne_top U hU inferInstance

end TopCat.Sheaf.ExtensionByInitial.Type

namespace TopCat.Sheaf.ExtensionByInitial.AddCommGrp

variable {X : TopCat.{w}}

/-- An `AddCommGrp`-valued sheaf lies in the essential image exactly when its stalks outside the
open subspace are zero. -/
theorem essImage_iff (U : Opens X) (𝒢 : X.Sheaf AddCommGrpCat.{w}) :
    (TopCat.Sheaf.ExtensionByInitial.functor U).essImage 𝒢 ↔
      ∀ x : X, x ∉ (U : Set X) → IsZero (𝒢.presheaf.stalk x) := by
  rw [Properties.essImage_iff]
  constructor
  · intro h x hx
    letI := h x hx
    exact (isZero_zero AddCommGrpCat.{w}).of_iso
      ((asIso (initial.to (𝒢.presheaf.stalk x))).symm ≪≫
        HasZeroObject.zeroIsoInitial.symm)
  · intro h x hx
    exact isIso_of_isInitial initialIsInitial (h x hx).isInitial _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of presheaf extension is evaluation on the subspace, or a zero functor. -/
private theorem presheafExtension_preservesFiniteLimits (U : Opens X) :
    PreservesFiniteLimits
      (TopCat.Presheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{w}) U) := by
  classical
  let F := TopCat.Presheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{w}) U
  apply preservesFiniteLimits_of_evaluation F
  intro V
  by_cases hV : V.unop ≤ U
  · let e : F ⋙ (CategoryTheory.evaluation _ _).obj V ≅
        (CategoryTheory.evaluation _ _).obj (op (preimageOpen U V.unop)) := by
      refine NatIso.ofComponents (fun M ↦
        eqToIso (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U M hV)) ?_
      intro M N f
      change TopCat.Presheaf.ExtensionByInitial.homApp U f V ≫
        eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U N hV) =
          eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U M hV) ≫
            f.app (op (preimageOpen U V.unop))
      rw [TopCat.Presheaf.ExtensionByInitial.homApp, dif_pos hV]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    haveI : PreservesFiniteLimits
        ((CategoryTheory.evaluation _ AddCommGrpCat.{w}).obj
          (op (preimageOpen U V.unop))) := ⟨fun J _ _ ↦ inferInstance⟩
    exact preservesFiniteLimits_of_natIso e.symm
  · have hz : IsZero (F ⋙ (CategoryTheory.evaluation _ _).obj V) :=
      Functor.isZero _ (fun M ↦ (isZero_zero AddCommGrpCat.{w}).of_iso
        (eqToIso (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U M hV) ≪≫
          HasZeroObject.zeroIsoInitial.symm))
    exact ⟨fun J _ _ ↦ Functor.preservesLimitsOfShape_of_isZero _ hz J⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero for additive sheaves is exact. -/
theorem exact (U : Opens X) :
    exactFunctor ((space U).Sheaf AddCommGrpCat.{w}) (X.Sheaf AddCommGrpCat.{w})
      (TopCat.Sheaf.ExtensionByInitial.functor U :
        (space U).Sheaf AddCommGrpCat.{w} ⥤ X.Sheaf AddCommGrpCat.{w}) := by
  constructor
  · haveI : PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{w} (space U)) := by
      change PreservesFiniteLimits (sheafToPresheaf _ AddCommGrpCat.{w})
      infer_instance
    haveI := presheafExtension_preservesFiniteLimits U
    change PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{w} (space U) ⋙
      TopCat.Presheaf.ExtensionByInitial.functor U ⋙
        presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    haveI : PreservesFiniteLimits
        (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :=
      preservesFiniteLimits_of_natIso
        (plusPlusSheafIsoPresheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    haveI : PreservesFiniteLimits (TopCat.Presheaf.ExtensionByInitial.functor U ⋙
        presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  · haveI : PreservesColimitsOfSize.{0, 0}
        (TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{w}) U) :=
      (Properties.adjunction (C := AddCommGrpCat.{w}) U).leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits _

end TopCat.Sheaf.ExtensionByInitial.AddCommGrp

end Sheaf

namespace TopCat.Sheaf.ExtensionByInitial.OpenEmbedding

variable {X U : TopCat.{w}} {j : U ⟶ X}

section Construction

variable {C : Type u} [Category.{v} C] [HasInitial C]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The lower-shriek functor along an open embedding: transport to its image and then extend by
the initial object from that open subspace. -/
noncomputable def functor (hj : Topology.IsOpenEmbedding j) :
    U.Sheaf C ⥤ X.Sheaf C :=
  TopCat.Sheaf.pushforward C (TopCat.isoOfHomeo hj.1.toHomeomorph).hom ⋙
    TopCat.Sheaf.ExtensionByInitial.functor ⟨Set.range j, hj.isOpen_range⟩

/-- The open-embedding lower-shriek functor is transport to the image followed by the canonical
open-subspace extension functor. -/
theorem functor_def (hj : Topology.IsOpenEmbedding j) :
    functor (C := C) hj =
      TopCat.Sheaf.pushforward C (TopCat.isoOfHomeo hj.1.toHomeomorph).hom ⋙
        TopCat.Sheaf.ExtensionByInitial.functor ⟨Set.range j, hj.isOpen_range⟩ := rfl

end Construction

section Properties

variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C] [HasLimits C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

set_option backward.isDefEq.respectTransparency false in
/-- Naive pullback along an open embedding factors through its open image and inverse
transport along the homeomorphism onto that image. -/
theorem sheafPullback_factorization (hj : Topology.IsOpenEmbedding j) :
    hj.sheafPullback C =
      (⟨Set.range j, hj.isOpen_range⟩ : Opens X).isOpenEmbedding.sheafPullback C ⋙
        TopCat.Sheaf.pushforward C (TopCat.isoOfHomeo hj.1.toHomeomorph).inv := by
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  have hF : hj.functor = (Opens.map e.inv) ⋙ V.isOpenEmbedding.functor := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro W
      apply SetLike.coe_injective
      change j '' (W : Set U) = Subtype.val '' (e.inv ⁻¹' (W : Set U))
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨e.hom z, ?_, rfl⟩
        change e.inv (e.hom z) ∈ W
        have hi : e.inv (e.hom z) = z :=
          congrArg (fun f : U ⟶ U => f z) e.hom_inv_id
        rwa [hi]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨e.inv z, hz, ?_⟩
        exact congrArg (fun z : space V => inclusion V z)
          (congrArg (fun f : space V ⟶ space V => f z) e.inv_hom_id)
    · subsingleton
  letI := hj.functor_isContinuous
  letI := V.isOpenEmbedding.functor_isContinuous
  letI := Functor.isContinuous_comp (Opens.map e.inv) V.isOpenEmbedding.functor
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology (space V))
    (Opens.grothendieckTopology X)
  change hj.functor.sheafPushforwardContinuous C _ _ =
    ((Opens.map e.inv) ⋙ V.isOpenEmbedding.functor).sheafPushforwardContinuous C _ _
  congr 1

/-- Pullback through the open image and inverse transport is naturally isomorphic to pullback
along the open embedding. -/
noncomputable def pullbackFactorizationIso (hj : Topology.IsOpenEmbedding j) :
    TopCat.Sheaf.pullback C (inclusion (⟨Set.range j, hj.isOpen_range⟩ : Opens X)) ⋙
        TopCat.Sheaf.pushforward C (TopCat.isoOfHomeo hj.1.toHomeomorph).inv ≅
      TopCat.Sheaf.pullback C j :=
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  Functor.isoWhiskerRight (V.isOpenEmbedding.sheafPullbackIso C)
      (TopCat.Sheaf.pushforward C e.inv) ≪≫
    (eqToIso (sheafPullback_factorization (C := C) hj)).symm ≪≫
    (hj.sheafPullbackIso C).symm

/-- Extension by an initial object along an open embedding is left adjoint to sheaf pullback. -/
noncomputable def adjunction (hj : Topology.IsOpenEmbedding j) :
    functor (C := C) hj ⊣ TopCat.Sheaf.pullback C j :=
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  ((TopCat.Sheaf.pushforwardEquivalence (C := C) e.hom).toAdjunction.comp
    (TopCat.Sheaf.ExtensionByInitial.Properties.pullbackAdjunction (C := C) V)).ofNatIsoRight
      (Functor.isoWhiskerLeft (TopCat.Sheaf.pullback C (inclusion V))
          (eqToIso (congrArg (TopCat.Sheaf.pushforward C) (IsIso.Iso.inv_hom e))) ≪≫
        pullbackFactorizationIso (C := C) hj)

/-- The unit of extension by an initial object induces the comparison from a sheaf stalk to
its extended stalk at the image point. -/
noncomputable def stalkComparison (hj : Topology.IsOpenEmbedding j) (F : U.Sheaf C) (x : U) :
    F.presheaf.stalk x ⟶ ((functor (C := C) hj).obj F).presheaf.stalk (j x) :=
  (TopCat.Presheaf.stalkFunctor C x).map
      ((TopCat.Sheaf.forget C U).map ((adjunction (C := C) hj).unit.app F)) ≫
    (TopCat.Sheaf.stalkPullbackIso j ((functor (C := C) hj).obj F) x).inv

/-- The unit-induced stalk comparison for extension along an open embedding is invertible. -/
instance stalkComparison_isIso (hj : Topology.IsOpenEmbedding j) (F : U.Sheaf C) (x : U) :
    IsIso (stalkComparison hj F x) := by
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  letI := (Properties.fullyFaithful (C := C) V).full
  letI := (Properties.fullyFaithful (C := C) V).faithful
  haveI : (functor (C := C) hj).Full :=
    inferInstanceAs (TopCat.Sheaf.pushforward C e.hom ⋙
      TopCat.Sheaf.ExtensionByInitial.functor V).Full
  haveI : (functor (C := C) hj).Faithful :=
    inferInstanceAs (TopCat.Sheaf.pushforward C e.hom ⋙
      TopCat.Sheaf.ExtensionByInitial.functor V).Faithful
  haveI : IsIso ((adjunction (C := C) hj).unit.app F) := by infer_instance
  exact (((TopCat.Sheaf.forget C U ⋙ TopCat.Presheaf.stalkFunctor C x).mapIso
    (asIso ((adjunction (C := C) hj).unit.app F))) ≪≫
      (TopCat.Sheaf.stalkPullbackIso j ((functor (C := C) hj).obj F) x).symm).isIso_hom

end Properties

set_option backward.isDefEq.respectTransparency false in
/-- Extension by the empty set along an open embedding has empty stalks outside its range. -/
theorem stalk_isEmpty_of_not_mem_range
    [HasWeakSheafify (Opens.grothendieckTopology X) (Type w)]
    (hj : Topology.IsOpenEmbedding j) (F : U.Sheaf (Type w)) (x : X)
    (hx : x ∉ Set.range j) :
    IsEmpty (((functor (C := Type w) hj).obj F).presheaf.stalk x) := by
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  let G := (TopCat.Sheaf.pushforward (Type w) e.hom).obj F
  change IsEmpty (((TopCat.Sheaf.ExtensionByInitial.functor V).obj G).presheaf.stalk x)
  letI : IsIso (initial.to
      (((TopCat.Sheaf.ExtensionByInitial.functor V).obj G).presheaf.stalk x)) :=
    Properties.stalk_isInitial_of_not_mem V G x hx
  exact (Types.initial_iff_empty _).mp
    ⟨initialIsInitial.ofIso (asIso (initial.to
      (((TopCat.Sheaf.ExtensionByInitial.functor V).obj G).presheaf.stalk x)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero along an open embedding has zero stalks outside its range. -/
theorem stalk_isZero_of_not_mem_range
    [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    (hj : Topology.IsOpenEmbedding j) (F : U.Sheaf AddCommGrpCat.{w}) (x : X)
    (hx : x ∉ Set.range j) :
    IsZero (((functor (C := AddCommGrpCat.{w}) hj).obj F).presheaf.stalk x) := by
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  let G := (TopCat.Sheaf.pushforward AddCommGrpCat.{w} e.hom).obj F
  letI : IsIso (initial.to
      (((TopCat.Sheaf.ExtensionByInitial.functor V).obj G).presheaf.stalk x)) :=
    Properties.stalk_isInitial_of_not_mem V G x hx
  exact (isZero_zero AddCommGrpCat.{w}).of_iso
    ((asIso (initial.to
      (((TopCat.Sheaf.ExtensionByInitial.functor V).obj G).presheaf.stalk x))).symm ≪≫
        HasZeroObject.zeroIsoInitial.symm)

/-- Lower shriek along an open embedding is exact on sheaves of abelian groups. -/
@[stacks 01AK "open-immersion lower-shriek exactness"]
theorem exact
    [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    (hj : Topology.IsOpenEmbedding j) :
    exactFunctor (U.Sheaf AddCommGrpCat.{w}) (X.Sheaf AddCommGrpCat.{w})
      (functor (C := AddCommGrpCat.{w}) hj) := by
  let V : Opens X := ⟨Set.range j, hj.isOpen_range⟩
  let e : U ≅ space V := TopCat.isoOfHomeo hj.1.toHomeomorph
  haveI : PreservesFiniteLimits
      (TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{w}) V) :=
    (AddCommGrp.exact V).1
  haveI : PreservesFiniteColimits
      (TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{w}) V) :=
    (AddCommGrp.exact V).2
  change PreservesFiniteLimits (TopCat.Sheaf.pushforward AddCommGrpCat.{w} e.hom ⋙
      TopCat.Sheaf.ExtensionByInitial.functor V) ∧
    PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{w} e.hom ⋙
      TopCat.Sheaf.ExtensionByInitial.functor V)
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

end TopCat.Sheaf.ExtensionByInitial.OpenEmbedding

end

end
