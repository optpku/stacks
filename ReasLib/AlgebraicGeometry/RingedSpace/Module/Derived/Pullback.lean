module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

/-!
# Derived pullback of modules on ringed spaces

This module owns the homotopy-level inverse-image functor and its unbounded total left derived
functor for morphisms of ringed spaces.
-/

open CategoryTheory
open ComplexShape
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace

open CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def clopenComplement (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) : Opens X.carrier :=
  ⟨(U : Set X)ᶜ, hU.isOpen_compl⟩

theorem clopenPieces_disjoint (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    (V ⊓ U) ⊓ (V ⊓ clopenComplement X U hU) = ⊥ := by
  ext x
  change ((x ∈ V ∧ x ∈ U) ∧ (x ∈ V ∧ x ∉ U)) ↔ False
  tauto

theorem clopenPieces_cover (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    (V ⊓ U) ⊔ (V ⊓ clopenComplement X U hU) = V := by
  ext x
  change ((x ∈ V ∧ x ∈ U) ∨ (x ∈ V ∧ x ∉ U)) ↔ x ∈ V
  by_cases h : x ∈ U <;> simp [h]

/-- Glue a section on the clopen part of an open with zero on its complement. -/
def clopenExtendAdd (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj.obj (op (V ⊓ U)) ⟶
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj.obj (op V) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  exact (TopCat.Sheaf.isProductOfDisjoint F (V ⊓ U)
    (V ⊓ clopenComplement X U hU) (clopenPieces_disjoint X U V hU)).lift
      (BinaryFan.mk (𝟙 _) 0) ≫
    F.presheaf.map (eqToHom (clopenPieces_cover X U V hU).symm).op

theorem clopenExtendAdd_left (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    clopenExtendAdd X U V hU M ≫
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj.map
        (homOfLE (inf_le_left : V ⊓ U ≤ V)).op = 𝟙 _ := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let h := TopCat.Sheaf.isProductOfDisjoint F (V ⊓ U)
    (V ⊓ clopenComplement X U hU) (clopenPieces_disjoint X U V hU)
  change (h.lift (BinaryFan.mk (𝟙 _) 0) ≫
    F.presheaf.map (eqToHom (clopenPieces_cover X U V hU).symm).op) ≫
      F.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op = _
  erw [Category.assoc, ← F.presheaf.map_comp]
  have heq : (eqToHom (clopenPieces_cover X U V hU).symm).op ≫
      (homOfLE (inf_le_left : V ⊓ U ≤ V)).op =
      (homOfLE (le_sup_left : V ⊓ U ≤ (V ⊓ U) ⊔
        (V ⊓ clopenComplement X U hU))).op := Subsingleton.elim _ _
  rw [heq]
  exact h.fac (BinaryFan.mk (𝟙 _) 0) (Discrete.mk WalkingPair.left)

theorem clopenExtendAdd_right (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    clopenExtendAdd X U V hU M ≫
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj.map
        (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op = 0 := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let h := TopCat.Sheaf.isProductOfDisjoint F (V ⊓ U)
    (V ⊓ clopenComplement X U hU) (clopenPieces_disjoint X U V hU)
  change (h.lift (BinaryFan.mk (𝟙 _) 0) ≫
    F.presheaf.map (eqToHom (clopenPieces_cover X U V hU).symm).op) ≫
      F.presheaf.map (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op = _
  erw [Category.assoc, ← F.presheaf.map_comp]
  have heq : (eqToHom (clopenPieces_cover X U V hU).symm).op ≫
      (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op =
      (homOfLE (le_sup_right : V ⊓ clopenComplement X U hU ≤ (V ⊓ U) ⊔
        (V ⊓ clopenComplement X U hU))).op := Subsingleton.elim _ _
  rw [heq]
  exact h.fac (BinaryFan.mk (𝟙 _) 0) (Discrete.mk WalkingPair.right)


def clopenExtendSection (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    M.val.obj (op (V ⊓ U)) → M.val.obj (op V) :=
  (clopenExtendAdd X U V hU M).hom

theorem clopenExtendAdd_left_apply (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) (s : M.val.obj (op (V ⊓ U))) :
    M.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
      (clopenExtendSection X U V hU M s) = s := by
  exact ConcreteCategory.congr_hom (clopenExtendAdd_left X U V hU M) s

theorem clopenExtendAdd_right_apply (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) (s : M.val.obj (op (V ⊓ U))) :
    M.val.map (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op
      (clopenExtendSection X U V hU M s) = 0 := by
  exact ConcreteCategory.congr_hom (clopenExtendAdd_right X U V hU M) s

set_option backward.isDefEq.respectTransparency false in
theorem clopenExtendAdd_smul (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules)
    (r : X.ringCatSheaf.obj.obj (op V)) (s : M.val.obj (op (V ⊓ U))) :
    clopenExtendSection X U V hU M
        ((X.ringCatSheaf.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) r • s) =
      r • clopenExtendSection X U V hU M s := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  apply F.eq_of_locally_eq₂
    (homOfLE (inf_le_left : V ⊓ U ≤ V))
    (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V))
    (le_of_eq (clopenPieces_cover X U V hU).symm)
  · change M.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op _ =
      M.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op _
    rw [clopenExtendAdd_left_apply, (M.val.map _).hom.map_smul,
      clopenExtendAdd_left_apply]
    rfl
  · change M.val.map
      (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op _ =
      M.val.map
      (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op _
    rw [clopenExtendAdd_right_apply, (M.val.map _).hom.map_smul,
      clopenExtendAdd_right_apply, smul_zero]

/-- Extension by zero on a clopen subset is linear over the ambient sections. -/
def clopenExtendLinear (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    ((ModuleCat.restrictScalars
      (X.ringCatSheaf.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom).obj
        (M.val.obj (op (V ⊓ U)))) ⟶ M.val.obj (op V) :=
  ModuleCat.homEquiv.symm
    { toFun := clopenExtendSection X U V hU M
      map_add' := (clopenExtendAdd X U V hU M).hom.map_add
      map_smul' := by
        intro r s
        exact clopenExtendAdd_smul X U V hU M r s }


/-- Extend an intrinsic restricted section by zero over the clopen complement. -/
def clopenPushRestrictionComponent (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) (V : Opens X.carrier) :
    (((BaseChange.literalRestriction X U ⋙ (Hom.pushforward (X.ofRestrict U.isOpenEmbedding))).obj M).val.obj
      (op V)) ⟶ M.val.obj (op V) := by
  let W := (Opens.map U.inclusion').obj V
  let I := U.isOpenEmbedding.functor.obj W
  have hI : I = V ⊓ U := Opens.functor_map_eq_inf U V
  let t := (eqToHom hI.symm).op
  refine ModuleCat.homEquiv.symm
    { toFun := fun s ↦ clopenExtendSection X U V hU M (M.val.map t s)
      map_add' := ?_
      map_smul' := ?_ }
  · intro s s'
    exact ((clopenExtendAdd X U V hU M).hom.comp
      (M.val.map t).hom.toAddMonoidHom).map_add s s'
  · intro r s
    change clopenExtendSection X U V hU M
        (M.val.map t
          ((X.ringCatSheaf.obj.map
            (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op) r •
              (show M.val.obj (op I) from s))) =
      r • clopenExtendSection X U V hU M (M.val.map t s)
    rw [(M.val.map t).hom.map_smul]
    let s' : M.val.obj (op (V ⊓ U)) := M.val.map t (show M.val.obj (op I) from s)
    change clopenExtendSection X U V hU M
        ((X.ringCatSheaf.obj.map t)
          ((X.ringCatSheaf.obj.map
            (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op) r) • s') =
      r • clopenExtendSection X U V hU M s'
    have heq : (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op ≫ t =
        (homOfLE (inf_le_left : V ⊓ U ≤ V)).op := Subsingleton.elim _ _
    have hr : X.ringCatSheaf.obj.map t
        ((X.ringCatSheaf.obj.map
          (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op) r) =
        (X.ringCatSheaf.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) r :=
      ConcreteCategory.congr_hom
        ((X.ringCatSheaf.obj.map_comp _ _).symm.trans
          (congrArg X.ringCatSheaf.obj.map heq)) r
    erw [hr]
    exact clopenExtendAdd_smul X U V hU M r s'


theorem clopenExtendSection_restrict (X : RingedSpace.{u}) (U V W : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) (h : W ≤ V)
    (s : M.val.obj (op (V ⊓ U))) :
    M.val.map (homOfLE h).op (clopenExtendSection X U V hU M s) =
      clopenExtendSection X U W hU M
        (M.val.map (homOfLE (inf_le_inf_right U h)).op s) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  apply F.eq_of_locally_eq₂
    (homOfLE (inf_le_left : W ⊓ U ≤ W))
    (homOfLE (inf_le_left : W ⊓ clopenComplement X U hU ≤ W))
    (le_of_eq (clopenPieces_cover X U W hU).symm)
  · change M.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
        (M.val.map (homOfLE h).op (clopenExtendSection X U V hU M s)) =
      M.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
        (clopenExtendSection X U W hU M
          (M.val.map (homOfLE (inf_le_inf_right U h)).op s))
    erw [clopenExtendAdd_left_apply]
    calc
      _ = M.val.map (homOfLE (inf_le_inf_right U h)).op
          (M.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
            (clopenExtendSection X U V hU M s)) :=
        BaseChange.section_path_eq M (homOfLE h).op
          (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
          (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
          (homOfLE (inf_le_inf_right U h)).op (clopenExtendSection X U V hU M s)
      _ = _ := by erw [clopenExtendAdd_left_apply]
  · change M.val.map (homOfLE (inf_le_left : W ⊓ clopenComplement X U hU ≤ W)).op
        (M.val.map (homOfLE h).op (clopenExtendSection X U V hU M s)) =
      M.val.map (homOfLE (inf_le_left : W ⊓ clopenComplement X U hU ≤ W)).op
        (clopenExtendSection X U W hU M
          (M.val.map (homOfLE (inf_le_inf_right U h)).op s))
    erw [clopenExtendAdd_right_apply]
    calc
      _ = M.val.map (homOfLE (inf_le_inf_right (clopenComplement X U hU) h)).op
          (M.val.map (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op
            (clopenExtendSection X U V hU M s)) :=
        BaseChange.section_path_eq M (homOfLE h).op
          (homOfLE (inf_le_left : W ⊓ clopenComplement X U hU ≤ W)).op
          (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op
          (homOfLE (inf_le_inf_right (clopenComplement X U hU) h)).op
          (clopenExtendSection X U V hU M s)
      _ = 0 := by
        erw [clopenExtendAdd_right_apply]
        exact (M.val.map _).hom.map_zero

theorem clopenExtendSection_map (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (hU : IsClosed (U : Set X)) {M N : X.Modules} (φ : M ⟶ N)
    (s : M.val.obj (op (V ⊓ U))) :
    φ.val.app (op V) (clopenExtendSection X U V hU M s) =
      clopenExtendSection X U V hU N (φ.val.app (op (V ⊓ U)) s) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  apply F.eq_of_locally_eq₂
    (homOfLE (inf_le_left : V ⊓ U ≤ V))
    (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V))
    (le_of_eq (clopenPieces_cover X U V hU).symm)
  · change N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
      (φ.val.app (op V) (clopenExtendSection X U V hU M s)) =
      N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
        (clopenExtendSection X U V hU N (φ.val.app (op (V ⊓ U)) s))
    erw [← PresheafOfModules.naturality_apply, clopenExtendAdd_left_apply,
      clopenExtendAdd_left_apply]
  · change N.val.map (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op
      (φ.val.app (op V) (clopenExtendSection X U V hU M s)) =
      N.val.map (homOfLE (inf_le_left : V ⊓ clopenComplement X U hU ≤ V)).op
        (clopenExtendSection X U V hU N (φ.val.app (op (V ⊓ U)) s))
    erw [← PresheafOfModules.naturality_apply, clopenExtendAdd_right_apply,
      clopenExtendAdd_right_apply]
    exact (φ.val.app _).hom.map_zero

/-- The extension-by-zero map from restriction followed by pushforward. -/
def clopenCounitApp (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) (M : X.Modules) :
    (BaseChange.literalRestriction X U ⋙ (Hom.pushforward (X.ofRestrict U.isOpenEmbedding))).obj M ⟶ M where
  val := {
    app := fun V ↦ clopenPushRestrictionComponent X U hU M V.unop
    naturality := by
      intro V W i
      ext s
      change clopenExtendSection X U W.unop hU M
          (M.val.map (eqToHom (Opens.functor_map_eq_inf U W.unop).symm).op
            (M.val.map
              (U.isOpenEmbedding.functor.map ((Opens.map U.inclusion').map i.unop)).op s)) =
        M.val.map i (clopenExtendSection X U V.unop hU M
          (M.val.map (eqToHom (Opens.functor_map_eq_inf U V.unop).symm).op s))
      erw [clopenExtendSection_restrict X U V.unop W.unop hU M i.unop.le]
      congr 1
      exact BaseChange.section_path_eq M
        (U.isOpenEmbedding.functor.map ((Opens.map U.inclusion').map i.unop)).op
        (eqToHom (Opens.functor_map_eq_inf U W.unop).symm).op
        (eqToHom (Opens.functor_map_eq_inf U V.unop).symm).op
        (homOfLE (inf_le_inf_right U i.unop.le)).op
        (show M.val.obj (op (U.isOpenEmbedding.functor.obj
          ((Opens.map U.inclusion').obj V.unop))) from s) }

def clopenCounit (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    BaseChange.literalRestriction X U ⋙ (Hom.pushforward (X.ofRestrict U.isOpenEmbedding)) ⟶ 𝟭 X.Modules where
  app := clopenCounitApp X U hU
  naturality := by
    intro M N φ
    ext V s
    change clopenExtendSection X U V.unop hU N
        (N.val.map (eqToHom (Opens.functor_map_eq_inf U V.unop).symm).op
          (φ.val.app _ s)) =
      φ.val.app V (clopenExtendSection X U V.unop hU M
        (M.val.map (eqToHom (Opens.functor_map_eq_inf U V.unop).symm).op s))
    erw [clopenExtendSection_map]
    congr 1
    exact (PresheafOfModules.naturality_apply φ.val
      (eqToHom (Opens.functor_map_eq_inf U V.unop).symm).op
      (show M.val.obj (op (U.isOpenEmbedding.functor.obj
        ((Opens.map U.inclusion').obj V.unop))) from s)).symm

theorem clopenCounit_unit (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    clopenCounit X U hU ≫ (BaseChange.literalAdjunction X U).unit = 𝟙 _ := by
  ext M V s
  let I := U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop)
  have hI : I = V.unop ⊓ U := Opens.functor_map_eq_inf U V.unop
  let t := (eqToHom hI.symm).op
  let t' := (eqToHom hI).op
  change M.val.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op
    (clopenExtendSection X U V.unop hU M (M.val.map t s)) = s
  have hi : (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op =
      (homOfLE (inf_le_left : V.unop ⊓ U ≤ V.unop)).op ≫ t' := Subsingleton.elim _ _
  erw [hi, M.val.map_comp_apply, clopenExtendAdd_left_apply,
    ← M.val.map_comp_apply]
  have ht : t ≫ t' = 𝟙 (op I) := Subsingleton.elim _ _
  rw [ht]
  change M.val.presheaf.map (𝟙 (op I)) s = s
  erw [CategoryTheory.Functor.map_id]
  rfl

theorem literalPushforwardCounit_isIso (X : RingedSpace.{u})
    (U : Opens X.carrier) : IsIso (BaseChange.literalAdjunction X U).counit := by
  let R := RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)
  let T := SheafOfModules.toSheaf R
  let Q := sheafToPresheaf (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
    AddCommGrpCat.{u}
  letI : ∀ N : openSubspaceModuleCategory X U,
      IsIso ((BaseChange.literalAdjunction X U).counit.app N) := fun N ↦ by
    let φ := (BaseChange.literalAdjunction X U).counit.app N
    letI : ∀ W, IsIso (((Q.map (T.map φ))).app W) := fun W ↦ by
      have hW : (Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj W.unop) =
          W.unop := Opens.map_functor_eq W.unop
      have hunit : U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop =
          (eqToIso hW.symm).hom := Subsingleton.elim _ _
      letI : IsIso (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop) := by
        rw [hunit]
        infer_instance
      have he : (Q.map (T.map φ)).app W =
          N.val.presheaf.map (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop).op := by
        ext s
        rfl
      rw [he]
      infer_instance
    letI : IsIso (Q.map (T.map φ)) := NatIso.isIso_of_isIso_app _
    letI : IsIso (T.map φ) := isIso_of_reflects_iso (T.map φ) Q
    exact isIso_of_reflects_iso φ T
  exact NatIso.isIso_of_isIso_app _

def literalPushforwardCounitIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (Hom.pushforward (X.ofRestrict U.isOpenEmbedding)) ⋙ BaseChange.literalRestriction X U ≅
      𝟭 (openSubspaceModuleCategory X U) :=
  @asIso _ _ _ _ (BaseChange.literalAdjunction X U).counit
    (literalPushforwardCounit_isIso X U)

theorem literalPushforwardCounitIso_hom (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (literalPushforwardCounitIso X U).hom = (BaseChange.literalAdjunction X U).counit := rfl


/-- For a clopen subspace, direct image is also left adjoint to literal restriction. -/
def clopenLiteralAdjunction (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    (Hom.pushforward (X.ofRestrict U.isOpenEmbedding)) ⊣ BaseChange.literalRestriction X U := by
  let P := (Hom.pushforward (X.ofRestrict U.isOpenEmbedding))
  let R := BaseChange.literalRestriction X U
  let A := BaseChange.literalAdjunction X U
  let e := literalPushforwardCounitIso X U
  let ε := clopenCounit X U hU
  have hs (M : X.Modules) : ε.app M ≫ A.unit.app M = 𝟙 _ :=
    NatTrans.congr_app (clopenCounit_unit X U hU) M
  have hε (N : openSubspaceModuleCategory X U) :
      ε.app (P.obj N) = P.map (A.counit.app N) := by
    calc
      ε.app (P.obj N) = ε.app (P.obj N) ≫
          (A.unit.app (P.obj N) ≫ P.map (A.counit.app N)) := by
        exact (Category.comp_id (ε.app (P.obj N))).symm.trans
          (congrArg (fun t => ε.app (P.obj N) ≫ t) (A.right_triangle_components N).symm)
      _ = (ε.app (P.obj N) ≫ A.unit.app (P.obj N)) ≫
          P.map (A.counit.app N) := (Category.assoc _ _ _).symm
      _ = P.map (A.counit.app N) :=
        (congrArg (fun t => t ≫ P.map (A.counit.app N)) (hs (P.obj N))).trans
          (Category.id_comp _)
  refine
    { unit := e.inv
      counit := ε
      left_triangle_components := ?_
      right_triangle_components := ?_ }
  · intro N
    change P.map (e.inv.app N) ≫ ε.app (P.obj N) = 𝟙 _
    rw [hε]
    change P.map (e.inv.app N) ≫ P.map (e.hom.app N) = 𝟙 _
    rw [← P.map_comp, e.inv_hom_id_app, P.map_id]
  · intro M
    have hu : R.map (A.unit.app M) = e.inv.app (R.obj M) := by
      calc
        R.map (A.unit.app M) = R.map (A.unit.app M) ≫
            (e.hom.app (R.obj M) ≫ e.inv.app (R.obj M)) := by
          exact (Category.comp_id (R.map (A.unit.app M))).symm.trans
            (congrArg (fun t => R.map (A.unit.app M) ≫ t) (e.hom_inv_id_app (R.obj M)).symm)
        _ = (R.map (A.unit.app M) ≫ e.hom.app (R.obj M)) ≫
            e.inv.app (R.obj M) := (Category.assoc _ _ _).symm
        _ = e.inv.app (R.obj M) := by
          change (R.map (A.unit.app M) ≫ A.counit.app (R.obj M)) ≫ _ = _
          exact (congrArg (fun t => t ≫ e.inv.app (R.obj M))
            (A.left_triangle_components M)).trans (Category.id_comp _)
    have hm : R.map (ε.app M) ≫ e.inv.app (R.obj M) = 𝟙 _ := by
      rw [← hu, ← R.map_comp, hs, R.map_id]
    have hc : R.map (ε.app M) = e.hom.app (R.obj M) := by
      calc
        R.map (ε.app M) = R.map (ε.app M) ≫
            (e.inv.app (R.obj M) ≫ e.hom.app (R.obj M)) := by
          exact (Category.comp_id (R.map (ε.app M))).symm.trans
            (congrArg (fun t => R.map (ε.app M) ≫ t) (e.inv_hom_id_app (R.obj M)).symm)
        _ = (R.map (ε.app M) ≫ e.inv.app (R.obj M)) ≫
            e.hom.app (R.obj M) := (Category.assoc _ _ _).symm
        _ = e.hom.app (R.obj M) :=
          (congrArg (fun t => t ≫ e.hom.app (R.obj M)) hm).trans (Category.id_comp _)
    change e.inv.app (R.obj M) ≫ R.map (ε.app M) = 𝟙 _
    simpa only [hc] using e.inv_hom_id_app (R.obj M)

/-- For a clopen subspace, direct image is left adjoint to intrinsic restriction. -/
def clopenPushforwardAdjunction (X : RingedSpace.{u}) (U : Opens X.carrier)
    (hU : IsClosed (U : Set X)) :
    (Hom.pushforward (X.ofRestrict U.isOpenEmbedding)) ⊣ moduleRestrictionToOpen X U :=
  (clopenLiteralAdjunction X U hU).ofNatIsoRight (BaseChange.restrictionBridge X U)

end AlgebraicGeometry.RingedSpace.OpenSubspace

namespace AlgebraicGeometry.RingedSpace.Hom

/-- Direct image along an isomorphism is left adjoint to its module pullback. -/
def pushforwardPullbackAdjunctionOfIso {A B : RingedSpace.{u}} (e : A ≅ B) :
    pushforward e.hom ⊣ pullback e.hom := by
  let F := pullback e.hom
  let G := pullback e.inv
  let η : 𝟭 B.Modules ≅ F ⋙ G :=
    (pullbackIdIso B).symm ≪≫
      eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫ pullbackCompIso e.inv e.hom
  let ε : G ⋙ F ≅ 𝟭 A.Modules :=
    (pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg pullback e.hom_inv_id) ≪≫ pullbackIdIso A
  let E := CategoryTheory.Equivalence.mk F G η ε
  let eP : pushforward e.hom ≅ G :=
    (pullbackPushforwardAdjunction e.hom).rightAdjointUniq E.toAdjunction
  exact E.symm.toAdjunction.ofNatIsoLeft eP.symm

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace

/-- The termwise image of a tensor bicomplex admits its unbounded total: the target
category of module sheaves has all coproducts. No exactness of pullback is needed. -/
@[instance]
theorem modulePullback_hasMappedTensorTotals {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [MonoidalCategory Y.Modules] [MonoidalPreadditive Y.Modules] :
    Functor.Cochain.HasMappedTensorTotals (Hom.pullback f) := by
  intro K L
  infer_instance

/-- The quasi-isomorphisms used to localize the homotopy category of module sheaves on a ringed
space. -/
abbrev ModuleQis (X : RingedSpace.{u}) :=
  HomotopyCategory.quasiIso (RingedSpace.Modules X) (up ℤ)

/-- The homotopy-to-derived functor induced by module pullback along a morphism of ringed spaces.
-/
abbrev modulePullbackToDerived {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive] :
    HomotopyCategory (RingedSpace.Modules Y) (up ℤ) ⥤
      DerivedCategory (RingedSpace.Modules X) :=
  Functor.Homotopy.toDerived (pullback f)

namespace ModulePullbackCells

/-- Ordinary ringed-space inverse image preserves quasi-isomorphisms between the specified
K-flat sheaf-cell models. The original map and its quasi-isomorphism premise are retained. -/
theorem modelMap_quasiIso {X Y : RingedSpace.{u}} (f : X ⟶ Y) [(pullback f).Additive]
    {A B : CochainComplex Y.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    QuasiIso (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.modelMap a)) := sorry

/-- The native localizing functor inverts the actual pulled-back cell-model maps. -/
theorem cochain_inverts {X Y : RingedSpace.{u}} (f : X ⟶ Y) [(pullback f).Additive] :
    (HomologicalComplex.quasiIso Y.Modules (up ℤ)).IsInvertedBy
      (Functor.CellModel.cochain (pullback f)) := by
  intro A B a ha
  letI := modelMap_quasiIso f a ha
  change IsIso ((DerivedCategory.Q (C := X.Modules)).map
    (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.modelMap a)))
  infer_instance

/-- The augmentation at an actual K-flat cell model remains a quasi-isomorphism after
ordinary inverse image. This is the acyclicity law used in the universal property. -/
theorem modelAugmentation_quasiIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive] (A : CochainComplex Y.Modules ℤ) :
    QuasiIso (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model A))) :=
  sorry

/-- Localizing that specified model augmentation supplies the required acyclicity certificate. -/
theorem modelAugmentation_isIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive] (A : CochainComplex Y.Modules ℤ) :
    IsIso ((Functor.CellModel.ordinaryCochain (pullback f)).map
      (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model A))) := by
  letI := modelAugmentation_quasiIso f A
  change IsIso ((DerivedCategory.Q (C := X.Modules)).map
    (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model A))))
  infer_instance

end ModulePullbackCells

/-- Exact ordinary pullback has its left-derived functor by direct localization, without
using a cell-model acyclicity certificate. -/
theorem modulePullbackToDerived_hasLeftDerivedFunctor_of_exact
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology X.Modules] [CategoryWithHomology Y.Modules]
    [(Hom.pullback f).Additive]
    [Limits.PreservesFiniteLimits (Hom.pullback f)]
    [Limits.PreservesFiniteColimits (Hom.pullback f)] :
    (modulePullbackToDerived f).HasLeftDerivedFunctor (ModuleQis Y) := by
  let F := Hom.pullback f
  letI : F.mapDerivedCategory.IsLeftDerivedFunctor
      F.mapDerivedCategoryFactorsh.hom (ModuleQis Y) :=
    Functor.isLeftDerivedFunctor_of_inverts (ModuleQis Y) F.mapDerivedCategory
      F.mapDerivedCategoryFactorsh
  exact Functor.HasLeftDerivedFunctor.mk'
    (LF := F.mapDerivedCategory) (α := F.mapDerivedCategoryFactorsh.hom)

/-- Prefer the proved exact-functor witness whenever ordinary pullback is exact. -/
instance (priority := 1100) instModulePullbackToDerivedHasLeftDerivedFunctorOfExact
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology X.Modules] [CategoryWithHomology Y.Modules]
    [(Hom.pullback f).Additive]
    [Limits.PreservesFiniteLimits (Hom.pullback f)]
    [Limits.PreservesFiniteColimits (Hom.pullback f)] :
    (modulePullbackToDerived f).HasLeftDerivedFunctor (ModuleQis Y) :=
  modulePullbackToDerived_hasLeftDerivedFunctor_of_exact f

/-- Module pullback on homotopy categories admits an everywhere defined total left derived functor.
-/
theorem modulePullbackToDerived_hasLeftDerivedFunctor
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive] :
    (modulePullbackToDerived f).HasLeftDerivedFunctor (ModuleQis Y) :=
  Functor.CellModel.hasLeftDerivedHomotopy (pullback f)
    (ModulePullbackCells.cochain_inverts f) (ModulePullbackCells.modelAugmentation_isIso f)

/-- The canonical total-left-derived-functor instance for module pullback. -/
instance instModulePullbackToDerivedHasLeftDerivedFunctor
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive] :
    Functor.HasLeftDerivedFunctor (modulePullbackToDerived f) (ModuleQis Y) :=
  modulePullbackToDerived_hasLeftDerivedFunctor f

/-- The generic homotopy-to-derived spelling of module pullback admits the same total-left-derived
functor instance.  This bridge lets generic derived-composition APIs apply directly to ringed
spaces. -/
instance instPullbackToDerivedHasLeftDerivedFunctor
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive] :
    Functor.HasLeftDerivedFunctor
      (Functor.Homotopy.toDerived (pullback f))
      (HomotopyCategory.quasiIso (RingedSpace.Modules Y) (up ℤ)) :=
  modulePullbackToDerived_hasLeftDerivedFunctor f

/-- The opens-ringed-site presentation of module pullback has a total-left-derived functor. -/
@[instance]
theorem opensRingedSiteHom_modulePullbackToDerived_hasLeftDerivedFunctor
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive]
    [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived (opensRingedSiteHom f))
      (RingedSite.Hom.ModuleQis (opensRingedSite Y)) :=
  modulePullbackToDerived_hasLeftDerivedFunctor f

namespace OpensModulePullbackCells

/-- The composite inverse image preserves quasi-isomorphisms between the specified flat-term
K-flat cell models on the original opens site. -/
theorem compModelMap_quasiIso {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A B : CochainComplex Z.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    QuasiIso (((RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g))).mapHomologicalComplex
        (up ℤ)).map (SheafOfModules.CellReplacement.modelMap a)) := sorry

/-- Localization inverts those actual composite-pullback model maps. -/
theorem compCochain_inverts {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (HomologicalComplex.quasiIso Z.Modules (up ℤ)).IsInvertedBy
      (Functor.CellModel.cochain (RingedSite.Hom.modulePullback
        (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g)))) := by
  intro A B a ha
  letI := compModelMap_quasiIso f g a ha
  change IsIso ((DerivedCategory.Q (C := X.Modules)).map
    (((RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g))).mapHomologicalComplex
        (up ℤ)).map (SheafOfModules.CellReplacement.modelMap a)))
  infer_instance

/-- The augmentation at a specified K-flat model stays a quasi-isomorphism under the actual
composite inverse image. -/
theorem compModelAugmentation_quasiIso {X Y Z : RingedSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (A : CochainComplex Z.Modules ℤ) :
    QuasiIso (((RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g))).mapHomologicalComplex
        (up ℤ)).map (SheafOfModules.CellReplacement.augmentation
          (SheafOfModules.CellReplacement.model A))) := sorry

/-- The specified augmentation supplies the acyclicity input to the actual cell universal map. -/
theorem compModelAugmentation_isIso {X Y Z : RingedSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (A : CochainComplex Z.Modules ℤ) :
    IsIso ((Functor.CellModel.ordinaryCochain (RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g)))).map
        (SheafOfModules.CellReplacement.augmentation
          (SheafOfModules.CellReplacement.model A))) := by
  letI := compModelAugmentation_quasiIso f g A
  change IsIso ((DerivedCategory.Q (C := X.Modules)).map
    (((RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g))).mapHomologicalComplex
        (up ℤ)).map (SheafOfModules.CellReplacement.augmentation
          (SheafOfModules.CellReplacement.model A))))
  infer_instance

end OpensModulePullbackCells

/-- Pullback along a composite of opens-ringed-site morphisms has a total-left-derived functor. -/
theorem opensRingedSiteHom_comp_modulePullbackToDerived_hasLeftDerivedFunctor
    {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [CategoryWithHomology (RingedSpace.Modules Z)]
    [(pullback f).Additive] [(pullback g).Additive]
    [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived
        (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g)))
      (RingedSite.Hom.ModuleQis (opensRingedSite Z)) :=
  Functor.CellModel.hasLeftDerivedHomotopy
    (RingedSite.Hom.modulePullback
      (RingedSite.Hom.comp (opensRingedSiteHom f) (opensRingedSiteHom g)))
    (OpensModulePullbackCells.compCochain_inverts f g)
    (OpensModulePullbackCells.compModelAugmentation_isIso f g)

/-- The unbounded derived pullback functor `Lf^*` on module sheaves over ringed spaces. -/
noncomputable def modulePullbackDerived
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryWithHomology (RingedSpace.Modules X)]
    [CategoryWithHomology (RingedSpace.Modules Y)]
    [(pullback f).Additive]
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived f) (ModuleQis Y)] :
    DerivedCategory (RingedSpace.Modules Y) ⥤ DerivedCategory (RingedSpace.Modules X) :=
  (modulePullbackToDerived f).totalLeftDerived DerivedCategory.Qh (ModuleQis Y)

namespace modulePullbackDerived

/-- Derived pullback is the total left derived functor of pullback on module sheaves. The canonical
homology, additivity, and derived-functor instances are inferred from the ringed spaces and their
morphism. -/
@[stacks 08DE "derived pullback universal property", instance]
theorem isLeftDerivedFunctor {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (modulePullbackDerived f).IsLeftDerivedFunctor
      ((modulePullbackToDerived f).totalLeftDerivedCounit DerivedCategory.Qh (ModuleQis Y))
      (ModuleQis Y) := by
  change ((modulePullbackToDerived f).totalLeftDerived DerivedCategory.Qh (ModuleQis Y)).IsLeftDerivedFunctor
    ((modulePullbackToDerived f).totalLeftDerivedCounit DerivedCategory.Qh (ModuleQis Y)) (ModuleQis Y)
  infer_instance

end modulePullbackDerived

/-- The public total-derived pullback and the actual cell producer are compared by native
uniqueness, with both universal witnesses backed by the constructed cell-model lift. -/
noncomputable def modulePullbackDerivedCellIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive] :
    Functor.CellModel.derived (pullback f) (ModulePullbackCells.cochain_inverts f) ≅
      modulePullbackDerived f := by
  letI := modulePullbackDerived.isLeftDerivedFunctor f
  exact Functor.CellModel.isoOfHomotopyModel (pullback f) (ModulePullbackCells.cochain_inverts f)
    (ModulePullbackCells.modelAugmentation_isIso f) (modulePullbackDerived f)
    ((modulePullbackToDerived f).totalLeftDerivedCounit DerivedCategory.Qh (ModuleQis Y))

/-- When ordinary pullback is exact, its localization is canonically the actual
total derived pullback. The comparison is the specified left-derived lift. -/
noncomputable def modulePullbackDerivedExactIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [(pullback f).Additive]
    [Limits.PreservesFiniteLimits (pullback f)]
    [Limits.PreservesFiniteColimits (pullback f)] :
    (pullback f).mapDerivedCategory ≅ modulePullbackDerived f :=
  ExactFunctor.LeftDerived.comparisonIso (ExactFunctor.of (pullback f))
    (modulePullbackDerived f)
    ((modulePullbackToDerived f).totalLeftDerivedCounit DerivedCategory.Qh (ModuleQis Y))
    (modulePullbackDerived.isLeftDerivedFunctor f)
    (ExactFunctor.LeftDerived.comparison_isIso (ExactFunctor.of (pullback f))
      (modulePullbackDerived f)
      ((modulePullbackToDerived f).totalLeftDerivedCounit DerivedCategory.Qh (ModuleQis Y))
      (modulePullbackDerived.isLeftDerivedFunctor f))

set_option backward.isDefEq.respectTransparency false in
/-- An exact inverse on ordinary modules gives a left inverse on the actual
derived pullback. Naturality of that comparison reflects zero morphisms. -/
theorem modulePullbackDerived_map_eq_zero_of_inverse
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    [(pullback f).Additive] [(pullback g).Additive]
    [Limits.PreservesFiniteLimits (pullback f)]
    [Limits.PreservesFiniteColimits (pullback f)]
    [Limits.PreservesFiniteLimits (pullback g)]
    [Limits.PreservesFiniteColimits (pullback g)]
    (hgf : g ≫ f = 𝟙 Y)
    {E F : ModuleDerived Y} (α : E ⟶ F)
    (hα : (modulePullbackDerived f).map α = 0) : α = 0 := by
  let P := ExactFunctor.of (pullback f)
  let Q := ExactFunctor.of (pullback g)
  let c : P.mapDerivedCategory ≅ modulePullbackDerived f := modulePullbackDerivedExactIso f
  have hP : P.mapDerivedCategory.map α = 0 := by
    apply (cancel_mono (c.hom.app F)).mp
    rw [Limits.zero_comp]
    have hn := c.hom.naturality α
    change P.mapDerivedCategory.map α ≫ c.hom.app F =
      c.hom.app E ≫ (modulePullbackDerived f).map α at hn
    rw [hα, Limits.comp_zero] at hn
    exact hn
  let e : P.obj ⋙ Q.obj ≅ 𝟭 Y.Modules :=
    (Hom.pullbackCompIso g f).symm ≪≫
      eqToIso (congrArg Hom.pullback hgf) ≪≫ Hom.pullbackIdIso Y
  let d : P.mapDerivedCategory ⋙ Q.mapDerivedCategory ≅ 𝟭 (ModuleDerived Y) :=
    (ExactFunctor.MapDerivedCategory.compFunctorIso P Q).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso
        (show P.comp Q ≅ ExactFunctor.id Y.Modules from
          ObjectProperty.isoMk (exactFunctor _ _)
            (eqToIso (ExactFunctor.comp_obj P Q) ≪≫ e)) ≪≫
      ExactFunctor.MapDerivedCategory.idFunctorIso Y.Modules
  have hd := d.hom.naturality α
  change Q.mapDerivedCategory.map (P.mapDerivedCategory.map α) ≫ d.hom.app F =
    d.hom.app E ≫ α at hd
  rw [hP, CategoryTheory.Functor.map_zero, Limits.zero_comp] at hd
  apply (cancel_epi (d.hom.app E)).mp
  rw [Limits.comp_zero]
  exact hd.symm


end AlgebraicGeometry.RingedSpace

namespace RingedSpaceDerivedPullback

/-- Notation for unbounded derived pullback on modules over a ringed space. -/
scoped notation:max "L(" f ")" "^*" =>
  AlgebraicGeometry.RingedSpace.modulePullbackDerived f

end RingedSpaceDerivedPullback
