module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring-valued tensor-algebra presheaves

This file retains the multiplicative structure of the sectionwise tensor algebra.  Its
additive-group-valued presheaf is canonically identified with the one underlying the existing
module-presheaf construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.TensorAlgebra

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ CommRingCat.{w})
variable (F : PresheafOfModules.{w} (RingPresheaf R))

/-- The tensor algebra of a module of sections, retaining its ring structure. -/
abbrev ringObj (U : Cᵒᵖ) : RingCat.{w} :=
  RingCat.of (TensorAlgebra (R.obj U) (sectionObj R F U))

/-- The multiplicative restriction map between sectionwise tensor algebras. -/
noncomputable abbrev ringMap {U V : Cᵒᵖ} (i : U ⟶ V) :
    ringObj R F U ⟶ ringObj R F V :=
  RingCat.ofHom (restrictionRingHom R F i)

/-- Tensor-algebra restriction sends scalars along the base restriction map. -/
theorem restrictionRingHom_algebraMap {U V : Cᵒᵖ} (i : U ⟶ V) (r : R.obj U) :
    restrictionRingHom R F i
        (algebraMap (R.obj U) (TensorAlgebra (R.obj U) (sectionObj R F U)) r) =
      algebraMap (R.obj V) (TensorAlgebra (R.obj V) (sectionObj R F V))
        ((R.map i).hom r) := by
  letI : Algebra (R.obj U) (R.obj V) := (R.map i).hom.toAlgebra
  letI : Module (R.obj U) (sectionObj R F V) :=
    Module.compHom (sectionObj R F V) (R.map i).hom
  letI : IsScalarTower (R.obj U) (R.obj V) (sectionObj R F V) :=
    @IsScalarTower.of_compHom (R.obj U) (R.obj V) (sectionObj R F V) _ _
      (R.map i).hom.toAlgebra _
  unfold restrictionRingHom ModuleCat.tensorAlgebra.mapRestrictScalarsRingHom
  exact AlgHom.commutes _ r

/-- Tensor-algebra restriction sends a generator to the restricted generator. -/
theorem restrictionRingHom_ι_apply {U V : Cᵒᵖ} (i : U ⟶ V) (m : sectionObj R F U) :
    restrictionRingHom R F i
        (_root_.TensorAlgebra.ι (R.obj U) (M := sectionObj R F U) m) =
      _root_.TensorAlgebra.ι (R.obj V) (M := sectionObj R F V) (restriction R F i m) := by
  letI : Algebra (R.obj U) (R.obj V) := (R.map i).hom.toAlgebra
  letI : Module (R.obj U) (sectionObj R F V) :=
    Module.compHom (sectionObj R F V) (R.map i).hom
  letI : IsScalarTower (R.obj U) (R.obj V) (sectionObj R F V) :=
    @IsScalarTower.of_compHom (R.obj U) (R.obj V) (sectionObj R F V) _ _
      (R.map i).hom.toAlgebra _
  unfold restrictionRingHom ModuleCat.tensorAlgebra.mapRestrictScalarsRingHom
  exact _root_.TensorAlgebra.lift_ι_apply _ m

/-- The ring-valued tensor-algebra restriction maps preserve identities. -/
theorem ringMap_id (U : Cᵒᵖ) :
    ringMap R F (𝟙 U) = 𝟙 (ringObj R F U) := by
  apply RingCat.hom_ext
  apply RingHom.ext
  intro x
  change restrictionRingHom R F (𝟙 U) x = x
  induction x using _root_.TensorAlgebra.induction with
  | algebraMap r =>
    rw [restrictionRingHom_algebraMap]
    have h := congrArg (fun f => f.hom r) (R.map_id U)
    change (R.map (𝟙 U)).hom r = r at h
    rw [h]
  | ι m =>
    rw [restrictionRingHom_ι_apply]
    have h := congrArg (fun f => f m) (F.map_id U)
    change restriction R F (𝟙 U) m = m at h
    exact congrArg (_root_.TensorAlgebra.ι (R.obj U) (M := sectionObj R F U)) h
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The ring-valued tensor-algebra restriction maps preserve composition. -/
theorem ringMap_comp {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    ringMap R F (i ≫ j) = ringMap R F i ≫ ringMap R F j := by
  apply RingCat.hom_ext
  apply RingHom.ext
  intro x
  change restrictionRingHom R F (i ≫ j) x =
    restrictionRingHom R F j (restrictionRingHom R F i x)
  induction x using _root_.TensorAlgebra.induction with
  | algebraMap r =>
    rw [restrictionRingHom_algebraMap, restrictionRingHom_algebraMap,
      restrictionRingHom_algebraMap]
    exact congrArg (algebraMap (R.obj W) (TensorAlgebra (R.obj W) (sectionObj R F W)))
      (congrArg (fun f => f.hom r) (R.map_comp i j))
  | ι m =>
    rw [restrictionRingHom_ι_apply, restrictionRingHom_ι_apply, restrictionRingHom_ι_apply]
    exact congrArg (_root_.TensorAlgebra.ι (R.obj W) (M := sectionObj R F W))
      (F.map_comp_apply i j m)
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The ring-valued sectionwise tensor-algebra presheaf. -/
@[stacks 01CH "ring-valued tensor-algebra presheaf"]
noncomputable def ringPresheaf : Cᵒᵖ ⥤ RingCat.{w} where
  obj := ringObj R F
  map := ringMap R F
  map_id := ringMap_id R F
  map_comp := ringMap_comp R F

/-- The objectwise structural ring map into the sectionwise tensor algebra. -/
noncomputable abbrev ringUnitApp (U : Cᵒᵖ) :
    (RingPresheaf R).obj U ⟶ ringObj R F U :=
  RingCat.ofHom
    (algebraMap (R.obj U) (TensorAlgebra (R.obj U) (sectionObj R F U)))

/-- The structural maps into tensor algebras commute with restriction. -/
theorem ringUnit_naturality {U V : Cᵒᵖ} (i : U ⟶ V) :
    (RingPresheaf R).map i ≫ ringUnitApp R F V =
      ringUnitApp R F U ≫ (ringPresheaf R F).map i := by
  ext r
  exact (restrictionRingHom_algebraMap R F i r).symm

/-- The canonical structural map from the base ring presheaf to the tensor-algebra presheaf. -/
@[stacks 01CH "tensor-algebra presheaf structure map"]
noncomputable def ringUnit : RingPresheaf R ⟶ ringPresheaf R F where
  app := ringUnitApp R F
  naturality := fun {_ _} i ↦ ringUnit_naturality R F i

/-- Naturality of the identity comparison between the two additive tensor-algebra
presheaves. -/
@[stacks 01CH "additive tensor-algebra presheaf comparison naturality"]
theorem addCommGrpPresheafNatTrans_naturality {U V : Cᵒᵖ} (i : U ⟶ V) :
    ((ringPresheaf R F ⋙ forget₂ RingCat AddCommGrpCat).map i) ≫ 𝟙 _ =
      𝟙 _ ≫ (presheaf R F).presheaf.map i := by
  simp only [Category.comp_id, Category.id_comp]
  rfl

/-- The identity components comparing the two additive tensor-algebra presheaves. -/
@[stacks 01CH "additive tensor-algebra presheaf comparison"]
noncomputable def addCommGrpPresheafNatTrans :
    ringPresheaf R F ⋙ forget₂ RingCat AddCommGrpCat ⟶
      (presheaf R F).presheaf where
  app _ := 𝟙 _
  naturality _ _ i := addCommGrpPresheafNatTrans_naturality R F i

/-- Naturality of the inverse identity comparison between the two additive
tensor-algebra presheaves. -/
@[stacks 01CH "inverse additive tensor-algebra presheaf comparison naturality"]
theorem addCommGrpPresheafInvNatTrans_naturality {U V : Cᵒᵖ} (i : U ⟶ V) :
    (presheaf R F).presheaf.map i ≫ 𝟙 _ =
      𝟙 _ ≫ (ringPresheaf R F ⋙ forget₂ RingCat AddCommGrpCat).map i := by
  simp only [Category.comp_id, Category.id_comp]
  rfl

/-- The inverse identity components comparing the two additive tensor-algebra
presheaves. -/
@[stacks 01CH "inverse additive tensor-algebra presheaf comparison"]
noncomputable def addCommGrpPresheafInvNatTrans :
    (presheaf R F).presheaf ⟶
      ringPresheaf R F ⋙ forget₂ RingCat AddCommGrpCat where
  app _ := 𝟙 _
  naturality _ _ i := addCommGrpPresheafInvNatTrans_naturality R F i

/-- Each component of the additive tensor-algebra presheaf comparison is the identity. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf comparison component"]
theorem addCommGrpPresheafNatTrans_app (U : Cᵒᵖ) :
    (addCommGrpPresheafNatTrans R F).app U = 𝟙 _ := rfl

/-- Each component of the inverse additive tensor-algebra presheaf comparison is the
identity. -/
@[simp, stacks 01CH "inverse additive tensor-algebra presheaf comparison component"]
theorem addCommGrpPresheafInvNatTrans_app (U : Cᵒᵖ) :
    (addCommGrpPresheafInvNatTrans R F).app U = 𝟙 _ := rfl

/-- The additive tensor-algebra presheaf comparison followed by its inverse is the
identity. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf forward-inverse law"]
theorem addCommGrpPresheafNatTrans_hom_inv_id :
    addCommGrpPresheafNatTrans R F ≫ addCommGrpPresheafInvNatTrans R F = 𝟙 _ := by
  ext U
  rfl

/-- The inverse additive tensor-algebra presheaf comparison followed by the forward
comparison is the identity. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf inverse-forward law"]
theorem addCommGrpPresheafNatTrans_inv_hom_id :
    addCommGrpPresheafInvNatTrans R F ≫ addCommGrpPresheafNatTrans R F = 𝟙 _ := by
  ext U
  rfl

/-- Forgetting multiplication from the ring-valued tensor-algebra presheaf recovers the
additive presheaf underlying the module-valued tensor algebra. -/
@[stacks 01CH "additive tensor-algebra presheaf comparison isomorphism"]
noncomputable def addCommGrpPresheafIso :
    ringPresheaf R F ⋙ forget₂ RingCat AddCommGrpCat ≅
      (presheaf R F).presheaf where
  hom := addCommGrpPresheafNatTrans R F
  inv := addCommGrpPresheafInvNatTrans R F
  hom_inv_id := addCommGrpPresheafNatTrans_hom_inv_id R F
  inv_hom_id := addCommGrpPresheafNatTrans_inv_hom_id R F

/-- The forward map of the additive tensor-algebra presheaf isomorphism is the explicit
identity comparison. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf isomorphism hom"]
theorem addCommGrpPresheafIso_hom :
    (addCommGrpPresheafIso R F).hom = addCommGrpPresheafNatTrans R F := rfl

/-- The inverse map of the additive tensor-algebra presheaf isomorphism is the explicit
inverse identity comparison. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf isomorphism inverse"]
theorem addCommGrpPresheafIso_inv :
    (addCommGrpPresheafIso R F).inv = addCommGrpPresheafInvNatTrans R F := rfl

/-- A component of the additive tensor-algebra presheaf isomorphism is the identity
isomorphism. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf isomorphism component"]
theorem addCommGrpPresheafIso_app (U : Cᵒᵖ) :
    (addCommGrpPresheafIso R F).app U =
      Iso.refl ((presheaf R F).presheaf.obj U) := by
  apply Iso.ext
  rfl

/-- A forward component of the additive tensor-algebra presheaf isomorphism is the
identity morphism. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf isomorphism hom component"]
theorem addCommGrpPresheafIso_hom_app (U : Cᵒᵖ) :
    (addCommGrpPresheafIso R F).hom.app U = 𝟙 _ := rfl

/-- An inverse component of the additive tensor-algebra presheaf isomorphism is the
identity morphism. -/
@[simp, stacks 01CH "additive tensor-algebra presheaf isomorphism inverse component"]
theorem addCommGrpPresheafIso_inv_app (U : Cᵒᵖ) :
    (addCommGrpPresheafIso R F).inv.app U = 𝟙 _ := rfl

end PresheafOfModules.TensorAlgebra
