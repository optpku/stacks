module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and stalks of module presheaves

This file constructs the canonical tensor-stalk comparison for module presheaves directly from
the filtered-colimit presentation of a stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace PresheafOfModules.Tensor.Stalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
variable (F G : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)) (x : X)

/-- The stalk of the pointwise tensor product of two module presheaves. -/
abbrev source : ModuleCat (R.stalk x) :=
  PresheafOfModules.stalkModuleCatOfCommRing
    (PresheafOfModules.Monoidal.tensorObj F G) x

/-- The tensor product over the stalk ring of the two module-presheaf stalks. -/
abbrev target : ModuleCat (R.stalk x) :=
  PresheafOfModules.stalkModuleCatOfCommRing F x ⊗
    PresheafOfModules.stalkModuleCatOfCommRing G x

/-- The pure tensor of the germs of two sections over a common neighborhood. -/
def germTensor (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n : G.obj (op U)) : target F G x :=
  TopCat.Presheaf.germ F.presheaf U x hx m ⊗ₜ[R.stalk x]
    TopCat.Presheaf.germ G.presheaf U x hx n

/-- Taking a germ tensor preserves addition in the first variable. -/
theorem germTensor_add_left (U : Opens X) (hx : x ∈ U)
    (m m' : F.obj (op U)) (n : G.obj (op U)) :
    germTensor F G x U hx (m + m') n =
      germTensor F G x U hx m n + germTensor F G x U hx m' n := by
  unfold germTensor
  erw [map_add (TopCat.Presheaf.germ F.presheaf U x hx).hom]
  exact TensorProduct.add_tmul _ _ _


/-- Taking a germ tensor is semilinear in the first variable over the germ map. -/
theorem germTensor_smul_left (U : Opens X) (hx : x ∈ U)
    (r : R.obj (op U)) (m : F.obj (op U)) (n : G.obj (op U)) :
    germTensor F G x U hx (r • m) n =
      R.germ U x hx r • germTensor F G x U hx m n := by
  unfold germTensor
  erw [PresheafOfModules.germ_smul]
  exact TensorProduct.smul_tmul' _ _ _


/-- Taking a germ tensor preserves addition in the second variable. -/
theorem germTensor_add_right (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n n' : G.obj (op U)) :
    germTensor F G x U hx m (n + n') =
      germTensor F G x U hx m n + germTensor F G x U hx m n' := by
  unfold germTensor
  erw [map_add (TopCat.Presheaf.germ G.presheaf U x hx).hom]
  exact TensorProduct.tmul_add _ _ _


/-- Taking a germ tensor is semilinear in the second variable over the germ map. -/
theorem germTensor_smul_right (U : Opens X) (hx : x ∈ U)
    (r : R.obj (op U)) (m : F.obj (op U)) (n : G.obj (op U)) :
    germTensor F G x U hx m (r • n) =
      R.germ U x hx r • germTensor F G x U hx m n := by
  unfold germTensor
  erw [PresheafOfModules.germ_smul]
  exact TensorProduct.tmul_smul _ _ _


/-- The map from a neighborhood's pointwise tensor product to the tensor product of the two
stalk modules. -/
noncomputable def leg (U : (OpenNhds x)ᵒᵖ) :
    (((OpenNhds.inclusion x).op ⋙
      (PresheafOfModules.Monoidal.tensorObj F G).presheaf).obj U) ⟶
      (forget₂ (ModuleCat (R.stalk x)) AddCommGrpCat.{u}).obj (target F G x) :=
  AddCommGrpCat.ofHom
    (show
      (PresheafOfModules.Monoidal.tensorObj F G).obj (op U.unop.1) ⟶
        (ModuleCat.restrictScalars (R.germ U.unop.1 x U.unop.2).hom).obj
          (target F G x)
      from ModuleCat.MonoidalCategory.tensorLift
        (germTensor F G x U.unop.1 U.unop.2)
        (germTensor_add_left F G x U.unop.1 U.unop.2)
        (germTensor_smul_left F G x U.unop.1 U.unop.2)
        (germTensor_add_right F G x U.unop.1 U.unop.2)
        (germTensor_smul_right F G x U.unop.1 U.unop.2)).hom.toAddMonoidHom

/-- A neighborhood leg sends a pure tensor to the pure tensor of its two germs. -/
theorem leg_tmul (U : (OpenNhds x)ᵒᵖ)
    (m : F.obj ((OpenNhds.inclusion x).op.obj U))
    (n : G.obj ((OpenNhds.inclusion x).op.obj U)) :
    leg F G x U (m ⊗ₜ n) =
      germTensor F G x U.unop.1 U.unop.2 m n := by
  rfl


/-- The neighborhood tensor maps are compatible with restriction. -/
theorem leg_naturality {U V : (OpenNhds x)ᵒᵖ} (i : U ⟶ V) :
    (((OpenNhds.inclusion x).op ⋙
        (PresheafOfModules.Monoidal.tensorObj F G).presheaf).map i) ≫
        leg F G x V =
      leg F G x U := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro t
  change (leg F G x V).hom (((PresheafOfModules.Monoidal.tensorObj F G).map
    ((OpenNhds.inclusion x).op.map i)).hom t) = (leg F G x U).hom t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    change leg F G x V ((PresheafOfModules.Monoidal.tensorObj F G).map
      ((OpenNhds.inclusion x).op.map i) (m ⊗ₜ n)) = _
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul, leg_tmul, leg_tmul]
    unfold germTensor
    congr 1
    · exact TopCat.Presheaf.germ_res_apply F.presheaf
        ((OpenNhds.inclusion x).map i.unop) x V.unop.2 m
    · exact TopCat.Presheaf.germ_res_apply G.presheaf
        ((OpenNhds.inclusion x).map i.unop) x V.unop.2 n
  | add t t' ht ht' =>
    erw [map_add, map_add, map_add, ht, ht']


/-- The cocone of neighborhood tensor products with vertex the tensor product of stalks. -/
noncomputable def cocone :
    Cocone ((OpenNhds.inclusion x).op ⋙
      (PresheafOfModules.Monoidal.tensorObj F G).presheaf) where
  pt := (forget₂ (ModuleCat (R.stalk x)) AddCommGrpCat.{u}).obj (target F G x)
  ι :=
    { app := leg F G x
      naturality := fun _ _ i ↦ leg_naturality F G x i }

/-- The additive map from the stalk of the pointwise tensor presheaf to the tensor product of
the two stalk modules. -/
noncomputable def addMap :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModules.Monoidal.tensorObj F G).presheaf x ⟶
      (forget₂ (ModuleCat (R.stalk x)) AddCommGrpCat.{u}).obj (target F G x) :=
  colimit.desc _ (cocone F G x)

/-- The additive tensor-stalk map preserves addition. -/
theorem addMap_add (m n : source F G x) :
    addMap F G x (m + n) = addMap F G x m + addMap F G x n := by
  exact map_add (addMap F G x).hom m n


/-- The additive comparison is induced by its neighborhood legs. -/
theorem addMap_germ (U : Opens X) (hx : x ∈ U)
    (t : (PresheafOfModules.Monoidal.tensorObj F G).obj (op U)) :
    addMap F G x (TopCat.Presheaf.germ
      (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx t) =
      leg F G x (op ⟨U, hx⟩) t :=
  ConcreteCategory.congr_hom (colimit.ι_desc (cocone F G x) (op ⟨U, hx⟩)) t

/-- Each neighborhood leg is semilinear over the coefficient germ. -/
theorem leg_smul (U : Opens X) (hx : x ∈ U)
    (r : R.obj (op U)) (t : (PresheafOfModules.Monoidal.tensorObj F G).obj (op U)) :
    leg F G x (op ⟨U, hx⟩) (r • t) =
      HSMul.hSMul (α := R.stalk x) (β := target F G x)
        (R.germ U x hx r) (leg F G x (op ⟨U, hx⟩) t) := by
  let l : (PresheafOfModules.Monoidal.tensorObj F G).obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj (target F G x) :=
    ModuleCat.MonoidalCategory.tensorLift (germTensor F G x U hx)
      (germTensor_add_left F G x U hx) (germTensor_smul_left F G x U hx)
      (germTensor_add_right F G x U hx) (germTensor_smul_right F G x U hx)
  exact l.hom.map_smul r t

/-- The additive tensor-stalk map is linear over the stalk ring. -/
theorem addMap_smul (r : R.stalk x) (m : source F G x) :
    addMap F G x (r • m) =
      HSMul.hSMul (α := R.stalk x) (β := target F G x) r (addMap F G x m) := by
  obtain ⟨U, hU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq R r
  obtain ⟨V, hVU, hV, t, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq
    (PresheafOfModules.Monoidal.tensorObj F G).presheaf m hU
  have hr := R.germ_res_apply (homOfLE hVU) x hV r
  erw [← hr, ← PresheafOfModules.germ_smul, addMap_germ, addMap_germ, leg_smul]


/-- The canonical comparison from the stalk of a pointwise tensor product to the tensor product
of the two module-presheaf stalks. -/
@[stacks 01CB "module-presheaf tensor product stalk comparison"]
noncomputable def comparison : source F G x ⟶ target F G x :=
  ModuleCat.ofHom
    { toFun := addMap F G x
      map_add' := addMap_add F G x
      map_smul' := addMap_smul F G x }

/-- The presheaf tensor-stalk comparison sends the germ of a pure tensor to the pure tensor of
the corresponding germs. -/
@[stacks 01CB "module-presheaf tensor product stalk comparison on pure tensors"]
theorem comparison_germ_tmul (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n : G.obj (op U)) :
    comparison F G x
        (TopCat.Presheaf.germ
          (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx
          (m ⊗ₜ[R.obj (op U)] n)) =
      germTensor F G x U hx m n := by
  exact (addMap_germ F G x U hx (m ⊗ₜ n)).trans (leg_tmul F G x (op ⟨U, hx⟩) m n)


/-- A neighborhood section presenting an element of a module-presheaf stalk. -/
structure Representative
    (H : PresheafOfModules (ringPresheaf R))
    (x : X) where
  /-- The neighborhood on which the representative is defined. -/
  neighborhood : Opens X
  /-- The base point belongs to the representative neighborhood. -/
  memNeighborhood : x ∈ neighborhood
  /-- The section whose germ represents the stalk element. -/
  value : H.obj (op neighborhood)

/-- A chosen neighborhood representative of a module-presheaf stalk element. Its mathematical
content is exposed by `representative_germ`; downstream constructions should use that theorem. -/
noncomputable def representative
    (H : PresheafOfModules (ringPresheaf R))
    (m : PresheafOfModules.stalkModuleCatOfCommRing H x) : Representative H x :=
  let h := TopCat.Presheaf.exists_germ_eq H.presheaf m
  { neighborhood := h.choose
    memNeighborhood := h.choose_spec.choose
    value := h.choose_spec.choose_spec.choose }

/-- The germ of the chosen representative is the original stalk element. -/
theorem representative_germ
    (H : PresheafOfModules (ringPresheaf R))
    (m : PresheafOfModules.stalkModuleCatOfCommRing H x) :
    TopCat.Presheaf.germ H.presheaf (representative x H m).neighborhood x
      (representative x H m).memNeighborhood (representative x H m).value = m := by
  exact (TopCat.Presheaf.exists_germ_eq H.presheaf m).choose_spec.choose_spec.choose_spec


/-- The common neighborhood used to tensor two chosen stalk representatives. -/
noncomputable def commonOpen
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) : Opens X :=
  (representative x F m).neighborhood ⊓ (representative x G n).neighborhood

/-- The base point belongs to the common representative neighborhood. -/
theorem commonMem
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    x ∈ commonOpen F G x m n := by
  exact ⟨(representative x F m).memNeighborhood, (representative x G n).memNeighborhood⟩


/-- The base point belongs to the intersection of two representative neighborhoods. -/
theorem representativeInfMem
    {H K : PresheafOfModules (ringPresheaf R)}
    (a : Representative H x) (b : Representative K x) :
    x ∈ a.neighborhood ⊓ b.neighborhood := by
  exact ⟨a.memNeighborhood, b.memNeighborhood⟩


/-- The germ of the pure tensor of two chosen representatives on their common neighborhood. -/
noncomputable def liftPair
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) : source F G x :=
  TopCat.Presheaf.germ
    (PresheafOfModules.Monoidal.tensorObj F G).presheaf
      (commonOpen F G x m n) x (commonMem F G x m n)
      (F.map (homOfLE inf_le_left).op (representative x F m).value
        ⊗ₜ[R.obj (op (commonOpen F G x m n))]
        G.map (homOfLE inf_le_right).op (representative x G n).value)

/-- Pure-tensor germs are independent of both representatives, after passage to a
common refinement of the neighborhoods witnessing equality of the two factors. -/
theorem germ_tmul_congr {U V : Opens X} (hU : x ∈ U) (hV : x ∈ V)
    (m : F.obj (op U)) (n : G.obj (op U))
    (m' : F.obj (op V)) (n' : G.obj (op V))
    (hm : TopCat.Presheaf.germ F.presheaf U x hU m =
      TopCat.Presheaf.germ F.presheaf V x hV m')
    (hn : TopCat.Presheaf.germ G.presheaf U x hU n =
      TopCat.Presheaf.germ G.presheaf V x hV n') :
    TopCat.Presheaf.germ (PresheafOfModules.Monoidal.tensorObj F G).presheaf
        U x hU (m ⊗ₜ n) =
      TopCat.Presheaf.germ (PresheafOfModules.Monoidal.tensorObj F G).presheaf
        V x hV (m' ⊗ₜ n') := by
  obtain ⟨A, hA, iA, jA, hm'⟩ := TopCat.Presheaf.germ_eq F.presheaf x hU hV m m' hm
  obtain ⟨B, hB, iB, jB, hn'⟩ := TopCat.Presheaf.germ_eq G.presheaf x hU hV n n' hn
  let W := A ⊓ B
  have hW : x ∈ W := ⟨hA, hB⟩
  let l : W ⟶ A := homOfLE inf_le_left
  let k : W ⟶ B := homOfLE inf_le_right
  let i : W ⟶ U := l ≫ iA
  let j : W ⟶ V := l ≫ jA
  change F.map iA.op m = F.map jA.op m' at hm'
  change G.map iB.op n = G.map jB.op n' at hn'
  have hmW : F.map i.op m = F.map j.op m' := by
    change F.map (iA.op ≫ l.op) m = F.map (jA.op ≫ l.op) m'
    erw [PresheafOfModules.map_comp_apply F iA.op l.op, PresheafOfModules.map_comp_apply F jA.op l.op]
    exact congrArg (F.map l.op) hm'
  have hnW : G.map i.op n = G.map j.op n' := by
    have hi : i = k ≫ iB := Subsingleton.elim _ _
    have hj : j = k ≫ jB := Subsingleton.elim _ _
    rw [hi, hj]
    change G.map (iB.op ≫ k.op) n = G.map (jB.op ≫ k.op) n'
    erw [PresheafOfModules.map_comp_apply G iB.op k.op, PresheafOfModules.map_comp_apply G jB.op k.op]
    exact congrArg (G.map k.op) hn'
  let T := PresheafOfModules.Monoidal.tensorObj F G
  calc
    _ = TopCat.Presheaf.germ T.presheaf W x hW (T.map i.op (m ⊗ₜ n)) :=
      (TopCat.Presheaf.germ_res_apply T.presheaf i x hW _).symm
    _ = TopCat.Presheaf.germ T.presheaf W x hW (T.map j.op (m' ⊗ₜ n')) := by
      dsimp only [T]
      erw [PresheafOfModules.Monoidal.tensorObj_map_tmul,
        PresheafOfModules.Monoidal.tensorObj_map_tmul, hmW, hnW]
    _ = _ := by
      exact TopCat.Presheaf.germ_res_apply T.presheaf j x hW (m' ⊗ₜ n')

/-- Two stalk elements can be represented on a common neighborhood. -/
theorem exists_common_germs (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    ∃ U : Opens X, ∃ hx : x ∈ U, ∃ a : F.obj (op U), ∃ b : G.obj (op U),
      TopCat.Presheaf.germ F.presheaf U x hx a = m ∧
      TopCat.Presheaf.germ G.presheaf U x hx b = n := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  obtain ⟨V, hVU, hV, b, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq G.presheaf n hU
  exact ⟨V, hV, F.map (homOfLE hVU).op a, b,
    TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVU) x hV a, rfl⟩

/-- Three module stalk elements can be represented on a common neighborhood. -/
theorem exists_three_common_germs
    (H : PresheafOfModules (ringPresheaf R))
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing H x)
    (p : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    ∃ U : Opens X, ∃ hx : x ∈ U, ∃ a : F.obj (op U), ∃ b : H.obj (op U),
      ∃ c : G.obj (op U), TopCat.Presheaf.germ F.presheaf U x hx a = m ∧
        TopCat.Presheaf.germ H.presheaf U x hx b = n ∧
        TopCat.Presheaf.germ G.presheaf U x hx c = p := by
  obtain ⟨U, hU, a, c, ha, hc⟩ := exists_common_germs F G x m p
  obtain ⟨V, hVU, hV, b, hb⟩ := TopCat.Presheaf.exists_le_germ_eq H.presheaf n hU
  exact ⟨V, hV, F.map (homOfLE hVU).op a, b, G.map (homOfLE hVU).op c,
    (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVU) x hV a).trans ha,
    hb, (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVU) x hV c).trans hc⟩

/-- `liftPair` may be computed from any neighborhood representatives of its two stalk inputs. -/
theorem liftPair_eq_germ (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x)
    (a : Representative F x)
    (ha : TopCat.Presheaf.germ F.presheaf a.neighborhood x a.memNeighborhood a.value = m)
    (b : Representative G x)
    (hb : TopCat.Presheaf.germ G.presheaf b.neighborhood x b.memNeighborhood b.value = n) :
    liftPair F G x m n =
      TopCat.Presheaf.germ
        (PresheafOfModules.Monoidal.tensorObj F G).presheaf
          (a.neighborhood ⊓ b.neighborhood) x
          (representativeInfMem x a b)
          (F.map (homOfLE inf_le_left).op a.value
            ⊗ₜ[R.obj (op (a.neighborhood ⊓ b.neighborhood))]
            G.map (homOfLE inf_le_right).op b.value) := by
  apply germ_tmul_congr F G x
  · exact (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE inf_le_left) x
      (commonMem F G x m n) _).trans ((representative_germ x F m).trans
        ((TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE inf_le_left) x
          (representativeInfMem x a b) _).trans ha).symm)
  · exact (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_right) x
      (commonMem F G x m n) _).trans ((representative_germ x G n).trans
        ((TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_right) x
          (representativeInfMem x a b) _).trans hb).symm)


/-- On germs represented over a common neighborhood, `liftPair` is the germ of the pointwise
pure tensor. This is the choice-independent specification of `liftPair`. -/
@[stacks 01CB "inverse tensor-stalk lift on represented germs"]
theorem liftPair_germ (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n : G.obj (op U)) :
    liftPair F G x (TopCat.Presheaf.germ F.presheaf U x hx m)
        (TopCat.Presheaf.germ G.presheaf U x hx n) =
      TopCat.Presheaf.germ
        (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx
          (m ⊗ₜ[R.obj (op U)] n) := by
  apply germ_tmul_congr F G x
  · exact (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE inf_le_left) x
      (commonMem F G x _ _) _).trans (representative_germ x F _)
  · exact (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_right) x
      (commonMem F G x _ _) _).trans (representative_germ x G _)


/-- `liftPair` preserves addition in its first stalk argument. -/
theorem liftPair_add_left
    (m m' : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    liftPair F G x (m + m') n = liftPair F G x m n + liftPair F G x m' n := by
  obtain ⟨U, hx, a, b, c, ha, hb, hc⟩ := exists_three_common_germs F G x F m m' n
  erw [← ha, ← hb, ← hc, ← map_add (TopCat.Presheaf.germ F.presheaf U x hx).hom,
    liftPair_germ, liftPair_germ, liftPair_germ, TensorProduct.add_tmul, map_add]


/-- `liftPair` is linear in its first stalk argument. -/
theorem liftPair_smul_left (r : R.stalk x)
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    liftPair F G x (r • m) n = r • liftPair F G x m n := by
  obtain ⟨U, hU, a, b, ha, hb⟩ := exists_common_germs F G x m n
  obtain ⟨V, hVU, hV, c, hc⟩ := TopCat.Presheaf.exists_le_germ_eq R r hU
  have ha' := (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVU) x hV a).trans ha
  have hb' := (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVU) x hV b).trans hb
  erw [← hc, ← ha', ← hb', ← PresheafOfModules.germ_smul F x V hV,
    liftPair_germ, liftPair_germ]
  erw [← TensorProduct.smul_tmul' (R := R.obj (op V)), PresheafOfModules.germ_smul]


/-- `liftPair` preserves addition in its second stalk argument. -/
theorem liftPair_add_right
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n n' : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    liftPair F G x m (n + n') = liftPair F G x m n + liftPair F G x m n' := by
  obtain ⟨U, hx, a, b, c, ha, hb, hc⟩ := exists_three_common_germs F G x G m n n'
  erw [← ha, ← hb, ← hc, ← map_add (TopCat.Presheaf.germ G.presheaf U x hx).hom,
    liftPair_germ, liftPair_germ, liftPair_germ, TensorProduct.tmul_add, map_add]


/-- `liftPair` is linear in its second stalk argument. -/
theorem liftPair_smul_right (r : R.stalk x)
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) :
    liftPair F G x m (r • n) = r • liftPair F G x m n := by
  obtain ⟨U, hU, a, b, ha, hb⟩ := exists_common_germs F G x m n
  obtain ⟨V, hVU, hV, c, hc⟩ := TopCat.Presheaf.exists_le_germ_eq R r hU
  have ha' := (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVU) x hV a).trans ha
  have hb' := (TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVU) x hV b).trans hb
  erw [← hc, ← ha', ← hb', ← PresheafOfModules.germ_smul G x V hV,
    liftPair_germ, liftPair_germ, TensorProduct.tmul_smul, PresheafOfModules.germ_smul]


/-- The explicit inverse from the tensor product of the two stalks to the stalk of the pointwise
tensor product. -/
@[stacks 01CB "inverse module-presheaf tensor product stalk comparison"]
noncomputable def comparisonInv : target F G x ⟶ source F G x :=
  ModuleCat.MonoidalCategory.tensorLift
    (liftPair F G x)
    (liftPair_add_left F G x)
    (liftPair_smul_left F G x)
    (liftPair_add_right F G x)
    (liftPair_smul_right F G x)

/-- The inverse tensor-stalk comparison sends a pure tensor of germs to the germ of the
pointwise pure tensor. -/
@[stacks 01CB "inverse tensor-stalk comparison on pure tensors"]
theorem comparisonInv_germ_tmul (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n : G.obj (op U)) :
    comparisonInv F G x
        (TopCat.Presheaf.germ F.presheaf U x hx m ⊗ₜ[R.stalk x]
          TopCat.Presheaf.germ G.presheaf U x hx n) =
      TopCat.Presheaf.germ
        (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx
          (m ⊗ₜ[R.obj (op U)] n) := by
  exact liftPair_germ F G x U hx m n


/-- The tensor-stalk comparison followed by its explicit inverse is the identity. -/
@[simp, stacks 01CB "module-presheaf tensor product stalk forward-inverse law"]
theorem comparison_hom_inv_id :
    comparison F G x ≫ comparisonInv F G x = 𝟙 _ := by
  ext t
  change (comparisonInv F G x).hom ((comparison F G x).hom t) = t
  obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (PresheafOfModules.Monoidal.tensorObj F G).presheaf t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero (TopCat.Presheaf.germ (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx).hom, map_zero]
  | tmul m n =>
    change comparisonInv F G x (comparison F G x
      (TopCat.Presheaf.germ (PresheafOfModules.Monoidal.tensorObj F G).presheaf
        U x hx (m ⊗ₜ n))) = _
    erw [comparison_germ_tmul]
    exact comparisonInv_germ_tmul F G x U hx m n
  | add t t' ht ht' =>
    erw [map_add (TopCat.Presheaf.germ
      (PresheafOfModules.Monoidal.tensorObj F G).presheaf U x hx).hom,
      map_add, map_add, ht, ht']


/-- The explicit inverse followed by the tensor-stalk comparison is the identity. -/
@[simp, stacks 01CB "module-presheaf tensor product stalk inverse-forward law"]
theorem comparison_inv_hom_id :
    comparisonInv F G x ≫ comparison F G x = 𝟙 _ := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    change comparison F G x (comparisonInv F G x (m ⊗ₜ n)) = m ⊗ₜ n
    obtain ⟨U, hx, a, b, ha, hb⟩ := exists_common_germs F G x m n
    erw [← ha, ← hb, comparisonInv_germ_tmul, comparison_germ_tmul]
    rfl
  | add t t' ht ht' =>
    simpa only [map_add, ModuleCat.comp_apply, ModuleCat.id_apply] using congrArg₂ (· + ·) ht ht'


/-- The canonical isomorphism from the stalk of a pointwise tensor product to the tensor product
of the two stalk modules, with an explicitly owned inverse. -/
@[stacks 01CB "module-presheaf tensor product stalk comparison isomorphism"]
noncomputable def comparisonIso : source F G x ≅ target F G x where
  hom := comparison F G x
  inv := comparisonInv F G x
  hom_inv_id := comparison_hom_inv_id F G x
  inv_hom_id := comparison_inv_hom_id F G x

/-- Stalks commute with pointwise tensor products of module presheaves. -/
@[stacks 01CB "module-presheaf tensor product stalk comparison is an isomorphism", instance]
instance comparison_isIso : IsIso (comparison F G x) := by
  exact (comparisonIso F G x).isIso_hom


/-- The forward map of `comparisonIso` is the explicit tensor-stalk comparison. -/
@[simp, stacks 01CB "module-presheaf tensor product stalk isomorphism hom"]
theorem comparisonIso_hom : (comparisonIso F G x).hom = comparison F G x := by
  rfl


/-- The inverse map of `comparisonIso` is the explicit tensor-stalk inverse. -/
@[simp, stacks 01CB "module-presheaf tensor product stalk isomorphism inverse"]
theorem comparisonIso_inv : (comparisonIso F G x).inv = comparisonInv F G x := by
  rfl


/-- The presheaf tensor-stalk comparison is natural in both module arguments. -/
@[stacks 01CB "module-presheaf tensor product stalk comparison naturality"]
theorem comparison_naturality
    {F₁ F₂ G₁ G₂ : PresheafOfModules
      (CategoryTheory.Presheaf.ringPresheafOfComm R)}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (x : X) :
    CommSq
      (PresheafOfModules.stalkMapOfCommRing
        (PresheafOfModules.Monoidal.tensorHom f g) x)
      (comparison F₁ G₁ x)
      (comparison F₂ G₂ x)
      (PresheafOfModules.stalkMapOfCommRing f x ⊗ₘ
        PresheafOfModules.stalkMapOfCommRing g x) := sorry

/-- The explicit inverse tensor-stalk comparison is natural in both module arguments. -/
@[stacks 01CB "inverse module-presheaf tensor product stalk comparison naturality"]
theorem comparisonInv_naturality
    {F₁ F₂ G₁ G₂ : PresheafOfModules
      (CategoryTheory.Presheaf.ringPresheafOfComm R)}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (x : X) :
    CommSq
      (PresheafOfModules.stalkMapOfCommRing f x ⊗ₘ
        PresheafOfModules.stalkMapOfCommRing g x)
      (comparisonInv F₁ G₁ x)
      (comparisonInv F₂ G₂ x)
      (PresheafOfModules.stalkMapOfCommRing
        (PresheafOfModules.Monoidal.tensorHom f g) x) := sorry

/-- The source bifunctor for the tensor-stalk comparison. -/
@[stacks 01CB "module-presheaf tensor-stalk source bifunctor"]
noncomputable def sourceFunctor (R : X.Presheaf CommRingCat.{u}) (x : X) :
    (PMod(ringPresheaf R) × PMod(ringPresheaf R)) ⥤ ModuleCat (R.stalk x) :=
  MonoidalCategory.tensor (PMod(ringPresheaf R)) ⋙
    PresheafOfModules.stalkFunctorOfCommRing R x

/-- The target bifunctor for the tensor-stalk comparison. -/
@[stacks 01CB "module-presheaf tensor-stalk target bifunctor"]
noncomputable def targetFunctor (R : X.Presheaf CommRingCat.{u}) (x : X) :
    (PMod(ringPresheaf R) × PMod(ringPresheaf R)) ⥤ ModuleCat (R.stalk x) :=
  Functor.prod (PresheafOfModules.stalkFunctorOfCommRing R x)
      (PresheafOfModules.stalkFunctorOfCommRing R x) ⋙
    MonoidalCategory.tensor (ModuleCat (R.stalk x))

/-- The tensor-stalk comparison assembled as a natural transformation in both presheaf inputs. -/
@[stacks 01CB "natural tensor-stalk comparison"]
noncomputable def comparisonNatTrans (R : X.Presheaf CommRingCat.{u}) (x : X) :
    sourceFunctor R x ⟶ targetFunctor R x where
  app p := comparison p.1 p.2 x
  naturality _ _ f := (comparison_naturality f.1 f.2 x).w

/-- The inverse tensor-stalk comparisons assembled as a natural transformation. -/
@[stacks 01CB "natural inverse tensor-stalk comparison"]
noncomputable def comparisonInvNatTrans (R : X.Presheaf CommRingCat.{u}) (x : X) :
    targetFunctor R x ⟶ sourceFunctor R x where
  app p := comparisonInv p.1 p.2 x
  naturality _ _ f := (comparisonInv_naturality f.1 f.2 x).w

/-- The tensor-stalk comparison followed by its inverse natural transformation is the identity. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural forward-inverse law"]
theorem comparisonNatTrans_hom_inv_id
    (R : X.Presheaf CommRingCat.{u}) (x : X) :
    comparisonNatTrans R x ≫ comparisonInvNatTrans R x = 𝟙 _ := sorry

/-- The inverse followed by the tensor-stalk comparison natural transformation is the identity. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural inverse-forward law"]
theorem comparisonNatTrans_inv_hom_id
    (R : X.Presheaf CommRingCat.{u}) (x : X) :
    comparisonInvNatTrans R x ≫ comparisonNatTrans R x = 𝟙 _ := sorry

/-- The isomorphism-valued tensor-stalk comparison is natural in both presheaf inputs. -/
@[stacks 01CB "tensor-stalk comparison isomorphism naturality"]
theorem comparisonIso_naturality
    (R : X.Presheaf CommRingCat.{u}) (x : X)
    {p q : PMod(ringPresheaf R) × PMod(ringPresheaf R)} (f : p ⟶ q) :
    (sourceFunctor R x).map f ≫
        (comparisonIso q.1 q.2 x).hom =
      (comparisonIso p.1 p.2 x).hom ≫ (targetFunctor R x).map f := sorry

/-- The tensor-stalk comparison assembled as a natural isomorphism in both presheaf inputs. -/
@[stacks 01CB "natural tensor-stalk comparison isomorphism"]
noncomputable def comparisonNatIso (R : X.Presheaf CommRingCat.{u}) (x : X) :
    sourceFunctor R x ≅ targetFunctor R x where
  hom := comparisonNatTrans R x
  inv := comparisonInvNatTrans R x
  hom_inv_id := comparisonNatTrans_hom_inv_id R x
  inv_hom_id := comparisonNatTrans_inv_hom_id R x

/-- A component of `comparisonNatIso` is the pointwise tensor-stalk isomorphism. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural isomorphism component"]
theorem comparisonNatIso_app
    (R : X.Presheaf CommRingCat.{u}) (x : X)
    (p : PMod(ringPresheaf R) × PMod(ringPresheaf R)) :
    (comparisonNatIso R x).app p = comparisonIso p.1 p.2 x := sorry

/-- The forward natural transformation of `comparisonNatIso` is the explicit comparison. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural isomorphism hom"]
theorem comparisonNatIso_hom
    (R : X.Presheaf CommRingCat.{u}) (x : X) :
    (comparisonNatIso R x).hom = comparisonNatTrans R x := sorry

/-- The inverse natural transformation of `comparisonNatIso` is the explicit inverse. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural isomorphism inverse"]
theorem comparisonNatIso_inv
    (R : X.Presheaf CommRingCat.{u}) (x : X) :
    (comparisonNatIso R x).inv = comparisonInvNatTrans R x := sorry

/-- The forward component of `comparisonNatIso` is the pointwise comparison morphism. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural isomorphism hom component"]
theorem comparisonNatIso_hom_app
    (R : X.Presheaf CommRingCat.{u}) (x : X)
    (p : PMod(ringPresheaf R) × PMod(ringPresheaf R)) :
    (comparisonNatIso R x).hom.app p = comparison p.1 p.2 x := sorry

/-- The inverse component of `comparisonNatIso` is the inverse pointwise comparison. -/
@[simp, stacks 01CB "module-presheaf tensor-stalk natural isomorphism inverse component"]
theorem comparisonNatIso_inv_app
    (R : X.Presheaf CommRingCat.{u}) (x : X)
    (p : PMod(ringPresheaf R) × PMod(ringPresheaf R)) :
    (comparisonNatIso R x).inv.app p = comparisonInv p.1 p.2 x := sorry

end PresheafOfModules.Tensor.Stalk
