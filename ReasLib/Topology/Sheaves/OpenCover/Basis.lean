module

public import ReasLib.Topology.OpenCover.Basic
public import ReasLib.Topology.Opens.SectionComparison
public import ReasLib.Topology.Sheaves.OpenCover.Gluing
public import ReasLib.Topology.Sheaves.Basis.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.OpensLeCover

/-!
# Basis presheaves from open-family gluing data

This module constructs the presheaf on opens subordinate to an indexed open family from
arbitrary `C`-valued local sheaves and their overlap identifications.  It is independent of any
algebraic forgetful functor and does not require the family to cover the ambient space; the cover
hypothesis is only needed when applying basis sheaf and descent results.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Presheaf.SheafCondition
open TopCat.Opens.Subspace TopCat.Opens.Subspace.Section

noncomputable section

universe u v w

namespace TopCat.Sheaf.OpenCover

variable {X : TopCat.{u}}
variable {C : Type v} [Category.{u} C]
variable {ι : Type w} {U : ι → Opens X}

namespace Gluing

set_option backward.isDefEq.respectTransparency false

/-- The section isomorphism supplied by a gluing datum between two charts over an open contained
in both charts. -/
noncomputable def overlapSectionIso (data : Gluing (C := C) U)
    {W : Opens X} {i j : ι} (hWi : W ≤ U i) (hWj : W ≤ U j) :
    (data.localSheaf i).1.obj (op (subspaceOpenOfLE hWi)) ≅
      (data.localSheaf j).1.obj (op (subspaceOpenOfLE hWj)) :=
  let hWij : W ≤ U i ⊓ U j := le_inf hWi hWj
  let eLi := homOfLE_iso hWij inf_le_left (data.localSheaf i)
  let eRj := homOfLE_iso hWij inf_le_right (data.localSheaf j)
  eLi.symm ≪≫
    (((TopCat.Sheaf.forget C (space (U i ⊓ U j))).mapIso
      (data.overlapIso i j)).app (op (subspaceOpenOfLE hWij))) ≪≫
    eRj

/-- The forward map of `Gluing.overlapSectionIso` is restriction to the overlap, the prescribed
overlap map, and restriction to the target chart. -/
theorem overlapSectionIso_hom (data : Gluing (C := C) U)
    {W : Opens X} {i j : ι} (hWi : W ≤ U i) (hWj : W ≤ U j) :
    (data.overlapSectionIso hWi hWj).hom =
      (homOfLE_iso
          (le_inf hWi hWj) inf_le_left (data.localSheaf i)).inv ≫
        (((TopCat.Sheaf.forget C (space (U i ⊓ U j))).mapIso
          (data.overlapIso i j)).hom.app
            (op (subspaceOpenOfLE (le_inf hWi hWj)))) ≫
        (homOfLE_iso
          (le_inf hWi hWj) inf_le_right (data.localSheaf j)).hom := by
  rfl

private theorem restrictTransition_app_heq
    {A T B D E : Opens X} (hAT : A ≤ T) (hTB : T ≤ B)
    (hBD : B ≤ D) (hBE : B ≤ E)
    {F : TopCat.Sheaf C (space D)} {G : TopCat.Sheaf C (space E)}
    (f : (sheafPullback C hBD).obj F ⟶ (sheafPullback C hBE).obj G) :
    (((sheafPullbackCompIso hTB hBD).inv.app F) ≫
        (sheafPullback C hTB).map f ≫
        ((sheafPullbackCompIso hTB hBE).hom.app G)).hom.app
        (op (subspaceOpenOfLE hAT)) ≍
      f.hom.app (op (subspaceOpenOfLE (hAT.trans hTB))) := by
  let eD := eqToIso (openEmbeddingFunctor_comp hTB hBD)
  let eE := eqToIso (openEmbeddingFunctor_comp hTB hBE)
  let V := subspaceOpenOfLE hAT
  change ((F.1.map (eD.hom.app V).op ≫ 𝟙 _) ≫
      f.hom.app (op ((homOfLE_isOpenEmbedding hTB).functor.obj V)) ≫
      (𝟙 _ ≫ G.1.map (eE.inv.app V).op)) ≍
    f.hom.app (op (subspaceOpenOfLE (hAT.trans hTB)))
  simp only [eD, eE, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_op,
    eqToHom_map, Category.id_comp,
    Category.comp_id, Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  congr 1
  exact congrArg op (homOfLE_functor_obj_subspaceOpenOfLE hAT hTB)

private theorem overlapSectionIso_hom_heq (data : Gluing (C := C) U)
    {W : Opens X} {i j : ι} (hWi : W ≤ U i) (hWj : W ≤ U j) :
    (data.overlapSectionIso hWi hWj).hom ≍
      (data.overlapIso i j).hom.hom.app
        (op (subspaceOpenOfLE (le_inf hWi hWj))) := by
  let hWij := le_inf hWi hWj
  let p := homOfLE_objEq hWij inf_le_left (data.localSheaf i)
  let q := homOfLE_objEq hWij inf_le_right (data.localSheaf j)
  let alpha := (data.overlapIso i j).hom.hom.app (op (subspaceOpenOfLE hWij))
  change (eqToHom p.symm ≫ alpha ≫ eqToHom q) ≍ alpha
  exact (eqToHom_comp_heq (alpha ≫ eqToHom q) p.symm).trans
    (comp_eqToHom_heq alpha q)

private theorem overlapSectionIso_cocycle (data : Gluing (C := C) U)
    {W : Opens X} {i j k : ι}
    (hWi : W ≤ U i) (hWj : W ≤ U j) (hWk : W ≤ U k) :
    (data.overlapSectionIso hWi hWj).hom ≫
        (data.overlapSectionIso hWj hWk).hom =
      (data.overlapSectionIso hWi hWk).hom := by
  let hWt := le_inf (le_inf hWi hWj) hWk
  let hTi : U i ⊓ U j ⊓ U k ≤ U i := inf_le_left.trans inf_le_left
  let hTj : U i ⊓ U j ⊓ U k ≤ U j := inf_le_left.trans inf_le_right
  let hTk : U i ⊓ U j ⊓ U k ≤ U k := inf_le_right
  have h12 := (restrictTransition_app_heq hWt inf_le_left inf_le_left inf_le_right
    (data.overlapIso i j).hom).trans (overlapSectionIso_hom_heq data hWi hWj).symm
  have h23 := (restrictTransition_app_heq hWt (inf_le_inf inf_le_right le_rfl)
    inf_le_left inf_le_right (data.overlapIso j k).hom).trans
      (overlapSectionIso_hom_heq data hWj hWk).symm
  have h13 := (restrictTransition_app_heq hWt (inf_le_inf inf_le_left le_rfl)
    inf_le_left inf_le_right (data.overlapIso i k).hom).trans
      (overlapSectionIso_hom_heq data hWi hWk).symm
  have hc := NatTrans.congr_app
    ((TopCat.Sheaf.forget C (space (U i ⊓ U j ⊓ U k))).congr_map (data.cocycle i j k))
    (op (subspaceOpenOfLE hWt))
  change (tripleOverlapHom12 data.localSheaf data.overlapIso i j k).hom.app
      (op (subspaceOpenOfLE hWt)) ≫
      (tripleOverlapHom23 data.localSheaf data.overlapIso i j k).hom.app
        (op (subspaceOpenOfLE hWt)) =
      (tripleOverlapHom13 data.localSheaf data.overlapIso i j k).hom.app
        (op (subspaceOpenOfLE hWt)) at hc
  have hcomp := heq_comp (homOfLE_objEq hWt hTi (data.localSheaf i))
    (homOfLE_objEq hWt hTj (data.localSheaf j))
    (homOfLE_objEq hWt hTk (data.localSheaf k)) h12 h23
  exact eq_of_heq (hcomp.symm.trans ((heq_of_eq hc).trans h13))

/-- The overlap section isomorphisms of a gluing datum commute with restriction to a smaller
open. -/
@[reassoc]
theorem overlapSectionIso_naturality (data : Gluing (C := C) U)
    {V W : Opens X} {i j : ι}
    (hVW : V ≤ W) (hVi : V ≤ U i) (hVj : V ≤ U j)
    (hWi : W ≤ U i) (hWj : W ≤ U j) :
    (data.localSheaf i).1.map (subspaceOpenHom hVi hWi hVW).op ≫
      (data.overlapSectionIso hVi hVj).hom =
    (data.overlapSectionIso hWi hWj).hom ≫
      (data.localSheaf j).1.map (subspaceOpenHom hVj hWj hVW).op := by
  let hVij := le_inf hVi hVj
  let hWij := le_inf hWi hWj
  let eVi := homOfLE_iso hVij inf_le_left (data.localSheaf i)
  let eWi := homOfLE_iso hWij inf_le_left (data.localSheaf i)
  let eVj := homOfLE_iso hVij inf_le_right (data.localSheaf j)
  let eWj := homOfLE_iso hWij inf_le_right (data.localSheaf j)
  let phi := ((TopCat.Sheaf.forget C (space (U i ⊓ U j))).mapIso
    (data.overlapIso i j))
  let Fi := ((restrictToPairLeft (C := C) (U i) (U j)).obj (data.localSheaf i)).1
  let Fj := ((restrictToPairRight (C := C) (U i) (U j)).obj (data.localSheaf j)).1
  let g := (subspaceOpenHom hVij hWij hVW).op
  let ri := (data.localSheaf i).1.map (subspaceOpenHom hVi hWi hVW).op
  let rj := (data.localSheaf j).1.map (subspaceOpenHom hVj hWj hVW).op
  have hi : Fi.map g ≫ eVi.hom = eWi.hom ≫ ri :=
    homOfLE_iso_naturality hVij hWij hVW inf_le_left (data.localSheaf i)
  have hj : Fj.map g ≫ eVj.hom = eWj.hom ≫ rj :=
    homOfLE_iso_naturality hVij hWij hVW inf_le_right (data.localSheaf j)
  have hphi : Fi.map g ≫ phi.hom.app (op (subspaceOpenOfLE hVij)) =
      phi.hom.app (op (subspaceOpenOfLE hWij)) ≫ Fj.map g := phi.hom.naturality g
  have hi' : ri ≫ eVi.inv = eWi.inv ≫ Fi.map g := by
    apply (eWi.eq_inv_comp).2
    rw [← Category.assoc, ← hi]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change ri ≫ (eVi.inv ≫ phi.hom.app _ ≫ eVj.hom) =
    (eWi.inv ≫ phi.hom.app _ ≫ eWj.hom) ≫ rj
  calc
    _ = (ri ≫ eVi.inv) ≫ phi.hom.app _ ≫ eVj.hom := by
      simp only [Category.assoc]
    _ = (eWi.inv ≫ Fi.map g) ≫ phi.hom.app _ ≫ eVj.hom := by rw [hi']
    _ = eWi.inv ≫ (phi.hom.app _ ≫ Fj.map g ≫ eVj.hom) := by
      simpa only [Category.assoc] using
        congrArg (fun f => eWi.inv ≫ f ≫ eVj.hom) hphi
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => eWi.inv ≫ phi.hom.app (op (subspaceOpenOfLE hWij)) ≫ f) hj

private theorem overlapSectionIso_hom_comm {A B : Gluing (C := C) U} (f : A ⟶ B)
    {W : Opens X} {i j : ι} (hWi : W ≤ U i) (hWj : W ≤ U j) :
    (f.hom i).hom.app (op (subspaceOpenOfLE hWi)) ≫
        (B.overlapSectionIso hWi hWj).hom =
      (A.overlapSectionIso hWi hWj).hom ≫
        (f.hom j).hom.app (op (subspaceOpenOfLE hWj)) := by
  let hWij := le_inf hWi hWj
  have h := NatTrans.congr_app
    ((TopCat.Sheaf.forget C (space (U i ⊓ U j))).congr_map (f.comm i j))
    (op (subspaceOpenOfLE hWij))
  change ((restrictToPairLeft (C := C) (U i) (U j)).map (f.hom i)).hom.app
        (op (subspaceOpenOfLE hWij)) ≫
        (B.overlapIso i j).hom.hom.app (op (subspaceOpenOfLE hWij)) =
      (A.overlapIso i j).hom.hom.app (op (subspaceOpenOfLE hWij)) ≫
        ((restrictToPairRight (C := C) (U i) (U j)).map (f.hom j)).hom.app
          (op (subspaceOpenOfLE hWij)) at h
  rw [← homOfLE_iso_map_conjugate hWij inf_le_left (f.hom i),
    ← homOfLE_iso_map_conjugate hWij inf_le_right (f.hom j)] at h
  apply (cancel_epi (homOfLE_iso hWij inf_le_left (A.localSheaf i)).hom).1
  apply (cancel_mono (homOfLE_iso hWij inf_le_right (B.localSheaf j)).inv).1
  simp only [overlapSectionIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc] at h
  exact h

/-- The object assigned to a subordinate basis open by the chosen-chart presheaf of a gluing
datum.

The chart used internally is deliberately hidden. Use `basisPresheafObjIso` to compare this
object with the section object of any chart containing the basis open. -/
noncomputable def basisPresheafObj (data : Gluing (C := C) U)
    (W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ) : C :=
  (data.localSheaf (OpensLeCover.index W.unop)).1.obj
    (op (subspaceOpenOfLE (OpensLeCover.homToIndex W.unop).down.down))

/-- The chosen-chart object of the basis presheaf is canonically isomorphic to the section
object in any chart containing the represented basis open. This is the public interface to the
hidden chart choice in `basisPresheafObj`. -/
noncomputable def basisPresheafObjIso (data : Gluing (C := C) U)
    (W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ)
    {i : ι} (hWi : W.unop.obj ≤ U i) :
    data.basisPresheafObj W ≅
      (data.localSheaf i).1.obj (op (subspaceOpenOfLE hWi)) :=
  data.overlapSectionIso (OpensLeCover.homToIndex W.unop).down.down hWi

/-- The restriction morphism of the chosen-chart basis presheaf of a gluing datum. -/
noncomputable def basisPresheafMap (data : Gluing (C := C) U)
    {V W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ} (f : V ⟶ W) :
    data.basisPresheafObj V ⟶ data.basisPresheafObj W :=
  let hWV : W.unop.obj ≤ V.unop.obj := f.unop.hom.le
  let hWcV : W.unop.obj ≤ U (OpensLeCover.index V.unop) :=
    hWV.trans (OpensLeCover.homToIndex V.unop).down.down
  (data.localSheaf (OpensLeCover.index V.unop)).1.map
      (subspaceOpenHom hWcV (OpensLeCover.homToIndex V.unop).down.down hWV).op ≫
    (data.overlapSectionIso hWcV (OpensLeCover.homToIndex W.unop).down.down).hom

/-- The restriction map of the basis presheaf is restriction in arbitrary source and target
charts, followed by the prescribed overlap transport and the inverse target comparison. -/
theorem basisPresheafMap_eq (data : Gluing (C := C) U)
    {V W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ} (f : V ⟶ W)
    {i j : ι} (hVi : V.unop.obj ≤ U i) (hWj : W.unop.obj ≤ U j) :
    data.basisPresheafMap f =
      (data.basisPresheafObjIso V hVi).hom ≫
        (data.localSheaf i).1.map
          (subspaceOpenHom (f.unop.hom.le.trans hVi) hVi f.unop.hom.le).op ≫
        (data.overlapSectionIso (f.unop.hom.le.trans hVi) hWj).hom ≫
          (data.basisPresheafObjIso W hWj).inv := by
  let hWV := f.unop.hom.le
  let hVc := (OpensLeCover.homToIndex V.unop).down.down
  let hWc := (OpensLeCover.homToIndex W.unop).down.down
  simp only [← Category.assoc]
  apply ((data.basisPresheafObjIso W hWj).eq_comp_inv).2
  change ((data.localSheaf (OpensLeCover.index V.unop)).1.map
      (subspaceOpenHom (hWV.trans hVc) hVc hWV).op ≫
      (data.overlapSectionIso (hWV.trans hVc) hWc).hom) ≫
      (data.overlapSectionIso hWc hWj).hom = _
  calc
    _ = (data.localSheaf (OpensLeCover.index V.unop)).1.map _ ≫
        (data.overlapSectionIso (hWV.trans hVc) hWj).hom := by
      rw [Category.assoc, overlapSectionIso_cocycle]
    _ = (data.localSheaf (OpensLeCover.index V.unop)).1.map _ ≫
        ((data.overlapSectionIso (hWV.trans hVc) (hWV.trans hVi)).hom ≫
          (data.overlapSectionIso (hWV.trans hVi) hWj).hom) := by
      rw [overlapSectionIso_cocycle]
    _ = ((data.localSheaf (OpensLeCover.index V.unop)).1.map _ ≫
        (data.overlapSectionIso (hWV.trans hVc) (hWV.trans hVi)).hom) ≫
          (data.overlapSectionIso (hWV.trans hVi) hWj).hom := by
      rw [Category.assoc]
    _ = _ := by
      rw [overlapSectionIso_naturality data hWV (hWV.trans hVc) (hWV.trans hVi)
        hVc hVi]
      simp only [basisPresheafObjIso, Category.assoc]

/-- The chart comparisons of the basis presheaf commute with restriction between represented
basis opens. -/
theorem basisPresheafObjIso_naturality (data : Gluing (C := C) U)
    {V W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ} (f : V ⟶ W)
    {i j : ι} (hVi : V.unop.obj ≤ U i) (hWj : W.unop.obj ≤ U j) :
    (data.basisPresheafObjIso V hVi).hom ≫
        (data.localSheaf i).1.map
          (subspaceOpenHom (f.unop.hom.le.trans hVi) hVi f.unop.hom.le).op ≫
        (data.overlapSectionIso (f.unop.hom.le.trans hVi) hWj).hom =
      data.basisPresheafMap f ≫ (data.basisPresheafObjIso W hWj).hom := by
  rw [basisPresheafMap_eq data f hVi hWj]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The overlap section isomorphism of a gluing datum from a chart to itself is the identity. -/
@[simp]
theorem overlapSectionIso_self (data : Gluing (C := C) U)
    {W : Opens X} {i : ι} (hWi : W ≤ U i) :
    (data.overlapSectionIso hWi hWi).hom = 𝟙 _ := by
  apply (cancel_mono (data.overlapSectionIso hWi hWi).hom).1
  simpa only [Category.id_comp] using overlapSectionIso_cocycle data hWi hWi hWi

/-- Reversing the chart order in a gluing datum inverts the induced section isomorphism. -/
theorem overlapSectionIso_symm (data : Gluing (C := C) U)
    {W : Opens X} {i j : ι} (hWi : W ≤ U i) (hWj : W ≤ U j) :
    data.overlapSectionIso hWi hWj = (data.overlapSectionIso hWj hWi).symm := by
  apply Iso.ext
  apply (cancel_mono (data.overlapSectionIso hWj hWi).hom).1
  simp only [Iso.symm_hom, overlapSectionIso_cocycle, overlapSectionIso_self,
    Iso.inv_hom_id]

/-- The overlap section isomorphisms of a gluing datum compose transitively on a common open. -/
@[simp, reassoc]
theorem overlapSectionIso_trans (data : Gluing (C := C) U)
    {W : Opens X} {i j k : ι}
    (hWi : W ≤ U i) (hWj : W ≤ U j) (hWk : W ≤ U k) :
    (data.overlapSectionIso hWi hWj).hom ≫
        (data.overlapSectionIso hWj hWk).hom =
      (data.overlapSectionIso hWi hWk).hom := by
  exact overlapSectionIso_cocycle data hWi hWj hWk

/-- The chosen-chart basis restriction map sends identity inclusions to identities. -/
theorem basisPresheafMap_id (data : Gluing (C := C) U) :
    ∀ W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ,
      data.basisPresheafMap (𝟙 W) = 𝟙 _ := by
  intro W
  dsimp only [basisPresheafMap]
  rw [subspaceOpenHom_refl, op_id, CategoryTheory.Functor.map_id, overlapSectionIso_self]
  exact Category.id_comp _

/-- The chosen-chart basis restriction map respects composition of inclusions. -/
theorem basisPresheafMap_comp (data : Gluing (C := C) U) :
    ∀ {A B D : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ}
      (iAB : A ⟶ B) (iBD : B ⟶ D),
      data.basisPresheafMap (iAB ≫ iBD) =
        data.basisPresheafMap iAB ≫ data.basisPresheafMap iBD := by
  intro A B D iAB iBD
  let hA := (OpensLeCover.homToIndex A.unop).down.down
  let hB := iAB.unop.hom.le.trans hA
  let hD := iBD.unop.hom.le.trans hB
  have hmap : (data.localSheaf (OpensLeCover.index A.unop)).1.map
      (subspaceOpenHom hD hA (iAB ≫ iBD).unop.hom.le).op =
      (data.localSheaf (OpensLeCover.index A.unop)).1.map
          (subspaceOpenHom hB hA iAB.unop.hom.le).op ≫
        (data.localSheaf (OpensLeCover.index A.unop)).1.map
          (subspaceOpenHom hD hB iBD.unop.hom.le).op := by
    rw [← Functor.map_comp]
    congr 1
  rw [basisPresheafMap_eq data iAB hA hB,
    basisPresheafMap_eq data iBD hB hD,
    basisPresheafMap_eq data (iAB ≫ iBD) hA hD]
  simp only [overlapSectionIso_self, Category.id_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  simp only [hmap, Category.assoc]

/-- The `C`-valued presheaf on subordinate basis opens induced by a gluing datum. -/
noncomputable def basisPresheaf (data : Gluing (C := C) U) :
    (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ ⥤ C where
  obj W := data.basisPresheafObj W
  map f := data.basisPresheafMap f
  map_id := basisPresheafMap_id data
  map_comp := basisPresheafMap_comp data

/-- The component on a subordinate basis open induced by a morphism of gluing data.

The chosen chart is the one used by both source and target `basisPresheaf`; the chart choice is
therefore still hidden behind the basis-presheaf interface. -/
noncomputable def basisPresheafHomApp {A B : Gluing (C := C) U} (f : A ⟶ B)
    (W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ) :
    A.basisPresheafObj W ⟶ B.basisPresheafObj W :=
  (f.hom (OpensLeCover.index W.unop)).1.app
    (op (subspaceOpenOfLE (OpensLeCover.homToIndex W.unop).down.down))

/-- The basis-open components induced by a morphism of gluing data commute with restriction. -/
@[reassoc]
theorem basisPresheafHom_naturality {A B : Gluing (C := C) U} (f : A ⟶ B)
    {V W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ} (g : V ⟶ W) :
    A.basisPresheaf.map g ≫ basisPresheafHomApp f W =
      basisPresheafHomApp f V ≫ B.basisPresheaf.map g := by
  change A.basisPresheafMap g ≫ basisPresheafHomApp f W =
    basisPresheafHomApp f V ≫ B.basisPresheafMap g
  dsimp only [basisPresheafMap, basisPresheafHomApp]
  rw [Category.assoc, ← overlapSectionIso_hom_comm f, ← Category.assoc,
    (f.hom (OpensLeCover.index V.unop)).hom.naturality, Category.assoc]

/-- The morphism of subordinate-basis presheaves induced by a morphism of gluing data. -/
noncomputable def basisPresheafHom {A B : Gluing (C := C) U} (f : A ⟶ B) :
    A.basisPresheaf ⟶ B.basisPresheaf where
  app W := basisPresheafHomApp f W
  naturality := fun _ _ g ↦ basisPresheafHom_naturality f g

/-- The component of `basisPresheafHom` is the morphism of local sections on its chosen chart. -/
@[simp]
theorem basisPresheafHom_app {A B : Gluing (C := C) U} (f : A ⟶ B)
    (W : (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ) :
    (basisPresheafHom f).app W = basisPresheafHomApp f W := by
  rfl

/-- The basis-presheaf morphism induced by an identity gluing morphism is the identity. -/
theorem basisPresheafHom_id (A : Gluing (C := C) U) :
    basisPresheafHom (𝟙 A) = 𝟙 A.basisPresheaf := by
  apply NatTrans.ext
  funext W
  rfl

/-- The basis-presheaf construction preserves composition of gluing morphisms. -/
theorem basisPresheafHom_comp {A B D : Gluing (C := C) U}
    (f : A ⟶ B) (g : B ⟶ D) :
    basisPresheafHom (f ≫ g) = basisPresheafHom f ≫ basisPresheafHom g := by
  apply NatTrans.ext
  funext W
  rfl

/-- The functor from open-family gluing data to presheaves on the subordinate basis. -/
noncomputable def basisPresheafFunctor :
    Gluing (C := C) U ⥤
      (BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U))ᵒᵖ ⥤ C where
  obj := basisPresheaf
  map := basisPresheafHom
  map_id := basisPresheafHom_id
  map_comp := basisPresheafHom_comp

/-- The object of `basisPresheafFunctor` is the basis presheaf of the gluing datum. -/
@[simp]
theorem basisPresheafFunctor_obj (data : Gluing (C := C) U) :
    (basisPresheafFunctor (C := C) (U := U)).obj data = basisPresheaf data := by
  rfl

/-- The morphism of `basisPresheafFunctor` is induced by the corresponding gluing morphism. -/
@[simp]
theorem basisPresheafFunctor_map {A B : Gluing (C := C) U} (f : A ⟶ B) :
    (basisPresheafFunctor (C := C) (U := U)).map f = basisPresheafHom f := by
  rfl

end Gluing

end TopCat.Sheaf.OpenCover
