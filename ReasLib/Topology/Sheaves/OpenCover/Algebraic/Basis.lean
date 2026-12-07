module

public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Opens.SectionComparison
public import ReasLib.Topology.Sheaves.OpenCover.Basis
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Algebraic gluing data on a subordinate basis

This module provides the basis-site sheaf attached to a `C`-valued open-family gluing datum when
`C` admits an algebraic forgetful functor to `Type`. The gluing datum itself is owned by
`TopCat.Sheaf.OpenCover.Gluing`; the cover hypothesis is used only to make the subordinate opens
a basis and to prove the resulting presheaf is a sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace TopCat.Sheaf.OpenCover.Gluing

variable {X : TopCat.{u}} {C : Type v} [Category.{u} C]
variable {ι : Type w} {U : ι → Opens X}

/-- After applying an algebraic forgetful functor, the basis presheaf of a gluing datum satisfies
the sheaf condition on the basis subordinate to an open cover. -/
theorem basisPresheaf_toType_isSheaf
    (F : C ⥤ Type u) [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) :
    CategoryTheory.Presheaf.IsSheaf
      (basisGrothendieckTopology (TopologicalSpace.OpenCover.subordinateOpens U))
      (basisPresheaf data ⋙ F) := by
  apply (CategoryTheory.Presheaf.isBasisSheaf_iff_isSheaf
    (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU) _).1
  intro W 𝒰 𝒱 s hs
  let i := TopCat.Presheaf.SheafCondition.OpensLeCover.index W
  let hWi : W.obj ≤ U i :=
    (TopCat.Presheaf.SheafCondition.OpensLeCover.homToIndex W).down.down
  let Q : TopCat.Sheaf (Type u) (space (U i)) :=
    ⟨(data.localSheaf i).1 ⋙ F,
      CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ F (data.localSheaf i).property⟩
  have hnat {A B : BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U)}
      (g : A ⟶ B) (hB : B.obj ≤ U i) (t : (data.basisPresheaf ⋙ F).obj (op B)) :
      Q.1.map (subspaceOpenHom (g.hom.le.trans hB) hB g.hom.le).op
          (F.map (data.basisPresheafObjIso (op B) hB).hom t) =
        F.map (data.basisPresheafObjIso (op A) (g.hom.le.trans hB)).hom
          ((data.basisPresheaf ⋙ F).map g.op t) := by
    have h := data.basisPresheafObjIso_naturality g.op hB (g.hom.le.trans hB)
    simp only [overlapSectionIso_self, Category.comp_id] at h
    change F.map ((data.localSheaf i).1.map
        (subspaceOpenHom (g.hom.le.trans hB) hB g.hom.le).op)
        (F.map (data.basisPresheafObjIso (op B) hB).hom t) =
      F.map (data.basisPresheafObjIso (op A) (g.hom.le.trans hB)).hom
        (F.map (data.basisPresheafMap g.op) t)
    simpa only [Functor.map_comp, types_comp_apply] using
      ConcreteCategory.congr_hom (congrArg F.map h) t
  let hV (j : 𝒰.ι) : (𝒰.obj j).obj ≤ U i := (𝒰.hom j).hom.le.trans hWi
  let V (j : 𝒰.ι) := subspaceOpenOfLE (hV j)
  let sf (j : 𝒰.ι) : Q.1.obj (op (V j)) :=
    F.map (data.basisPresheafObjIso (op (𝒰.obj j)) (hV j)).hom (s j)
  have hcpt : TopCat.Presheaf.IsCompatible Q.1 V sf := by
    intro j k
    let hZ (l : 𝒱.κ j k) : (𝒱.obj j k l).obj ≤ U i :=
      (𝒱.left j k l).hom.le.trans (hV j)
    let Z (l : 𝒱.κ j k) := subspaceOpenOfLE (hZ l)
    let zhom (l : 𝒱.κ j k) : Z l ⟶ V j ⊓ V k :=
      CategoryTheory.homOfLE (fun x hx ↦
        ⟨(𝒱.left j k l).hom.le hx, (𝒱.right j k l).hom.le hx⟩)
    have hcover : V j ⊓ V k ≤ iSup Z := by
      intro x hx
      have hx' : x.1 ∈ (((𝒰.obj j).obj ⊓ (𝒰.obj k).obj : Opens X) : Set X) := hx
      rw [𝒱.iUnion_eq j k] at hx'
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx'
      exact Opens.mem_iSup.mpr ⟨l, hl⟩
    apply Q.eq_of_locally_eq' Z (V j ⊓ V k) zhom hcover
    intro l
    have hl := congrArg (F.map (data.basisPresheafObjIso (op (𝒱.obj j k l)) (hZ l)).hom)
      (hs j k l)
    rw [← hnat (𝒱.left j k l) (hV j), ← hnat (𝒱.right j k l) (hV k)] at hl
    have hleft : ((V j).infLELeft (V k)).op ≫ (zhom l).op =
        (subspaceOpenHom (hZ l) (hV j) (𝒱.left j k l).hom.le).op :=
      Subsingleton.elim _ _
    have hright : ((V j).infLERight (V k)).op ≫ (zhom l).op =
        (subspaceOpenHom (hZ l) (hV k) (𝒱.right j k l).hom.le).op :=
      Subsingleton.elim _ _
    simpa only [sf, ← types_comp_apply, ← Functor.map_comp, hleft, hright] using hl
  have hcover : subspaceOpenOfLE hWi ≤ iSup V := by
    intro x hx
    have hx' : x.1 ∈ (W.obj : Set X) := hx
    rw [𝒰.iUnion_eq] at hx'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  obtain ⟨t, ht, huniq⟩ := Q.existsUnique_gluing' V (subspaceOpenOfLE hWi)
    (fun j ↦ subspaceOpenHom (hV j) hWi (𝒰.hom j).hom.le) hcover sf hcpt
  let e := F.mapIso (data.basisPresheafObjIso (op W) hWi)
  refine ⟨e.inv t, ?_, ?_⟩
  · intro j
    apply (CategoryTheory.mono_iff_injective
      (F.map (data.basisPresheafObjIso (op (𝒰.obj j)) (hV j)).hom)).1 inferInstance
    rw [← hnat (𝒰.hom j) hWi]
    change Q.1.map _ (e.hom (e.inv t)) = sf j
    simpa only [← types_comp_apply, e.inv_hom_id, types_id_apply] using ht j
  · intro t' ht'
    have he : e.hom t' = t := by
      apply huniq
      intro j
      change Q.1.map _ (F.map (data.basisPresheafObjIso (op W) hWi).hom t') = sf j
      rw [hnat (𝒰.hom j) hWi, ht' j]
    calc
      t' = e.inv (e.hom t') := by
        simpa only [← types_comp_apply, e.hom_inv_id, types_id_apply]
      _ = e.inv t := congrArg e.inv he

/-- The basis presheaf of an algebraic gluing datum is a sheaf on the basis subordinate to an
open cover. -/
theorem basisPresheaf_isSheaf
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) :
    CategoryTheory.Presheaf.IsSheaf
      (basisGrothendieckTopology (TopologicalSpace.OpenCover.subordinateOpens U))
      (basisPresheaf data) := by
  exact (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _ F).2
    (basisPresheaf_toType_isSheaf F data hU)

/-- The basis-site sheaf induced by an algebraic gluing datum on an open cover. -/
noncomputable def basisSheaf
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) :
    BasisSiteSheaf C (TopologicalSpace.OpenCover.subordinateOpens U) where
  obj := basisPresheaf data
  property := basisPresheaf_isSheaf (F := F) data hU

/-- The ambient sheaf obtained by extending the basis sheaf associated to an algebraic gluing
datum. -/
noncomputable def basisSheafExtend
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) : TopCat.Sheaf C X :=
  (basisSheaf (F := F) data hU).extend
    (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU)

/-- The morphism of basis-site sheaves induced by a morphism of algebraic gluing data. -/
noncomputable def basisSheafHom
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    {A B : Gluing (C := C) U} (f : A ⟶ B) :
    basisSheaf (F := F) A hU ⟶ basisSheaf (F := F) B hU :=
  ObjectProperty.homMk (basisPresheafHom f)

/-- The basis-site sheaf morphism induced by an identity gluing morphism is the identity. -/
theorem basisSheafHom_id
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    (A : Gluing (C := C) U) :
    basisSheafHom (F := F) hU (𝟙 A) = 𝟙 (basisSheaf (F := F) A hU) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  rfl

/-- The basis-site sheaf construction preserves composition of gluing morphisms. -/
theorem basisSheafHom_comp
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    {A B D : Gluing (C := C) U} (f : A ⟶ B) (g : B ⟶ D) :
    basisSheafHom (F := F) hU (f ≫ g) =
      basisSheafHom (F := F) hU f ≫ basisSheafHom (F := F) hU g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  rfl

/-- The functor from algebraic gluing data on an open cover to sheaves on its subordinate basis. -/
noncomputable def basisSheafFunctor
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U) :
    Gluing (C := C) U ⥤
      BasisSiteSheaf C (TopologicalSpace.OpenCover.subordinateOpens U) where
  obj := fun data ↦ basisSheaf (F := F) data hU
  map := basisSheafHom (F := F) hU
  map_id := basisSheafHom_id (F := F) hU
  map_comp := basisSheafHom_comp (F := F) hU

/-- The object of `basisSheafFunctor` is the basis-site sheaf associated to the gluing datum. -/
@[simp]
theorem basisSheafFunctor_obj
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    (data : Gluing (C := C) U) :
    (basisSheafFunctor (F := F) hU).obj data = basisSheaf (F := F) data hU := rfl

/-- The morphism of `basisSheafFunctor` is the basis-site sheaf morphism induced by gluing data. -/
@[simp]
theorem basisSheafFunctor_map
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    {A B : Gluing (C := C) U} (f : A ⟶ B) :
    (basisSheafFunctor (F := F) hU).map f = basisSheafHom (F := F) hU f := rfl

/-- The explicit realization functor from algebraic gluing data on an open cover to ambient
sheaves. -/
noncomputable def basisSheafExtendFunctor
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U) :
    Gluing (C := C) U ⥤ TopCat.Sheaf C X :=
  basisSheafFunctor (F := F) hU ⋙
    BasisSiteSheaf.extendFunctor (C := C)
      (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU)

/-- The object of the realization functor is the explicit extension of the associated basis
sheaf. -/
@[simp]
theorem basisSheafExtendFunctor_obj
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    (data : Gluing (C := C) U) :
    (basisSheafExtendFunctor (F := F) hU).obj data =
      basisSheafExtend (F := F) data hU := rfl

/-- The morphism of the realization functor is extension of the induced basis-site sheaf
morphism. -/
@[simp]
theorem basisSheafExtendFunctor_map
    {F : C ⥤ Type u} [IsAlgebraicStructure C F] (hU : IsOpenCover U)
    {A B : Gluing (C := C) U} (f : A ⟶ B) :
    (basisSheafExtendFunctor (F := F) hU).map f =
      (BasisSiteSheaf.extendFunctor (C := C)
        (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU)).map
        (basisSheafHom (F := F) hU f) := rfl

namespace BasisRealization

/-- On an ambient open `W ⊆ U i`, restricting the extension of the basis sheaf of a gluing datum
recovers the section object of its `i`-th local sheaf. -/
noncomputable def sectionIso
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U)
    (i : ι) {W : Opens X} (hWi : W ≤ U i) :
    ((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1.obj
        (op (subspaceOpenOfLE hWi)) ≅
      (data.localSheaf i).1.obj (op (subspaceOpenOfLE hWi)) :=
  let Wb : BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U) := ⟨W, ⟨i, hWi⟩⟩
  (TopCat.Opens.Subspace.Section.iso
    (basisSheafExtend (F := F) data hU) hWi) ≪≫
    ((basisSheaf (F := F) data hU).restrictExtendIso
      (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU)).symm.app
      (op Wb) ≪≫
    data.basisPresheafObjIso (op Wb) hWi

/-- The canonical chartwise section comparisons for the extension of a gluing datum commute with
restriction between represented opens. -/
@[reassoc]
theorem sectionIso_naturality
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) (i : ι)
    {V W : Opens X} (hVW : V ≤ W) (hVi : V ≤ U i) (hWi : W ≤ U i) :
    ((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1.map
        (subspaceOpenHom hVi hWi hVW).op ≫
      (sectionIso (F := F) data hU i hVi).hom =
    (sectionIso (F := F) data hU i hWi).hom ≫
      (data.localSheaf i).1.map (subspaceOpenHom hVi hWi hVW).op := by
  let Vb : BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U) := ⟨V, ⟨i, hVi⟩⟩
  let Wb : BasisOpen (TopologicalSpace.OpenCover.subordinateOpens U) := ⟨W, ⟨i, hWi⟩⟩
  let f : op Wb ⟶ op Vb := (ObjectProperty.homMk (CategoryTheory.homOfLE hVW)).op
  have hlocal := data.basisPresheafObjIso_naturality f hWi hVi
  simp only [overlapSectionIso_self, Category.comp_id] at hlocal
  change (data.basisPresheafObjIso (op Wb) hWi).hom ≫
      (data.localSheaf i).1.map (subspaceOpenHom hVi hWi hVW).op =
    data.basisPresheaf.map f ≫ (data.basisPresheafObjIso (op Vb) hVi).hom at hlocal
  let E := basisSheafExtend (F := F) data hU
  let e := (basisSheaf (F := F) data hU).restrictExtendIso
    (TopologicalSpace.OpenCover.subordinateOpens_isBasis hU)
  change ((restrictToOpen (C := C) (U i)).obj E).1.map
      (subspaceOpenHom hVi hWi hVW).op ≫
      ((TopCat.Opens.Subspace.Section.iso E hVi).hom ≫ e.inv.app (op Vb) ≫
        (data.basisPresheafObjIso (op Vb) hVi).hom) =
    ((TopCat.Opens.Subspace.Section.iso E hWi).hom ≫ e.inv.app (op Wb) ≫
      (data.basisPresheafObjIso (op Wb) hWi).hom) ≫
        (data.localSheaf i).1.map (subspaceOpenHom hVi hWi hVW).op
  calc
    _ = (TopCat.Opens.Subspace.Section.iso E hWi).hom ≫
        E.1.map (CategoryTheory.homOfLE hVW).op ≫ e.inv.app (op Vb) ≫
          (data.basisPresheafObjIso (op Vb) hVi).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ e.inv.app (op Vb) ≫ (data.basisPresheafObjIso (op Vb) hVi).hom)
        (TopCat.Opens.Subspace.Section.iso_naturality E hVi hWi hVW)
    _ = (TopCat.Opens.Subspace.Section.iso E hWi).hom ≫ e.inv.app (op Wb) ≫
        data.basisPresheaf.map f ≫ (data.basisPresheafObjIso (op Vb) hVi).hom := by
      have hunit := e.inv.naturality f
      change E.1.map (CategoryTheory.homOfLE hVW).op ≫ e.inv.app (op Vb) =
        e.inv.app (op Wb) ≫ data.basisPresheaf.map f at hunit
      simpa only [Category.assoc] using congrArg
        (fun k ↦ (TopCat.Opens.Subspace.Section.iso E hWi).hom ≫ k ≫
          (data.basisPresheafObjIso (op Vb) hVi).hom) hunit
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ (TopCat.Opens.Subspace.Section.iso E hWi).hom ≫ e.inv.app (op Wb) ≫ k)
        hlocal.symm

/-- The chartwise section comparison, transported to an arbitrary open of the chart subspace. -/
noncomputable def componentIso
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U)
    (i : ι) (V : (Opens (space (U i)))ᵒᵖ) :
    ((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1.obj V ≅
      (data.localSheaf i).1.obj V :=
  let hWi := ambientOpenOfSubspaceOpen_le V.unop
  let e := subspaceOpenOfAmbientOpenIso V.unop
  (((((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1.mapIso e.op) ≪≫
    sectionIso (F := F) data hU i hWi) ≪≫
      ((data.localSheaf i).1.mapIso e.op).symm)

/-- The transported chartwise section comparisons are natural in opens of the chart subspace. -/
@[reassoc]
theorem componentIso_naturality
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) (i : ι)
    {V W : (Opens (space (U i)))ᵒᵖ} (f : V ⟶ W) :
    ((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1.map f ≫
        (componentIso (F := F) data hU i W).hom =
      (componentIso (F := F) data hU i V).hom ≫
        (data.localSheaf i).1.map f := by
  let P := ((restrictToOpen (C := C) (U i)).obj
    (basisSheafExtend (F := F) data hU)).1
  let Q := (data.localSheaf i).1
  let hV := ambientOpenOfSubspaceOpen_le V.unop
  let hW := ambientOpenOfSubspaceOpen_le W.unop
  let eV := subspaceOpenOfAmbientOpenIso V.unop
  let eW := subspaceOpenOfAmbientOpenIso W.unop
  let hWV := ((U i).overEquivalence.inverse.map f.unop).left.le
  let g := (subspaceOpenHom hW hV hWV).op
  have hleft : P.map f ≫ P.map eW.hom.op = P.map eV.hom.op ≫ P.map g := by
    rw [← P.map_comp, ← P.map_comp]
    congr 1
  have hright : Q.map g ≫ Q.map eW.inv.op = Q.map eV.inv.op ≫ Q.map f := by
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
  have hsec := sectionIso_naturality (F := F) data hU i hWV hW hV
  change P.map f ≫ ((P.map eW.hom.op ≫
      (sectionIso (F := F) data hU i hW).hom) ≫ Q.map eW.inv.op) =
    ((P.map eV.hom.op ≫ (sectionIso (F := F) data hU i hV).hom) ≫
      Q.map eV.inv.op) ≫ Q.map f
  calc
    _ = P.map eV.hom.op ≫ (P.map g ≫
        (sectionIso (F := F) data hU i hW).hom) ≫ Q.map eW.inv.op := by
      simp only [← Category.assoc, hleft]
    _ = P.map eV.hom.op ≫ ((sectionIso (F := F) data hU i hV).hom ≫
        Q.map g) ≫ Q.map eW.inv.op := by rw [hsec]
    _ = _ := by simp only [Category.assoc, hright]

/-- The underlying presheaf comparison between the restriction of the extended basis sheaf and
the local sheaf on a chart. -/
noncomputable def restrictionPresheafIso
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) (i : ι) :
    ((restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU)).1 ≅ (data.localSheaf i).1 :=
  NatIso.ofComponents (componentIso (F := F) data hU i)
    (componentIso_naturality (F := F) data hU i)

/-- Restricting the extension of the basis sheaf associated to a gluing datum to a chart recovers
the chart's local sheaf. -/
noncomputable def restrictionIso
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) (i : ι) :
    (restrictToOpen (C := C) (U i)).obj
      (basisSheafExtend (F := F) data hU) ≅ data.localSheaf i :=
  ObjectProperty.isoMk
    (P := fun P => CategoryTheory.Presheaf.IsSheaf
      (Opens.grothendieckTopology (space (U i))) P)
    (restrictionPresheafIso (F := F) data hU i)

/-- On a represented open, the chart comparison is the original section comparison. -/
theorem restrictionIso_hom_app
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U)
    (i : ι) {W : Opens X} (hWi : W ≤ U i) :
    (restrictionIso (F := F) data hU i).hom.hom.app (op (subspaceOpenOfLE hWi)) =
      (sectionIso (F := F) data hU i hWi).hom := by
  let P := ((restrictToOpen (C := C) (U i)).obj
    (basisSheafExtend (F := F) data hU)).1
  let Q := (data.localSheaf i).1
  have aux (A : Opens X) (hAi : A ≤ U i)
      (e : subspaceOpenOfLE hAi ≅ subspaceOpenOfLE hWi) (hA : A = W) :
      ((P.mapIso e.op ≪≫ sectionIso (F := F) data hU i hAi) ≪≫
        (Q.mapIso e.op).symm).hom = (sectionIso (F := F) data hU i hWi).hom := by
    subst A
    have he : e = Iso.refl _ := by
      apply Iso.ext
      exact Subsingleton.elim _ _
    subst e
    simp only [Iso.op_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.refl_symm,
      Iso.trans_hom, Iso.refl_hom]
    change (sectionIso (F := F) data hU i hWi).hom ≫ 𝟙 _ = _
    exact Category.comp_id _
  exact aux _ _ _ (subspaceOpenOfLE_image_eq hWi)

private theorem restrictionComp_sectionIso (E : TopCat.Sheaf C X)
    {A B D : Opens X} (hAB : A ≤ B) (hBD : B ≤ D) :
    (((sheafPullbackCompInclusionIso (C := C) hBD).inv.app E).hom.app
      (op (subspaceOpenOfLE hAB))) ≫
      (TopCat.Opens.Subspace.Section.homOfLE_iso hAB hBD
        ((restrictToOpen (C := C) D).obj E)).hom ≫
      (TopCat.Opens.Subspace.Section.iso E (hAB.trans hBD)).hom =
      (TopCat.Opens.Subspace.Section.iso E hAB).hom := by
  let e := eqToIso (openEmbeddingFunctor_comp_inclusion hBD)
  change (E.1.map (e.hom.app (subspaceOpenOfLE hAB)).op ≫ 𝟙 _) ≫ _ ≫ _ = _
  simp only [e, eqToIso.hom, eqToHom_app, eqToHom_op, eqToHom_map,
    Category.comp_id, TopCat.Opens.Subspace.Section.homOfLE_iso,
    TopCat.Opens.Subspace.Section.iso, eqToIso.hom, eqToHom_trans]

/-- The canonical chart comparisons for `basisSheafExtend` recover the prescribed overlap
isomorphisms of the original gluing datum. -/
theorem restrictionIso_compatible
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) (i j : ι) :
    data.realizationLeftHom (basisSheafExtend (F := F) data hU)
        (fun k ↦ restrictionIso (F := F) data hU k) i j ≫
        (data.overlapIso i j).hom =
      data.realizationRightHom (basisSheafExtend (F := F) data hU)
        (fun k ↦ restrictionIso (F := F) data hU k) i j := by
  let E := basisSheafExtend (F := F) data hU
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨W, hW, hV⟩ := exists_subspaceOpenOfLE_eq V.unop
  have hV' : V = op (subspaceOpenOfLE hW) := congrArg op hV.symm
  subst V
  let hWi : W ≤ U i := hW.trans inf_le_left
  let hWj : W ≤ U j := hW.trans inf_le_right
  have hcompare (k : ι) (hBk : U i ⊓ U j ≤ U k) :
      ((((sheafPullbackCompInclusionIso (C := C) hBk).inv.app E) ≫
        (sheafPullback C hBk).map (restrictionIso (F := F) data hU k).hom).hom.app
          (op (subspaceOpenOfLE hW))) ≫
        (TopCat.Opens.Subspace.Section.homOfLE_iso hW hBk (data.localSheaf k)).hom =
      (TopCat.Opens.Subspace.Section.iso E hW).hom ≫
        (TopCat.Opens.Subspace.Section.iso E (hW.trans hBk)).inv ≫
          (sectionIso (F := F) data hU k (hW.trans hBk)).hom := by
    change ((((sheafPullbackCompInclusionIso (C := C) hBk).inv.app E).hom.app _) ≫
        (((sheafPullback C hBk).map (restrictionIso (F := F) data hU k).hom).hom.app
          _)) ≫ _ = _
    rw [Category.assoc, TopCat.Opens.Subspace.Section.homOfLE_iso_map_naturality,
      restrictionIso_hom_app]
    have hg :
        ((sheafPullbackCompInclusionIso (C := C) hBk).inv.app E).hom.app
            (op (subspaceOpenOfLE hW)) ≫
          (TopCat.Opens.Subspace.Section.homOfLE_iso hW hBk
            ((restrictToOpen (C := C) (U k)).obj E)).hom =
        (TopCat.Opens.Subspace.Section.iso E hW).hom ≫
          (TopCat.Opens.Subspace.Section.iso E (hW.trans hBk)).inv :=
      ((TopCat.Opens.Subspace.Section.iso E (hW.trans hBk)).eq_comp_inv).2
        (by simpa only [Category.assoc] using restrictionComp_sectionIso E hW hBk)
    simpa only [Category.assoc] using congrArg
      (fun f ↦ f ≫ (sectionIso (F := F) data hU k (hW.trans hBk)).hom) hg
  let eL := TopCat.Opens.Subspace.Section.homOfLE_iso hW inf_le_left (data.localSheaf i)
  let eR := TopCat.Opens.Subspace.Section.homOfLE_iso hW inf_le_right (data.localSheaf j)
  have hover : (data.overlapIso i j).hom.hom.app (op (subspaceOpenOfLE hW)) ≫
      eR.hom = eL.hom ≫ (data.overlapSectionIso hWi hWj).hom := by
    rw [overlapSectionIso_hom]
    simp only [eL, eR, Iso.hom_inv_id_assoc]
    rfl
  have hi := hcompare i inf_le_left
  have hj := hcompare j inf_le_right
  change (data.realizationLeftHom E (fun k ↦ restrictionIso (F := F) data hU k)
    i j).hom.app _ ≫ eL.hom = _ at hi
  change (data.realizationRightHom E (fun k ↦ restrictionIso (F := F) data hU k)
    i j).hom.app _ ≫ eR.hom = _ at hj
  apply (cancel_mono eR.hom).1
  change ((data.realizationLeftHom E (fun k ↦ restrictionIso (F := F) data hU k)
      i j).hom.app _ ≫ (data.overlapIso i j).hom.hom.app _) ≫ eR.hom =
    (data.realizationRightHom E (fun k ↦ restrictionIso (F := F) data hU k)
      i j).hom.app _ ≫ eR.hom
  rw [Category.assoc, hover, ← Category.assoc, hi, hj]
  dsimp only [E]
  simp only [sectionIso, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc, basisPresheafObjIso, overlapSectionIso_trans]

/-- Extending the canonical basis-site sheaf realizes the algebraic gluing datum from which it
was constructed. Its chartwise comparisons are `restrictionIso`. -/
theorem realizes
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) :
    data.Realizes (basisSheafExtend (F := F) data hU) := by
  exact ⟨restrictionIso (F := F) data hU,
    restrictionIso_compatible (F := F) data hU⟩

end BasisRealization

/-- Every algebraic open-cover gluing datum is realized by an ambient sheaf. -/
theorem existsRealizingSheaf
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (data : Gluing (C := C) U) (hU : IsOpenCover U) :
    ∃ sheaf : TopCat.Sheaf C X, data.Realizes sheaf := by
  exact ⟨basisSheafExtend (F := F) data hU, BasisRealization.realizes (F := F) data hU⟩

/-- Restriction from ambient sheaves is essentially surjective onto algebraic open-cover gluing
data. -/
theorem ofSheafFunctor_essSurj
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (hU : IsOpenCover U) :
    (ofSheafFunctor (C := C) U).EssSurj := by
  constructor
  intro data
  obtain ⟨sheaf, phi, hphi⟩ := existsRealizingSheaf (F := F) data hU
  have hcomm (i j : ι) :
      (restrictToPairLeft (C := C) (U i) (U j)).map (phi i).hom ≫
          (data.overlapIso i j).hom =
        ((ofSheaf U sheaf).overlapIso i j).hom ≫
          (restrictToPairRight (C := C) (U i) (U j)).map (phi j).hom := by
    apply (cancel_epi
      ((globalRestrictionToPairViaLeftIso (C := C) (U i) (U j)).hom.app sheaf)).1
    simpa [realizationLeftHom, realizationRightHom, ofSheaf, overlapIsoOfSheaf,
      Category.assoc] using hphi i j
  refine ⟨sheaf, ⟨?_⟩⟩
  refine
    { hom := { hom := fun i ↦ (phi i).hom, comm := hcomm }
      inv := { hom := fun i ↦ (phi i).inv, comm := ?_ }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · intro i j
    let L := (restrictToPairLeft (C := C) (U i) (U j)).mapIso (phi i)
    let R := (restrictToPairRight (C := C) (U i) (U j)).mapIso (phi j)
    change L.inv ≫ ((ofSheaf U sheaf).overlapIso i j).hom =
      (data.overlapIso i j).hom ≫ R.inv
    apply (cancel_epi L.hom).1
    rw [← Category.assoc, L.hom_inv_id, Category.id_comp]
    rw [← Category.assoc L.hom, show L.hom ≫ (data.overlapIso i j).hom =
      ((ofSheaf U sheaf).overlapIso i j).hom ≫ R.hom from hcomm i j]
    simp only [Category.assoc, R.hom_inv_id]
    exact (Category.comp_id _).symm
  · apply Hom.ext
    funext i
    exact (phi i).hom_inv_id
  · apply Hom.ext
    funext i
    exact (phi i).inv_hom_id

/-- Restriction to an open cover is an equivalence for sheaves valued in algebraic structures. -/
theorem ofSheafFunctor_isEquivalence
    {F : C ⥤ Type u} [IsAlgebraicStructure C F]
    (hU : IsOpenCover U) :
    Functor.IsEquivalence (ofSheafFunctor (C := C) U) := by
  let ff := ofSheafFunctorFullyFaithful (C := C) U hU
  exact
    { full := ff.full
      faithful := ff.faithful
      essSurj := ofSheafFunctor_essSurj (F := F) hU }

end TopCat.Sheaf.OpenCover.Gluing
