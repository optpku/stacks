module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Composition of left-derived functors on the specified module cell models

The explicit pointwise limit cones identify the displayed cell model with the chosen total
left-derived functor. Composition uses the actual second cell augmentation; its image need only
be a quasi-isomorphism. Both comparison maps then come from formal localization and native
uniqueness of left-derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v uR uD vD wD vR vA uA

namespace CategoryTheory.Functor.ModuleCatCellModel

section Universal

variable {R : Type uR} [Ring R] [Small.{v} R]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{v} R ⥤ D) [F.Additive]

/-- The displayed cell-model cones give pointwise universal data at every derived object. -/
def pointwise : (rightExtension F).IsPointwiseRightKanExtension := by
  let L := DerivedCategory.Qh (C := ModuleCat.{v} R)
  letI := Localization.essSurj L
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
  intro Y
  exact (rightExtension F).isPointwiseRightKanExtensionAtOfIso'
    (coneIsLimit F (L.objPreimage Y)) (L.objObjPreimageIso Y)

/-- The model's derived-functor certificate contains the displayed pointwise lifts. -/
theorem isLeftDerived :
    (derived F).IsLeftDerivedFunctor (homotopyCounit F)
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) where
  isRightKanExtension := (pointwise F).isRightKanExtension

/-- Native uniqueness compares the actual cell model with the caller's chosen total derived
functor, preserving that chosen functor and counit. -/
def totalLeftDerivedIso
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))] :
    derived F ≅ Functor.LeftDerived.Homotopy.functor F := by
  letI := isLeftDerived F
  exact Functor.leftDerivedUnique
    (LF := derived F) (LF' := Functor.LeftDerived.Homotopy.functor F)
    (α := homotopyCounit F) (α'₂ := Functor.LeftDerived.Homotopy.counit F)
    (W := HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))

/-- The inverse uniqueness comparison preserves the specified module-cell counit. -/
@[reassoc (attr := simp)]
theorem totalLeftDerivedIso_inv_homotopyCounit_app
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))]
    (K : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    (totalLeftDerivedIso F).inv.app (DerivedCategory.Qh.obj K) ≫
      (homotopyCounit F).app K = (Functor.LeftDerived.Homotopy.counit F).app K := by
  letI := isLeftDerived F
  simpa [totalLeftDerivedIso, Functor.leftDerivedUnique, Functor.leftDerivedNatIso] using
    (Functor.leftDerivedNatTrans_app
      (Functor.LeftDerived.Homotopy.functor F) (derived F)
      (Functor.LeftDerived.Homotopy.counit F) (homotopyCounit F)
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
      (𝟙 (Functor.Homotopy.toDerived F)) K)

set_option backward.isDefEq.respectTransparency false in
/-- On a quotient object, the homotopy counit is the specified cochain augmentation map. -/
theorem homotopyCounit_app_quotient
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (homotopyCounit F).app ((HomotopyCategory.quotient _ _).obj K) = (counit F).app K := by
  simp only [homotopyCounit, homotopyCounitComponent, DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Quotient.lift.isLift_hom,
    Functor.Homotopy.cochainIso, Functor.mapHomotopyCategoryFactors, Iso.trans_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Category.assoc, Iso.symm_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, Quotient.lift.isLift_inv,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.map_id,
    Functor.associator_hom_app, Category.comp_id, Category.id_comp]
  erw [Category.comp_id]
  erw [(derived F).map_id, Category.id_comp, Category.comp_id]
  rfl

end Universal

section Composition

variable {R : Type uR} [Ring R] [Small.{vR} R]
variable {A : Type uA} [Ring A] [Small.{vA} A]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{vR} R ⥤ ModuleCat.{vA} A) [F.Additive]
variable (G : ModuleCat.{vA} A ⥤ D) [G.Additive]
variable (H : ModuleCat.{vR} R ⥤ D) [H.Additive] (hcomp : H ≅ F ⋙ G)
variable (hAcyclic : ∀ K : CochainComplex (ModuleCat.{vR} R) ℤ,
  QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (ModuleCat.CellReplacement.augmentation
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (ModuleCat.CellReplacement.replacement K)))))

/-- On a complex, the comparison uses the specified second cell augmentation and its formal
inverse in the target derived category. -/
def compositionOnInput (K : CochainComplex (ModuleCat.{vR} R) ℤ) :
    (derived F ⋙ derived G).obj (DerivedCategory.Q.obj K) ≅
      (derived H).obj (DerivedCategory.Q.obj K) :=
  (derived G).mapIso ((fac F).app K) ≪≫
    (fac G).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (ModuleCat.CellReplacement.replacement K)) ≪≫
    Localization.isoOfHom (DerivedCategory.Q (C := D))
      (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (ModuleCat.CellReplacement.augmentation
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (ModuleCat.CellReplacement.replacement K))))
      (hAcyclic K) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)).app
        (ModuleCat.CellReplacement.replacement K)) ≪≫
    ((fac H).app K).symm

set_option backward.isDefEq.respectTransparency false in
/-- The displayed comparison is natural in the original complex. -/
theorem compositionOnInput_naturality
    {K L : CochainComplex (ModuleCat.{vR} R) ℤ} (f : K ⟶ L) :
    (DerivedCategory.Q ⋙ derived F ⋙ derived G).map f ≫
        (compositionOnInput F G H hcomp hAcyclic L).hom =
      (compositionOnInput F G H hcomp hAcyclic K).hom ≫
        (DerivedCategory.Q ⋙ derived H).map f := by
  let c := Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)
  let α := Functor.whiskerRight (fac F).hom (derived G) ≫
    Functor.whiskerLeft (ModuleCat.CellReplacement.functor R ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ)) (fac G).hom ≫
    Functor.whiskerLeft (ModuleCat.CellReplacement.functor R ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ))
      (Functor.whiskerRight (ModuleCat.CellReplacement.augmentationNatTrans (R := A))
        (ordinaryCochain G)) ≫
    Functor.whiskerLeft (ModuleCat.CellReplacement.functor R)
      (Functor.whiskerRight c.hom DerivedCategory.Q) ≫ (fac H).inv
  simpa only [α, c, compositionOnInput, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Localization.isoOfHom_hom, Category.comp_id, ordinaryCochain,
    Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.comp,
    ModuleCat.CellReplacement.functor, ModuleCat.CellReplacement.augmentationNatTrans,
    Category.id_comp, Category.assoc] using α.naturality f

/-- The actual cell-model composition comparison before localization descent. -/
def compositionOnCochains :
    DerivedCategory.Q ⋙ derived F ⋙ derived G ≅ DerivedCategory.Q ⋙ derived H :=
  NatIso.ofComponents (compositionOnInput F G H hcomp hAcyclic)
    (fun f ↦ compositionOnInput_naturality F G H hcomp hAcyclic f)

/-- Native localization descends both specified component maps. -/
def compositionIso : derived F ⋙ derived G ≅ derived H :=
  Localization.liftNatIso (DerivedCategory.Q (C := ModuleCat.{vR} R))
    (HomologicalComplex.quasiIso (ModuleCat.{vR} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ derived F ⋙ derived G) (DerivedCategory.Q ⋙ derived H)
    (derived F ⋙ derived G) (derived H) (compositionOnCochains F G H hcomp hAcyclic)

set_option backward.isDefEq.respectTransparency false in
/-- The descended composition comparison preserves the actual cochain counits. -/
theorem compositionIso_cochainCounit_app (K : CochainComplex (ModuleCat.{vR} R) ℤ) :
    (compositionIso F G H hcomp hAcyclic).hom.app (DerivedCategory.Q.obj K) ≫
        (counit H).app K =
      (derived G).map ((counit F).app K) ≫
        (counit G).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)).hom.app K) := by
  let f := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (ModuleCat.CellReplacement.augmentation K)
  let c := Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)
  calc
    _ = (derived G).map ((fac F).hom.app K) ≫
        (counit G).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (ModuleCat.CellReplacement.replacement K)) ≫
        DerivedCategory.Q.map (c.hom.app (ModuleCat.CellReplacement.replacement K)) ≫
        DerivedCategory.Q.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (ModuleCat.CellReplacement.augmentation K)) := by
      simp only [ordinaryCochain, compositionIso, compositionOnCochains,
        Localization.liftNatIso_hom, Localization.liftNatTrans_app,
        Localization.Lifting.compLeft_iso, Iso.refl_hom, NatTrans.id_app,
        NatIso.ofComponents_hom_app, compositionOnInput, Iso.trans_hom,
        Functor.mapIso_hom, Iso.app_hom, Localization.isoOfHom_hom, Iso.symm_hom,
        Iso.app_inv, Iso.refl_inv, Category.comp_id, Category.id_comp, counit,
        ModuleCat.CellReplacement.augmentationNatTrans, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.id_obj, Functor.comp_map,
        Functor.leftUnitor_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc, c]
      erw [Category.comp_id, Category.id_comp]
    _ = (derived G).map ((fac F).hom.app K) ≫
        (counit G).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (ModuleCat.CellReplacement.replacement K)) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        DerivedCategory.Q.map (c.hom.app K) := by
      rw [← DerivedCategory.Q.map_comp, ← c.hom.naturality
        (ModuleCat.CellReplacement.augmentation K), DerivedCategory.Q.map_comp]
      rfl
    _ = (derived G).map ((fac F).hom.app K) ≫
        (derived G).map (DerivedCategory.Q.map f) ≫
        (counit G).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map (c.hom.app K) := by
      erw [← reassoc_of% ((counit G).naturality f)]
    _ = _ := by
      simp only [ordinaryCochain, counit, ModuleCat.CellReplacement.augmentationNatTrans,
        NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_obj, Functor.comp_map,
        Functor.leftUnitor_hom_app, Category.assoc, Functor.map_comp, f, c]
      erw [(derived G).map_id, Category.id_comp, Category.id_comp]

omit [Small.{vR} R] [Small.{vA} A] in
set_option backward.isDefEq.respectTransparency false in
/-- The underived composition comparison on quotient objects is the specified cochain map. -/
theorem compositionToDerivedIso_inv_app_quotient (K : CochainComplex (ModuleCat.{vR} R) ℤ) :
    (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H hcomp).inv.app
        ((HomotopyCategory.quotient _ _).obj K) =
    DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)).hom.app K) := by
  change 𝟙 _ ≫ DerivedCategory.Q.map
    ((Functor.mapHomologicalComplexCompIso hcomp.symm (ComplexShape.up ℤ)).hom.app K) = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- The cell-model comparison preserves the iterated homotopy counit componentwise. -/
theorem compositionIso_homotopyCounit_app
    (K : HomotopyCategory (ModuleCat.{vR} R) (ComplexShape.up ℤ)) :
    (compositionIso F G H hcomp hAcyclic).hom.app (DerivedCategory.Qh.obj K) ≫
        (homotopyCounit H).app K =
      (derived G).map ((homotopyCounit F).app K) ≫
        (homotopyCounit G).app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H hcomp).inv.app K := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  change (compositionIso F G H hcomp hAcyclic).hom.app (DerivedCategory.Q.obj K) ≫
    (homotopyCounit H).app ((HomotopyCategory.quotient _ _).obj K) =
    (derived G).map ((homotopyCounit F).app ((HomotopyCategory.quotient _ _).obj K)) ≫
    (homotopyCounit G).app ((HomotopyCategory.quotient _ _).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
    (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H hcomp).inv.app
      ((HomotopyCategory.quotient _ _).obj K)
  have hh := homotopyCounit_app_quotient (F := H) K
  have hg := homotopyCounit_app_quotient (F := G)
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  rw [hh, hg, homotopyCounit_app_quotient F K,
    compositionToDerivedIso_inv_app_quotient F G H hcomp K]
  exact compositionIso_cochainCounit_app F G H hcomp hAcyclic K

/-- Transport the displayed comparison to the existing chosen total derived functors. -/
def compositionTotalLeftDerivedIso
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vR} R) (ComplexShape.up ℤ))]
    [(Functor.Homotopy.toDerived G).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vA} A) (ComplexShape.up ℤ))]
    [(Functor.Homotopy.toDerived H).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vR} R) (ComplexShape.up ℤ))] :
    Functor.LeftDerived.Homotopy.functor F ⋙ Functor.LeftDerived.Homotopy.functor G ≅
      Functor.LeftDerived.Homotopy.functor H :=
  Functor.isoWhiskerRight (totalLeftDerivedIso F).symm
      (Functor.LeftDerived.Homotopy.functor G) ≪≫
    Functor.isoWhiskerLeft (derived F) (totalLeftDerivedIso G).symm ≪≫
    compositionIso F G H hcomp hAcyclic ≪≫ totalLeftDerivedIso H

/- The specified cell comparison is compatible with the canonical iterated counit.

This is the counit equation needed when transporting the universal witness for the displayed
cell model to the public total-left-derived composite.  The equation is kept as a named
proposition so callers cannot replace it by an arbitrary isomorphism between functors. -/
set_option backward.isDefEq.respectTransparency false in
theorem compositionIso_counit
    (F : ModuleCat.{vR} R ⥤ ModuleCat.{vA} A) [F.Additive]
    (G : ModuleCat.{vA} A ⥤ D) [G.Additive]
    (H : ModuleCat.{vR} R ⥤ D) [H.Additive] (hcomp : H ≅ F ⋙ G)
    (hAcyclic : ∀ K : CochainComplex (ModuleCat.{vR} R) ℤ,
      QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (ModuleCat.CellReplacement.augmentation
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (ModuleCat.CellReplacement.replacement K)))))
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vR} R) (ComplexShape.up ℤ))]
    [(Functor.Homotopy.toDerived G).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vA} A) (ComplexShape.up ℤ))]
    [(Functor.Homotopy.toDerived H).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{vR} R) (ComplexShape.up ℤ))] :
    Functor.whiskerLeft (DerivedCategory.Qh (C := ModuleCat.{vR} R))
        ((Functor.isoWhiskerRight (totalLeftDerivedIso F).symm
            (Functor.LeftDerived.Homotopy.functor G) ≪≫
          Functor.isoWhiskerLeft (derived F) (totalLeftDerivedIso G).symm ≪≫
          compositionIso F G H hcomp hAcyclic)).hom ≫
      homotopyCounit H =
      Functor.LeftDerived.Homotopy.Composition.counit G F ≫
        (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H hcomp).inv := by
  ext K
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  rw [compositionIso_homotopyCounit_app F G H hcomp hAcyclic]
  erw [← reassoc_of% ((totalLeftDerivedIso G).inv.naturality ((homotopyCounit F).app K))]
  erw [totalLeftDerivedIso_inv_homotopyCounit_app_assoc,
    ← (Functor.LeftDerived.Homotopy.functor G).map_comp_assoc,
    totalLeftDerivedIso_inv_homotopyCounit_app]
  simp only [Iso.trans_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp]
  erw [Category.id_comp, Category.id_comp]

end Composition

end CategoryTheory.Functor.ModuleCatCellModel

namespace CochainComplex.IsKProjective

universe uC vC

open CategoryTheory ComplexShape

/- A left adjoint preserves K-projectives when its right adjoint preserves acyclic complexes. -/
theorem map_of_adjunction
    {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [Abelian C] [Abelian D]
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive] (adj : F ⊣ G)
    (hG : ∀ M : CochainComplex D ℤ, M.Acyclic →
      ((G.mapHomologicalComplex (up ℤ)).obj M).Acyclic)
    (P : CochainComplex C ℤ) [P.IsKProjective] :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (up ℤ)).obj P) := by
  apply (isKProjective_iff_leftOrthogonal _).mpr
  intro M a hM
  obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  have hM' : M.Acyclic :=
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic M).mp hM
  let adjh := Adjunction.mapHomotopyCategoryAdjunction adj
  apply (adjh.homEquiv
    ((HomotopyCategory.quotient C (up ℤ)).obj P)
    ((HomotopyCategory.quotient D (up ℤ)).obj M)).injective
  calc
    _ = 0 := (leftOrthogonal P) _
      ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr (hG M hM'))
    _ = _ := (adjh.homAddEquiv_zero _ _).symm

end CochainComplex.IsKProjective
