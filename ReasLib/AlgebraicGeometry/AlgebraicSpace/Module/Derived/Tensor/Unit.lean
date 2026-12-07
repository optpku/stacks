module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.StructureSheaf

/-! # The left unit map for derived tensor of étale modules -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory
open CategoryTheory.Functor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}}

/-- The derived tensor bifunctor computed by functorial cell replacements of both factors. -/
def tensorBifunctor (X : AlgebraicSpace S) :
    ModuleDerived X × ModuleDerived X ⥤ ModuleDerived X :=
  Modules.CellTensor.derived X

/-- The canonical map from the derived tensor of the degree-zero structure sheaf with a
derived module to that module, induced by the cell-model counit and the cochain left unitor. -/
def tensorLeftUnitor {X : AlgebraicSpace S} (K : ModuleDerived X) :
    (tensorBifunctor X).obj ((DerivedQCoh.structureSheaf X).obj, K) ⟶ K :=
  (tensorBifunctor X).map
      (Prod.mkHom (𝟙 (DerivedQCoh.structureSheaf X).obj)
        (DerivedCategory.Q.objObjPreimageIso K).inv) ≫
    (tensorBifunctor X).map
      (Prod.mkHom
        ((DerivedCategory.quotientCompQhIso X.Modules).inv.app
          (tensorUnit (CochainComplex X.Modules ℤ)))
        ((DerivedCategory.quotientCompQhIso X.Modules).inv.app
          (DerivedCategory.Q.objPreimage K))) ≫
    (Modules.CellTensor.model X).counit.app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
          (tensorUnit (CochainComplex X.Modules ℤ)),
        (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
          (DerivedCategory.Q.objPreimage K)) ≫
    (DerivedTensor.Bifunctor.sourceFunctorObjIso
      (tensorUnit (CochainComplex X.Modules ℤ)) (DerivedCategory.Q.objPreimage K)).hom ≫
    DerivedCategory.Q.map (leftUnitor (DerivedCategory.Q.objPreimage K)).hom ≫
    (DerivedCategory.Q.objObjPreimageIso K).hom

/-- The left unit map is the cell-model counit followed by the localized cochain left unitor,
transported along the canonical comparisons for the chosen complex representative. -/
theorem tensorLeftUnitor_eq {X : AlgebraicSpace S} (K : ModuleDerived X) :
    tensorLeftUnitor K =
      (tensorBifunctor X).map
          (Prod.mkHom (𝟙 (DerivedQCoh.structureSheaf X).obj)
            (DerivedCategory.Q.objObjPreimageIso K).inv) ≫
        (tensorBifunctor X).map
          (Prod.mkHom
            ((DerivedCategory.quotientCompQhIso X.Modules).inv.app
              (tensorUnit (CochainComplex X.Modules ℤ)))
            ((DerivedCategory.quotientCompQhIso X.Modules).inv.app
              (DerivedCategory.Q.objPreimage K))) ≫
        (Modules.CellTensor.model X).counit.app
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
              (tensorUnit (CochainComplex X.Modules ℤ)),
            (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
              (DerivedCategory.Q.objPreimage K)) ≫
        (DerivedTensor.Bifunctor.sourceFunctorObjIso
          (tensorUnit (CochainComplex X.Modules ℤ)) (DerivedCategory.Q.objPreimage K)).hom ≫
        DerivedCategory.Q.map (leftUnitor (DerivedCategory.Q.objPreimage K)).hom ≫
        (DerivedCategory.Q.objObjPreimageIso K).hom :=
  rfl

/-- The cell-model counit on complexes, with both inputs localized by `Q`. -/
private def tensorUnitCochainCounit {X : AlgebraicSpace S} :
    (DerivedCategory.Q (C := X.Modules)).prod DerivedCategory.Q ⋙ tensorBifunctor X ⟶
      Modules.CellTensor.ordinary X :=
  (isoWhiskerRight (Modules.CellTensor.localizationIso X) (tensorBifunctor X)).inv ≫
    (Functor.associator (Modules.CellTensor.quotient X)
      DerivedTensor.Bifunctor.localization (tensorBifunctor X)).hom ≫
    whiskerLeft (Modules.CellTensor.quotient X) (Modules.CellTensor.model X).counit ≫
    (Modules.CellTensor.ordinaryIso X).hom

/-- The left unit comparison before descent is the cell counit followed by the
ordinary cochain left unitor. -/
private def tensorLeftUnitorOnComplex {X : AlgebraicSpace S} :
    DerivedCategory.Q ⋙
        (Functor.curry.obj (tensorBifunctor X)).obj (DerivedQCoh.structureSheaf X).obj ⟶
      DerivedCategory.Q where
  app K := (tensorUnitCochainCounit (X := X)).app
      (tensorUnit (CochainComplex X.Modules ℤ), K) ≫
    (DerivedCategory.Q (C := X.Modules)).map (leftUnitor K).hom
  naturality {K L} f := by
    have h := (tensorUnitCochainCounit (X := X)).naturality
      (Prod.mkHom (𝟙 (tensorUnit (CochainComplex X.Modules ℤ))) f)
    have hu := congrArg (DerivedCategory.Q (C := X.Modules)).map
      (leftUnitor_naturality f)
    simp only [Functor.map_comp] at hu
    simp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Functor.map_id] at h
    change (tensorBifunctor X).map
        (Prod.mkHom (𝟙 (DerivedCategory.Q.obj (tensorUnit (CochainComplex X.Modules ℤ))))
          (DerivedCategory.Q.map f)) ≫ _ = _
    rw [← Category.assoc, h, Category.assoc]
    simpa only [Modules.CellTensor.ordinary, Functor.comp_map,
      MonoidalCategory.tensor_map, MonoidalCategory.id_tensorHom, Category.assoc] using congrArg
        (fun k => (tensorUnitCochainCounit (X := X)).app
          (tensorUnit (CochainComplex X.Modules ℤ), K) ≫ k) hu

/-- Descent of the specified cochain unit comparison along quasi-isomorphisms. -/
private def tensorLeftUnitorNatTrans {X : AlgebraicSpace S} :
    (Functor.curry.obj (tensorBifunctor X)).obj (DerivedQCoh.structureSheaf X).obj ⟶
      𝟭 (ModuleDerived X) := by
  let F := (Functor.curry.obj (tensorBifunctor X)).obj (DerivedQCoh.structureSheaf X).obj
  let W := HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)
  letI : Localization.Lifting DerivedCategory.Q W (DerivedCategory.Q ⋙ F) F :=
    ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q W DerivedCategory.Q
      (𝟭 (ModuleDerived X)) := ⟨Functor.rightUnitor _⟩
  exact Localization.liftNatTrans DerivedCategory.Q W (DerivedCategory.Q ⋙ F)
    DerivedCategory.Q F (𝟭 _) tensorLeftUnitorOnComplex

private theorem tensorLeftUnitorNatTrans_app_Q {X : AlgebraicSpace S}
    (K : CochainComplex X.Modules ℤ) :
    (tensorLeftUnitorNatTrans (X := X)).app (DerivedCategory.Q.obj K) =
      (tensorLeftUnitorOnComplex (X := X)).app K := by
  simp [tensorLeftUnitorNatTrans, Localization.liftNatTrans_app, Category.comp_id]

/-- The original representative formula is the component of the descended unit map. -/
private theorem tensorLeftUnitorNatTrans_app {X : AlgebraicSpace S} (K : ModuleDerived X) :
    (tensorLeftUnitorNatTrans (X := X)).app K = tensorLeftUnitor K := by
  let e := DerivedCategory.Q.objObjPreimageIso K
  have h := (tensorLeftUnitorNatTrans (X := X)).naturality e.hom
  simp only [Functor.id_map] at h
  have ht : (tensorLeftUnitorNatTrans (X := X)).app K =
      ((Functor.curry.obj (tensorBifunctor X)).obj (DerivedQCoh.structureSheaf X).obj).map
          e.inv ≫ (tensorLeftUnitorNatTrans (X := X)).app
            (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K)) ≫ e.hom := by
    rw [← h, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [ht, tensorLeftUnitorNatTrans_app_Q]
  simp only [tensorLeftUnitorOnComplex, tensorUnitCochainCounit, tensorLeftUnitor,
    NatTrans.comp_app, isoWhiskerRight_inv, whiskerRight_app,
    Functor.associator_hom_app, whiskerLeft_app, Modules.CellTensor.localizationIso,
    Modules.CellTensor.ordinaryIso, NatIso.ofComponents_inv_app,
    NatIso.ofComponents_hom_app, Category.id_comp,
    Functor.curry_obj_obj_map, Category.assoc]
  rfl

/-- Naturality of the canonical cell-model left unit map. -/
theorem tensorLeftUnitor_naturality {X : AlgebraicSpace S} {K L : ModuleDerived X}
    (f : K ⟶ L) :
    (tensorBifunctor X).map (Prod.mkHom (𝟙 (DerivedQCoh.structureSheaf X).obj) f) ≫
        tensorLeftUnitor L = tensorLeftUnitor K ≫ f := by
  simpa only [tensorLeftUnitorNatTrans_app, Functor.id_map,
    Functor.curry_obj_obj_map, Functor.curry_obj_obj_obj] using
    (tensorLeftUnitorNatTrans (X := X)).naturality f

/-- Derived tensor with the degree-zero structure sheaf has an invertible canonical left
unit map. -/
instance tensorLeftUnitor_isIso {X : AlgebraicSpace S} (K : ModuleDerived X) :
    IsIso (tensorLeftUnitor K) := sorry

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
