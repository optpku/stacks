module

public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # Left-derived models from a specified augmented replacement

This is the replacement-independent form of the localization construction in
`Functor.CellModel`. The input is an actual functor `P`, an augmentation `π`, its
membership in the class being localized, and inversion and acyclicity laws for
the functor being derived. No derived functor or universal witness is an input.

The localization and its computation comparison are `Localization.lift` and
`Localization.fac`, as in `CellModel`. All universal maps are reused from
`LeftDerived.Deformation`. The cochain specialization takes actual
quasi-isomorphisms; establishing these laws for represented-cell resolutions
is separate from this construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uC vC uD vD uH vH w

namespace CategoryTheory.Functor.AugmentedReplacementModel

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (P : C ⥤ C) (π : P ⟶ 𝟭 C) (hπ : ∀ A, W (π.app A))
  (F : C ⥤ H) (hF : W.IsInvertedBy (P ⋙ F))

/-- Localize the specified replacement followed by `F`. -/
def derived : D ⥤ H :=
  Localization.lift (P ⋙ F) hF L

/-- The native computation comparison on the original input category. -/
def fac : L ⋙ derived L W P F hF ≅ P ⋙ F :=
  Localization.fac (P ⋙ F) hF L

/-- Evaluate the derived functor by applying `F` to the specified replacement. -/
def computationIso (A : C) :
    (derived L W P F hF).obj (L.obj A) ≅ F.obj (P.obj A) :=
  (fac L W P F hF).app A

/-- The computation isomorphism intertwines the actual replacement maps. -/
@[reassoc]
theorem computationIso_hom_naturality {A B : C} (a : A ⟶ B) :
    (derived L W P F hF).map (L.map a) ≫ (computationIso L W P F hF B).hom =
      (computationIso L W P F hF A).hom ≫ F.map (P.map a) :=
  (fac L W P F hF).hom.naturality a

/-- The augmentation comparison is the computation map followed by `F(π)`. -/
def counit : L ⋙ derived L W P F hF ⟶ F :=
  LeftDerived.Deformation.counit L P π F (derived L W P F hF) (fac L W P F hF)

@[simp]
theorem counit_app (A : C) :
    (counit L W P π F hF).app A =
      (computationIso L W P F hF A).hom ≫ F.map (π.app A) := by
  change (computationIso L W P F hF A).hom ≫
    (F.map (π.app A) ≫ 𝟙 (F.obj A)) = _
  exact congrArg (fun t => (computationIso L W P F hF A).hom ≫ t)
    (Category.comp_id (F.map (π.app A)))

/-- The image of the specified augmentation in the localization. -/
def inputAugmentationIso (A : C) : L.obj (P.obj A) ≅ L.obj A :=
  Localization.isoOfHom L W (π.app A) (hπ A)

/-- The universal extension map on an original input: reverse the localized augmentation,
evaluate the comparison on the replacement, then reverse the computation comparison. -/
def extensionLiftOnInput (G : D ⥤ H) (β : L ⋙ G ⟶ F) (A : C) :
    G.obj (L.obj A) ⟶ (derived L W P F hF).obj (L.obj A) :=
  LeftDerived.Deformation.extensionLiftOnInput L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) G β A

theorem extensionLiftOnInput_eq (G : D ⥤ H) (β : L ⋙ G ⟶ F) (A : C) :
    extensionLiftOnInput L W P π hπ F hF G β A =
      G.map (inputAugmentationIso L W P π hπ A).inv ≫
        β.app (P.obj A) ≫ (computationIso L W P F hF A).inv := rfl

/-- Descend those same extension maps through the localization. -/
def extensionLift (G : D ⥤ H) (β : L ⋙ G ⟶ F) : G ⟶ derived L W P F hF :=
  LeftDerived.Deformation.extensionLift L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) G β

/-- The descended extension map has the displayed augmentation formula. -/
@[simp]
theorem extensionLift_app (G : D ⥤ H) (β : L ⋙ G ⟶ F) (A : C) :
    (extensionLift L W P π hπ F hF G β).app (L.obj A) =
      extensionLiftOnInput L W P π hπ F hF G β A := by
  simp [extensionLift, LeftDerived.Deformation.extensionLift, extensionLiftOnInput,
    Localization.liftNatTrans_app]

/-- The specified universal lift recovers the supplied comparison. -/
theorem extensionLift_fac (G : D ⥤ H) (β : L ⋙ G ⟶ F) :
    whiskerLeft L (extensionLift L W P π hπ F hF G β) ≫
      counit L W P π F hF = β :=
  LeftDerived.Deformation.extensionLift_fac L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) G β

variable (hAug : ∀ A, IsIso (F.map (π.app (P.obj A))))

/-- The existing deformation terminal witness, with the actual native localization. -/
def terminalWitness :
    (RightExtension.mk (derived L W P F hF) (counit L W P π F hF)).IsUniversal :=
  LeftDerived.Deformation.terminalWitness L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) hAug

include hπ hAug in
/-- The augmentation counit exhibits the constructed localization as left derived. -/
theorem isLeftDerived :
    (derived L W P F hF).IsLeftDerivedFunctor (counit L W P π F hF) W :=
  LeftDerived.Deformation.isLeftDerived L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) hAug

/-- The explicit derived model, constructed from replacement data and its laws. -/
def model : LeftDerived.Model F L W where
  functor := derived L W P F hF
  counit := counit L W P π F hF
  isLeftDerived := isLeftDerived L W P π hπ F hF hAug

include hAug in
/-- Uniqueness of the specified extension map, exposed without choosing a universal arrow. -/
theorem extensionLift_unique (G : D ⥤ H) (β : L ⋙ G ⟶ F)
    (α : G ⟶ derived L W P F hF)
    (hα : whiskerLeft L α ≫ counit L W P π F hF = β) :
    α = extensionLift L W P π hπ F hF G β := by
  have h := LeftDerived.Deformation.terminalExtensionLift_unique L W P π hπ F
    (derived L W P F hF) (fac L W P F hF) hAug (RightExtension.mk G β)
    (CostructuredArrow.homMk α hα)
  exact congrArg (fun m => m.left) h

namespace Cochain

variable {A : Type uC} [Category.{vC} A] [Abelian A] [HasDerivedCategory.{w} A]
  (P : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (π : P ⟶ 𝟭 _)
  (hπ : ∀ K, HomologicalComplex.quasiIso A (ComplexShape.up ℤ) (π.app K))
  (F : CochainComplex A ℤ ⥤ H)
  (hF : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy (P ⋙ F))
  (hAug : ∀ K, IsIso (F.map (π.app (P.obj K))))

/-- Apply the general construction to actual quasi-isomorphisms of unbounded cochains.
`F` may in particular be a degreewise functor followed by target derived localization. -/
def model : LeftDerived.Model F (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
  AugmentedReplacementModel.model DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) P π hπ F hF hAug

/-- Object computation for the cochain model. -/
def computationIso (K : CochainComplex A ℤ) :
    (model P π hπ F hF hAug).functor.obj (DerivedCategory.Q.obj K) ≅ F.obj (P.obj K) :=
  AugmentedReplacementModel.computationIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) P F hF K

@[simp]
theorem counit_app (K : CochainComplex A ℤ) :
    (model P π hπ F hF hAug).counit.app K =
      (computationIso P π hπ F hF hAug K).hom ≫ F.map (π.app K) :=
  AugmentedReplacementModel.counit_app DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) P π F hF K

end Cochain

end CategoryTheory.Functor.AugmentedReplacementModel
