module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cochain Comparison for Homotopy-to-Derived Functors

This file compares the homotopy-to-derived functor after the homotopy quotient with direct
termwise application followed by derived localization.  The comparison is variance-neutral and
is shared by total right and left derived functors.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe uA vA uB vB

namespace CategoryTheory.Functor.Homotopy

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory B]

/-- Applying an additive functor after the homotopy quotient agrees with applying it termwise
and then localizing the resulting cochain complex. -/
@[stacks 05S3]
noncomputable def cochainIso (F : A ⥤ B) [F.Additive] :
    HomotopyCategory.quotient A (up ℤ) ⋙ Homotopy.toDerived F ≅
      F.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex B ℤ ⥤ DerivedCategory B) :=
  (Functor.associator
      (HomotopyCategory.quotient A (up ℤ))
      (F.mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory B (up ℤ) ⥤ DerivedCategory B)).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryFactors F (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory B (up ℤ) ⥤ DerivedCategory B) ≪≫
    Functor.associator
      (F.mapHomologicalComplex (up ℤ))
      (HomotopyCategory.quotient B (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory B (up ℤ) ⥤ DerivedCategory B) ≪≫
    Functor.isoWhiskerLeft
      (F.mapHomologicalComplex (up ℤ))
      (DerivedCategory.quotientCompQhIso B)

variable [HasZeroObject A]

/-- Applying an additive functor to a single object in the homotopy category
and then localizing agrees with the corresponding single object in the target
derived category. -/
@[stacks 015A]
noncomputable def singleIso (F : A ⥤ B) [F.Additive] (n : ℤ) :
    HomotopyCategory.singleFunctor A n ⋙ Homotopy.toDerived F ≅
      F ⋙ DerivedCategory.singleFunctor B n :=
  Functor.isoWhiskerRight
      (HomotopyCategory.singleFunctorPostcompQuotientIso A n)
      (Homotopy.toDerived F) ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.singleFunctor A n)
        (cochainIso F) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight
            (HomologicalComplex.singleMapHomologicalComplex
              F (ComplexShape.up ℤ) n)
            DerivedCategory.Q ≪≫
          Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft F
              (DerivedCategory.singleFunctorIsoCompQ B n).symm

namespace singleIso

/-- Naturality of the forward homotopy-to-derived single-object comparison. -/
@[reassoc (attr := simp), stacks 015A "single-object comparison naturality"]
theorem hom_naturality (F : A ⥤ B) [F.Additive] (n : ℤ)
    {X Y : A} (f : X ⟶ Y) :
    (HomotopyCategory.singleFunctor A n ⋙ Homotopy.toDerived F).map f ≫
        (singleIso F n).hom.app Y =
      (singleIso F n).hom.app X ≫
        (F ⋙ DerivedCategory.singleFunctor B n).map f := sorry

/-- Naturality of the inverse homotopy-to-derived single-object comparison. -/
@[reassoc (attr := simp), stacks 015A "single-object comparison naturality"]
theorem inv_naturality (F : A ⥤ B) [F.Additive] (n : ℤ)
    {X Y : A} (f : X ⟶ Y) :
    (F ⋙ DerivedCategory.singleFunctor B n).map f ≫
        (singleIso F n).inv.app Y =
      (singleIso F n).inv.app X ≫
        (HomotopyCategory.singleFunctor A n ⋙ Homotopy.toDerived F).map f := sorry

end singleIso


end CategoryTheory.Functor.Homotopy

namespace CategoryTheory.Functor

section Coproducts

universe t wA wB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- An exact functor preserving a prescribed shape of coproducts induces a functor preserving
that shape on derived categories, provided these coproducts are exact in both abelian categories.
The proof uses coproducts of representative complexes and the canonical localization comparison.
-/
theorem mapDerivedCategory_preservesCoproductsOfShape
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (I : Type t) [HasCoproductsOfShape I A] [HasExactColimitsOfShape (Discrete I) A]
    [HasCoproductsOfShape I B] [HasExactColimitsOfShape (Discrete I) B]
    [PreservesColimitsOfShape (Discrete I) F] :
    PreservesColimitsOfShape (Discrete I) F.mapDerivedCategory := by
  classical
  letI : PreservesColimitsOfShape (Discrete I)
      (F.mapHomologicalComplex (up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦
      inferInstanceAs (PreservesColimitsOfShape (Discrete I)
        (HomologicalComplex.eval A (up ℤ) n ⋙ F)))
  letI : PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := B)) :=
    preservesColimitsOfShape_of_discrete _
  letI : ∀ X : I → DerivedCategory A,
      PreservesColimit (Discrete.functor X) F.mapDerivedCategory := by
    intro X
    let K : I → CochainComplex A ℤ := fun i ↦ DerivedCategory.Q.objPreimage (X i)
    let eK := fun i ↦ DerivedCategory.Q.objObjPreimageIso (X i)
    letI : PreservesColimit (Discrete.functor K)
        (DerivedCategory.Q ⋙ F.mapDerivedCategory) :=
      preservesColimit_of_natIso (Discrete.functor K) F.mapDerivedCategoryFactors.symm
    let hc := colimit.isColimit (Discrete.functor K)
    letI : PreservesColimit (Discrete.functor K ⋙ DerivedCategory.Q) F.mapDerivedCategory :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves DerivedCategory.Q hc)
        (isColimitOfPreserves (DerivedCategory.Q ⋙ F.mapDerivedCategory) hc)
    exact preservesColimit_of_iso_diagram F.mapDerivedCategory
      (show Discrete.functor K ⋙ DerivedCategory.Q ≅ Discrete.functor X from
        Discrete.natIso fun i ↦ eK i.as)
  exact preservesColimitsOfShape_of_discrete _

end Coproducts

end CategoryTheory.Functor
