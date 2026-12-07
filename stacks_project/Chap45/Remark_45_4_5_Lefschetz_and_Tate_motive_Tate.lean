module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.ChowMotive.Tate

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped CategoryTheory.MonoidalCategory

universe u

#check (ChowMotive.Tate.rightInverseIso :
  ∀ (k : Type u) [Field k] (n : ℤ),
    ChowMotive.tateTwist (SchemeOverField.point k) n ⊗
        ChowMotive.tateTwist (SchemeOverField.point k) (-n) ≅
      𝟙_ (CategoryTheory.Idempotents.Karoubi
        (AlgebraicGeometry.Correspondence.GradedCategory k)))
