module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.ChowMotive.Additive

@[expose] public section

open CategoryTheory.Limits

universe u

#check
  (ChowMotive.instHasFiniteBiproducts :
    ∀ (k : Type u) [Field k],
      HasFiniteBiproducts
        (CategoryTheory.Idempotents.Karoubi
        (AlgebraicGeometry.Correspondence.GradedCategory k)))
