module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.AlgebraicGeometry.Correspondence.Category

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- Degree-zero rational Chow correspondences form a preadditive category. -/
instance instPreadditive : Preadditive (Category k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Rational X.scheme Y.scheme 0))
  add_comp := by
    intro X Y Z f₁ f₂ g
    letI : AddCommGroup (X ⟶ Y) :=
      inferInstanceAs (AddCommGroup (Rational X.scheme Y.scheme 0))
    letI : AddCommGroup (Y ⟶ Z) :=
      inferInstanceAs (AddCommGroup (Rational Y.scheme Z.scheme 0))
    letI : AddCommGroup (X ⟶ Z) :=
      inferInstanceAs (AddCommGroup (Rational X.scheme Z.scheme 0))
    change Correspondence.composition X.scheme Y.scheme Z.scheme 0 0
        (f₁ + f₂) g =
      Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f₁ g +
        Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f₂ g
    simp only [map_add, LinearMap.add_apply]
  comp_add := by
    intro X Y Z f g₁ g₂
    letI : AddCommGroup (X ⟶ Y) :=
      inferInstanceAs (AddCommGroup (Rational X.scheme Y.scheme 0))
    letI : AddCommGroup (Y ⟶ Z) :=
      inferInstanceAs (AddCommGroup (Rational Y.scheme Z.scheme 0))
    letI : AddCommGroup (X ⟶ Z) :=
      inferInstanceAs (AddCommGroup (Rational X.scheme Z.scheme 0))
    change Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f
        (g₁ + g₂) =
      Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f g₁ +
        Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f g₂
    exact map_add (Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f) g₁ g₂

/-- Degree-zero rational Chow correspondences form a `ℚ`-linear category. -/
instance instLinear : Linear ℚ (Category k) where
  homModule := fun X Y ↦ inferInstanceAs (Module ℚ (Rational X.scheme Y.scheme 0))
  smul_comp := by
    intro X Y Z a f g
    letI : Module ℚ (X ⟶ Y) :=
      inferInstanceAs (Module ℚ (Rational X.scheme Y.scheme 0))
    letI : Module ℚ (Y ⟶ Z) :=
      inferInstanceAs (Module ℚ (Rational Y.scheme Z.scheme 0))
    letI : Module ℚ (X ⟶ Z) :=
      inferInstanceAs (Module ℚ (Rational X.scheme Z.scheme 0))
    change Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 (a • f) g =
      a • Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f g
    simp only [map_smul, LinearMap.smul_apply]
  comp_smul := by
    intro X Y Z f a g
    letI : Module ℚ (X ⟶ Y) :=
      inferInstanceAs (Module ℚ (Rational X.scheme Y.scheme 0))
    letI : Module ℚ (Y ⟶ Z) :=
      inferInstanceAs (Module ℚ (Rational Y.scheme Z.scheme 0))
    letI : Module ℚ (X ⟶ Z) :=
      inferInstanceAs (Module ℚ (Rational X.scheme Z.scheme 0))
    change Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f (a • g) =
      a • Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f g
    exact map_smul (Correspondence.composition X.scheme Y.scheme Z.scheme 0 0 f) a g

end AlgebraicGeometry.Correspondence
