module

public import ReasLib.AlgebraicGeometry.Correspondence.Graded
public import ReasLib.AlgebraicGeometry.Correspondence.Category.Linear

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.Graded

variable {k : Type u} [Field k]

/-- Compatibility name for the canonical degree-zero correspondence category. -/
abbrev DegreeZero (k : Type u) [Field k] := Correspondence.Category k

namespace DegreeZero

/-- The same geometric object, viewed in the total correspondence category. -/
def obj (X : DegreeZero k) : Graded k := X

/-- View a total correspondence object in the canonical degree-zero category. -/
def mk (X : Graded k) : DegreeZero k := X

/-- Composition is the canonical composition of degree-zero correspondences. -/
abbrev comp {X Y Z : DegreeZero k} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  Correspondence.correspondenceComp f g

/-- The identity is the canonical diagonal correspondence. -/
abbrev identity (X : DegreeZero k) : X ⟶ X := Correspondence.correspondenceId X

/-- The degree-zero category structure is owned by `Correspondence.Category`. -/
abbrev category : CategoryTheory.Category (DegreeZero k) := Correspondence.instCategory

/-- Compatibility name for the canonical category instance; no second instance is registered. -/
abbrev instCategory : CategoryTheory.Category (DegreeZero k) := Correspondence.instCategory

/-- Compatibility name for the canonical preadditive instance. -/
abbrev instPreadditive : Preadditive (DegreeZero k) := Correspondence.instPreadditive

/-- Compatibility name for the canonical rational-linear instance. -/
abbrev instLinear : Linear ℚ (DegreeZero k) := Correspondence.instLinear

end DegreeZero

/-- The direct degree-zero Hom representation is canonically linearly equivalent to the homogeneous space. -/
def degreeZeroHomEquiv (X Y : DegreeZero k) : (X ⟶ Y) ≃ₗ[ℚ] Graded.Homogeneous X.obj Y.obj 0 where
  toFun f := f
  invFun c := c
  left_inv := by intro f; rfl
  right_inv := by intro c; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The degree-zero Hom equivalence evaluates to the underlying correspondence. -/
theorem degreeZeroHomEquiv_apply (X Y : DegreeZero k) (f : X ⟶ Y) :
    degreeZeroHomEquiv X Y f = f := rfl

end AlgebraicGeometry.Correspondence.Graded
