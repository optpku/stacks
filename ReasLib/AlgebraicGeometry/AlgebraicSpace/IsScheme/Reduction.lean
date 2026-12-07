module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The canonical reduction inclusion is a general thickening. -/
instance isThickening_reductionι {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsThickening (reductionι X) where
  toIsClosedImmersion := (reduction_spec X).2.1
  toSurjective := ⟨(reduction_spec X).2.2⟩

namespace IsScheme

/-- Realize the canonical reduction thickening by a scheme morphism, with its
comparison square over the original base. -/
theorem exists_scheme_realization_of_reduction {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsScheme (reduction X)] :
    ∃ (T T' : Over S) (j : T ⟶ T') (e : reduction X ≅ ofOver T) (a : ofOver T' ≅ X),
      e.hom ≫ ofOverMap j ≫ a.hom = reductionι X :=
  exists_scheme_realization_of_thickening (reductionι X)

/-- An algebraic space whose reduction is a scheme is itself a scheme. -/
instance (priority := 100) of_reduction {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsScheme (reduction X)] : IsScheme X :=
  of_thickening (reductionι X)

end IsScheme

end AlgebraicGeometry.AlgebraicSpace
