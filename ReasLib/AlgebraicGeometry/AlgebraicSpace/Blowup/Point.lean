module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.UniversalProperty

/-!
# Blowing up a decent algebraic space at a closed point

A closed point of a decent algebraic space is represented by its residue-field
closed immersion. Blowing up at that point means blowing up along this closed
subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

/-- The closed subspace of a decent algebraic space cut out by the residue-field
closed immersion representing a closed point. -/
noncomputable def ofClosedPoint {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) : ClosedSubspace X :=
  { X := ofOver (FieldValuedPoint.residuePoint x).overObj
    ι := X.fromSpecResidueField x
    isClosedImmersion := isClosedImmersion_fromSpecResidueField hx }

/-- The inclusion of the residue-field closed subspace is the residue-field
morphism `fromSpecResidueField`. -/
theorem ofClosedPoint_ι {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :
    (ofClosedPoint x hx).ι = X.fromSpecResidueField x :=
  sorry

/-- The residue-field closed subspace is the closed immersion representing the
given closed point. -/
theorem ofClosedPoint_spec {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :
    IsClosedImmersion (ofClosedPoint x hx).ι ∧
      (ofClosedPoint x hx).ι = X.fromSpecResidueField x ∧
      Points.mk (FieldValuedPoint.residuePoint x) = x :=
  sorry

end ClosedSubspace

namespace Blowup

/-- The blowing up of a decent algebraic space at a closed point is the blowing
up along the residue-field closed subspace representing that point. -/
abbrev atPoint {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :=
  Blowup.along (ClosedSubspace.ofClosedPoint x hx)

/-- Blowing up at a closed point is blowing up along the residue-field closed
subspace of that point. -/
theorem atPoint_eq {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :
    atPoint x hx = Blowup.along (ClosedSubspace.ofClosedPoint x hx) :=
  rfl

/-- The blowup at a prescribed closed point exists. Decency suffices; local
Noetherianity additionally implies properness (Stacks 0BHE). This
is a proposition about the existing Rees-Proj presentation type and does not
select a presentation from an unproved existence statement. -/
theorem atPoint_nonempty {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :
    Nonempty (atPoint x hx) :=
  sorry

/-- Every Rees-Proj presentation of the blowup at a closed point satisfies the
blowup universal property for the residue-field closed subspace. -/
theorem isBlowup_atPoint {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) (π : atPoint x hx) :
    IsBlowup (alongHom (ClosedSubspace.ofClosedPoint x hx) π)
      (ClosedSubspace.ofClosedPoint x hx) :=
  isBlowup_along (ClosedSubspace.ofClosedPoint x hx) π

/-- There is a blowup morphism at every closed point of a decent algebraic
space, with the center and universal property specified by Stacks 0BHE. -/
theorem exists_isBlowup_atPoint {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]
    (x : Points X) (hx : x ∈ closedPoints (Points X)) :
    ∃ (X' : AlgebraicSpace S) (f : X' ⟶ X),
      IsBlowup f (ClosedSubspace.ofClosedPoint x hx) := by
  obtain ⟨π⟩ := atPoint_nonempty x hx
  exact ⟨alongSpace (ClosedSubspace.ofClosedPoint x hx) π,
    alongHom (ClosedSubspace.ofClosedPoint x hx) π, isBlowup_atPoint x hx π⟩

end Blowup

end AlgebraicGeometry.AlgebraicSpace
