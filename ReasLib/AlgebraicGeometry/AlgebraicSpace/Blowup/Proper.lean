module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.UniversalProperty

/-!
# Properness of blowups of algebraic spaces

The blowup morphism in a finite-type quasi-coherent ideal sheaf is proper.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A blowup in a closed subspace with finite-type ideal sheaf is proper.
This only requires the effective-Cartier universal property of the given
morphism, with no chosen relative-Proj or twisting data. -/
theorem proper_of_isBlowup {S : Scheme.{u}} {X X' : AlgebraicSpace S}
    (f : X' ⟶ X) (Z : ClosedSubspace X) [IsBlowup f Z]
    [Z.idealSheaf.toModule.IsFiniteType] : Proper f :=
  sorry

/-- Properness of a blowup with finite-type center, using only its geometric
blowup property. -/
theorem IsBlowup.proper_of_isFiniteType {S : Scheme.{u}} {X X' : AlgebraicSpace S}
    (f : X' ⟶ X) (Z : ClosedSubspace X) [IsBlowup f Z]
    [Z.idealSheaf.toModule.IsFiniteType] : Proper f :=
  proper_of_isBlowup f Z

namespace Blowup

/-- The structure morphism of a blowup of an algebraic space in a finite-type
quasi-coherent ideal sheaf is proper. -/
theorem proper_of_isFiniteType {S : Scheme.{u}} {X : AlgebraicSpace S}
    {I : IdealSubobject X} [IsQuasiCoherent I] [I.toModule.IsFiniteType]
    (π : Blowup X I) : Proper π.hom := by
  letI : IsBlowup π.hom (center I) := isBlowup π
  letI : (center I).idealSheaf.toModule.IsFiniteType := by
    simpa only [center, ClosedSubspace.ofQuasiCoherentIdeal_idealSheaf] using
      (inferInstance : I.toModule.IsFiniteType)
  exact proper_of_isBlowup π.hom (center I)

end Blowup

end AlgebraicGeometry.AlgebraicSpace
