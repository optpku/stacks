module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Multiplication
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe u v

/- 27.10.1.1: for `X = Proj(S)`, the canonical multiplication maps of the twists are
`O_X(n) ⊗ O_X(m) ⟶ O_X(n + m)` for every `n m : Int`. -/
@[stacks 01MO] #check
  (AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra.mulHom :
    forall {A : Type u} [CommRing A]
      (calA : Nat → Submodule ℤ A) [GradedAlgebra calA] (n m : Int),
      (tensorObj
        (AlgebraicGeometry.Proj.AssociatedModule.twistingSheaf calA n)
        (AlgebraicGeometry.Proj.AssociatedModule.twistingSheaf calA m) :
          (AlgebraicGeometry.Proj calA).Modules) ⟶
        AlgebraicGeometry.Proj.AssociatedModule.twistingSheaf calA (n + m))
