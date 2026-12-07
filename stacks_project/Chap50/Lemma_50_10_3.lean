module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Boundary
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open RingedSpace.DeRham.PuncturedLineBundle

universe u

/- Lemma 50.10.3: the canonical shifted punctured-line-bundle residue boundary is the
action of the independently constructed relative de Rham first Chern class. -/
@[stacks 0FUG] #check
  (@AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.canonicalBoundary_eq_classAction :
    ∀ {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
      (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
      [Scheme.IsRelativeSpectrumOver P],
        canonicalBoundary f ℒ P =
          Scheme.DeRham.CanonicalAction.map f 2 (Scheme.DeRham.firstChernClass f ℒ))
