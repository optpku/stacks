module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Squares
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction

/-! # The actual dense-site comparison for Type u

Restriction and pointwise Ran, using the small atlas category, transport
sheaves back to the original algebraic-space site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.TypeComparison

open Squares

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

theorem dense : (inclusion X).IsDenseSubsite (topology X) (smallEtaleTopology X) :=
  SmallAtlas.denseSubsite (AtlasInput.scheme X)
    (AtlasInput.map X)
    (AtlasInput.locallySurjective X)

/-- Structured arrows from a fixed chart have small objects and morphisms. -/
theorem ran_limits (V : (smallEtaleSite X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow V (inclusion X).op) (Type u) := by
  infer_instance

/-- The canonical restriction/right-Kan equivalence for the shared chart site. -/
abbrev comparison : Sheaf (smallEtaleTopology X) (Type u) ≌ Sheaf (topology X) (Type u) :=
  EtaleTopos.smallEquivalence X

/-- The forward functor keeps precisely the old sections on each actual chart. -/
@[simp]
theorem comparison_obj (Q : Sheaf (smallEtaleTopology X) (Type u)) :
    ((comparison X).functor.obj Q).obj = (inclusion X).op ⋙ Q.obj := rfl

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.TypeComparison
