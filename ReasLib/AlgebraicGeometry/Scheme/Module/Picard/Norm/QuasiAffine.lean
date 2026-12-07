module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Ample
import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.Ample
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-affine schemes and finite-morphism norms

Quasi-affineness descends along finite morphisms admitting finite-morphism norms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.IsQuasiAffine

/-- If a finite morphism admits a norm and its source is quasi-affine, then its target is
quasi-affine. -/
@[stacks 0BD1]
theorem target_of_ordinaryFiniteMorphismNorm
    {X Y : Scheme} (π : X ⟶ Y) [IsFinite π] (d : ℕ)
    (hX : X.IsQuasiAffine)
    (hnorm : ∃ N : OrdinaryFiniteMorphismNorm π, IsOrdinaryFiniteMorphismNorm π d N) :
    Y.IsQuasiAffine := sorry

/-- Quasi-affineness descends in particular when the norm carries compatible polynomial laws. -/
theorem target_of_finiteMorphismNorm
    {X Y : Scheme} (π : X ⟶ Y) [IsFinite π] (d : ℕ)
    (hX : X.IsQuasiAffine)
    (hnorm : ∃ N : FiniteMorphismNorm π, IsFiniteMorphismNorm π d N) :
    Y.IsQuasiAffine := by
  obtain ⟨N, hN⟩ := hnorm
  exact target_of_ordinaryFiniteMorphismNorm π d hX
    ⟨N.toOrdinary, N.toOrdinary_isNorm π d hN⟩

end AlgebraicGeometry.Scheme.IsQuasiAffine
