module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Tensor

/-!
# Naturality of the specified pullback tensor comparison

This file records the oplax tensor map supplied by the fixed tensor
comparison.  It deliberately does not register an `OplaxMonoidal` instance;
the coherence data are supplied by a later layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.PullbackTensor

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The specified oplax tensor comparison for module pullback. -/
def pullbackOplax (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ⟶ (pullback f).obj M ⊗ (pullback f).obj N :=
  (tensorIso f M N).hom

@[simp]
theorem pullbackOplax_eq (M N : Y.Modules) :
    pullbackOplax f M N = (tensorIso f M N).hom := rfl

/-- Naturality of the pullback oplax tensor map in the left argument. -/
theorem pullbackOplax_natural_left {M M' N : Y.Modules} (a : M ⟶ M') :
    (pullback f).map (a ⊗ₘ 𝟙 N) ≫ pullbackOplax f M' N =
      pullbackOplax f M N ≫ ((pullback f).map a ⊗ₘ 𝟙 ((pullback f).obj N)) := by
  simpa [pullbackOplax] using tensorIso_naturality f a (𝟙 N)

/-- Naturality of the pullback oplax tensor map in the right argument. -/
theorem pullbackOplax_natural_right {M N N' : Y.Modules} (b : N ⟶ N') :
    (pullback f).map (𝟙 M ⊗ₘ b) ≫ pullbackOplax f M N' =
      pullbackOplax f M N ≫ (𝟙 ((pullback f).obj M) ⊗ₘ (pullback f).map b) := by
  simpa [pullbackOplax] using tensorIso_naturality f (𝟙 M) b

end AlgebraicGeometry.AlgebraicSpace.Modules.PullbackTensor

