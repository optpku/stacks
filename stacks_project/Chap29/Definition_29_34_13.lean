module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.DifferentialExterior
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S) (d : ℕ)

/- Definition 29.34.13: a scheme morphism `f : X ⟶ S` is smooth of relative dimension `d` when
it is smooth and its relative differential sheaf `Ω[f.toShHom]` is finite locally free of
constant rank `d`. -/
@[stacks 02G2] #check (AlgebraicGeometry.SmoothOfRelativeDimension d f : Prop)

/- The canonical relative-dimension property includes smoothness of the morphism. -/
#check (AlgebraicGeometry.SmoothOfRelativeDimension.smooth :
  ∀ (d : ℕ) {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.SmoothOfRelativeDimension d f], AlgebraicGeometry.Smooth f)

namespace AlgebraicGeometry

/-- The converse comparison with the differential-sheaf definition of relative dimension.
No affineness, finiteness, or nonemptiness hypothesis on the schemes is needed. -/
theorem SmoothOfRelativeDimension.of_smooth_of_differentials_rank
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) (hf : Smooth f)
    (hΩ : SheafOfModules.IsFiniteLocallyFreeOfRank d (Ω[f.toShHom])) :
    SmoothOfRelativeDimension d f := by
  sorry

/-- Stacks' differential-sheaf definition agrees with the canonical local
standard-smooth-presentation predicate. -/
@[stacks 02G2]
theorem smoothOfRelativeDimension_iff_smooth_and_differentials_rank
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) :
    SmoothOfRelativeDimension d f ↔
      Smooth f ∧ SheafOfModules.IsFiniteLocallyFreeOfRank d (Ω[f.toShHom]) := by
  constructor
  · intro h
    letI := h
    exact ⟨SmoothOfRelativeDimension.smooth d f,
      SmoothOfRelativeDimension.differentialsIsFiniteLocallyFreeOfRank f d⟩
  · rintro ⟨hf, hΩ⟩
    exact SmoothOfRelativeDimension.of_smooth_of_differentials_rank f d hf hΩ

end AlgebraicGeometry
