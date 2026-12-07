module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeDimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiberDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Representable

/-!
# Comparison of relative dimensions for algebraic-space sources

The nonnegative extended dimension for a space-to-stack morphism embeds in
`EInt` by `dimensionToEInt`. Stack-to-stack relative dimension uses the same
field fibres, so this comparison needs no ambient Noetherian hypotheses.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- For an algebraic-space source, stack relative dimension agrees with the
space-to-stack fibre dimension under the canonical extended-integer embedding. -/
theorem relativeDimensionAt_eq_dimensionToEInt_fiberDimensionAt
    {S : Scheme.{u}} {T : AlgebraicSpace S} {X : GroupoidsOver S}
    [AlgebraicStack X] (f : T.toGroupoids ⟶ X) [LocallyOfFiniteType f]
    (t : AlgebraicSpace.Points T) :
    relativeDimensionAt f (Points.ofAlgebraicSpace t) =
      dimensionToEInt (fiberDimensionAt f t) :=
  sorry

/-- On a morphism of algebraic spaces, stack relative dimension recovers the
usual fibre dimension, with its nonnegative values embedded in `EInt`. -/
theorem relativeDimensionAt_toGroupoids {S : Scheme.{u}}
    {T Y : AlgebraicSpace S} (f : T ⟶ Y) [AlgebraicSpace.LocallyOfFiniteType f]
    (t : AlgebraicSpace.Points T) :
    relativeDimensionAt (AlgebraicSpace.toGroupoids.map f) (Points.ofAlgebraicSpace t) =
      dimensionToEInt (AlgebraicSpace.fiberDimensionAt f t) := by
  obtain ⟨w⟩ := exists_relativeDimensionChoice (AlgebraicSpace.toGroupoids.map f) t
  rw [relativeDimensionAt_eq_dimensionToEInt_fiberDimensionAt,
    fiberDimensionAt_eq _ t w, fiberDimensionAt_eq_of_algebraicSpace f t w]

/-- For schemes over any base, stack relative dimension agrees with the
scheme fibre dimension. In particular, no Noetherian hypothesis on the base
is needed to compute affine-space projections or identities. -/
theorem relativeDimensionAt_ofOverMap {S : Scheme.{u}} {U V : Over S}
    (f : U ⟶ V) [AlgebraicGeometry.LocallyOfFiniteType f.left]
    (t : U.left) :
    relativeDimensionAt (AlgebraicSpace.toGroupoids.map (AlgebraicSpace.ofOverMap f))
        (Points.ofAlgebraicSpace (AlgebraicSpace.ofOver.pointsEquiv U t)) =
      dimensionToEInt (Scheme.Hom.fiberDimensionAt f.left t) := by
  rw [relativeDimensionAt_toGroupoids, AlgebraicSpace.fiberDimensionAt_ofOverMap]

/-- A morphism of algebraic spaces of relative dimension `d` has stack
relative dimension `d`, over an arbitrary base. -/
theorem relativeDimensionAt_toGroupoids_of_relativeDimension {S : Scheme.{u}}
    {T Y : AlgebraicSpace S} (f : T ⟶ Y) [AlgebraicSpace.LocallyOfFiniteType f]
    (d : ℕ) [AlgebraicSpace.RelativeDimension f d] (t : AlgebraicSpace.Points T) :
    relativeDimensionAt (AlgebraicSpace.toGroupoids.map f) (Points.ofAlgebraicSpace t) =
      (d : EInt) := by
  rw [relativeDimensionAt_toGroupoids,
    (AlgebraicSpace.relativeDimensionAt_iff_fiberDimensionAt f d t).mp
      (AlgebraicSpace.RelativeDimension.spec f d t)]
  rfl

end AlgebraicGeometry.AlgebraicStack
