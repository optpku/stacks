module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic

/-!
# Embedding dimension of a scheme at a point

This module defines the relative embedding dimension of a scheme over a field
from its relative tangent space, and keeps the intrinsic local-ring version
under a separate name.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

/-- The relative embedding dimension of `X/k` at `x` is the residue-field dimension of its
relative tangent space. -/
@[stacks 0C2H]
noncomputable abbrev embeddingDimensionAt {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X) : ℕ :=
  Module.finrank (X.residueField x) (Scheme.Hom.relativeTangentSpaceAt f x)

/-- The intrinsic local-ring embedding dimension is the residue-field finrank of the local
cotangent space. This is distinct from the relative embedding dimension over a base field. -/
noncomputable abbrev localEmbeddingDimensionAt {X : Scheme.{u}} (x : X) : ℕ :=
  Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (IsLocalRing.CotangentSpace (X.presheaf.stalk x))

/-- The intrinsic local-ring embedding dimension is computed by the residue-field finrank of
 the local cotangent space. -/
theorem localEmbeddingDimensionAt_eq_finrank_cotangentSpace {X : Scheme.{u}} (x : X) :
    localEmbeddingDimensionAt x =
      Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk x)) := rfl

/- Compatibility names for the intrinsic local-ring API.  The declaration
`embeddingDimensionAt` above is reserved for the relative notion. -/
theorem embeddingDimensionAt_eq_finrank_cotangentSpace {X : Scheme.{u}} (x : X) :
    localEmbeddingDimensionAt x =
      Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk x)) := rfl

/-- At a point of a locally Noetherian scheme, the intrinsic local-ring embedding dimension is
 the minimal number of generators of the maximal ideal of the local ring. -/
theorem localEmbeddingDimensionAt_eq_spanFinrank {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    localEmbeddingDimensionAt x =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank := sorry

theorem embeddingDimensionAt_eq_spanFinrank {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    localEmbeddingDimensionAt x =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank :=
  localEmbeddingDimensionAt_eq_spanFinrank x

end

end AlgebraicGeometry.Scheme
