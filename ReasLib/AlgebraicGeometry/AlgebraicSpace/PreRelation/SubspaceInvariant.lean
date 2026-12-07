module

public import ReasLib.CategoryTheory.Subobject.Invariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant

/-!
# Invariant subspaces of a pre-relation

Subspace invariance compares pullbacks of a monomorphism along the two projections.
Open invariance is forward invariance, as in Stacks, Tag 044F. This is distinct from
morphism invariance, which is owned by `PreRelation.Invariant` as `IsInvariantHom`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

/-- An open subspace `W` of `U` is invariant under a pre-relation `P` when the restriction
of `P.t` to the inverse image of `W` along `P.s` factors through `W.ι`. -/
def IsOpenInvariant (P : PreRelation U) (W : OpenSubspace U.left) : Prop :=
  CategoryTheory.Morphism.IsForwardInvariant P.s.left P.t.left W.ι

/-- A locally closed subspace `Z` of `U` is invariant under a pre-relation `P` when the
inverse images of `Z` along `P.t` and `P.s` agree as objects over the relation space. -/
def IsLocallyClosedInvariant (P : PreRelation U) (Z : LocallyClosedSubspace U.left) : Prop :=
  CategoryTheory.Morphism.IsPullbackInvariant P.s.left P.t.left Z.ι

/-- A subobject of `U` is invariant under a pre-relation `P` when its pullbacks along
`P.t` and `P.s` agree. -/
def IsInvariant (P : PreRelation U) (Q : Subobject U.left) : Prop :=
  CategoryTheory.Subobject.IsInvariant P.s.left P.t.left Q

-- Retain the fully proved morphism-level compatibility theorems after retiring the
-- conflicting abbreviation; their elaborated propositions are definitionally unchanged.
/-- `R`-invariance is the equality `P.t ≫ φ = P.s ≫ φ`. -/
theorem isInvariant_iff {S : Scheme.{u}} {B : AlgebraicSpace S} {U X : Over B}
    (P : PreRelation U) (φ : U ⟶ X) :
    P.IsInvariantHom φ ↔ P.t ≫ φ = P.s ≫ φ :=
  Iff.rfl

/-- Compatibility for the former morphism-level `IsInvariant` abbreviation. -/
theorem isInvariant_iff_isInvariantHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U X : Over B} (P : PreRelation U) (φ : U ⟶ X) :
    P.IsInvariantHom φ ↔ P.IsInvariantHom φ :=
  Iff.rfl

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
