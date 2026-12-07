module

public import stacks_project.Chap83.Lemma_83_3_2_Invariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SubspaceInvariant

/-!
# Invariant morphisms of a pre-relation

A morphism out of the underlying space of a pre-relation is `R`-invariant when it
equalizes the two projections. This is the existing morphism-level predicate
`IsInvariantHom`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

#check (IsInvariantHom : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
  {U X : Over B}, PreRelation U → (U ⟶ X) → Prop)
#check (isInvariant_iff : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
  {U X : Over B} (P : PreRelation U) (φ : U ⟶ X),
    P.IsInvariantHom φ ↔ P.t ≫ φ = P.s ≫ φ)
#check @isInvariant_iff_isInvariantHom
#check @isInvariantHom_left

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
