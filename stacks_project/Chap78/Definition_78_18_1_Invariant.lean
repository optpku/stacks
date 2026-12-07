module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SubspaceInvariant
public import stacks_project.Chap65.Definition_65_12_1_Subspace
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap78.Definition_78_4_1_PreRelation

/-!
# Invariant subspaces of a pre-relation

The shared owner supplies invariance of open and locally closed subspaces and
monomorphisms. Subobject invariance is named `IsInvariant`, distinguishing
it from the invariant-morphism predicate `IsInvariantHom` of Section 83.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

#check @IsOpenInvariant
#check @IsLocallyClosedInvariant
#check @IsInvariant

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
