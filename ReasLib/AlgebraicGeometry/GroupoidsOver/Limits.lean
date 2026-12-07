module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Diagonal
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Pullback.Basic

/-!
# Limits in categories fibred in groupoids over schemes

The total category of a groupoid fibration over schemes has pullbacks. It also
has equalizers when its isomorphism presheaves are algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The total category of a category fibred in groupoids over schemes over `S`
has pullbacks. -/
@[stacks 06WY]
instance hasPullbacks (X : GroupoidsOver S) : HasPullbacks X.total := by
  letI : ∀ {x y z : X.total} {f : x ⟶ z} {g : y ⟶ z}, HasPullback f g := by
    intro x y z f g
    letI : X.p.IsStronglyCartesian (X.p.map f) f :=
      Functor.IsFibered.isStronglyCartesian_of_isCartesian X.p (X.p.map f) f
    exact (Functor.IsStronglyCartesian.Pullback.isPullback X.p f g).hasPullback
  exact hasPullbacks_of_hasLimit_cospan X.total

/-- The total category of a category fibred in groupoids over schemes over `S`
has equalizers if its isomorphism presheaves are algebraic spaces. -/
@[stacks 06WY]
theorem hasEqualizers_of_isomorphismPresheaf (X : GroupoidsOver S)
    (h : isomorphismPresheaf.isAlgebraicSpace X) :
    HasEqualizers X.total := sorry

end AlgebraicGeometry.GroupoidsOver
