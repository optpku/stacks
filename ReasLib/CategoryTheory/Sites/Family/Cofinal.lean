module

public import ReasLib.CategoryTheory.Sites.Family.Covering
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cofinal families of covers

This leaf records the refinement direction used by local-to-global arguments: every covering
`S` admits a selected covering `T` together with a morphism `T ⟶ S`.  Keeping this predicate at the
site-family level avoids repeating the same quantifier package in unrelated cohomology APIs.
-/

open CategoryTheory

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

/-- A set of covers is cofinal when every cover admits a selected refinement. -/
@[stacks 0D6M "cofinal family of covering objects"]
def cofinalCoverFamily
    (J : GrothendieckTopology C) (V : C)
    (Cov : Set (J.Cover V)) : Prop :=
  ∀ S : J.Cover V, ∃ T : J.Cover V, T ∈ Cov ∧ Nonempty (T ⟶ S)

/-- A cofinal system of indexed covering families. Every selected family is covering, and
every covering family admits a selected componentwise refinement. Unlike `cofinalCoverFamily`,
this retains the displayed members, so local hypotheses need not hold on every arrow in the
generated sieve. The index universe `max u v` can represent every sieve on `C`. -/
def cofinalIndexedCoverFamily
    (J : GrothendieckTopology C) (V : C)
    (Cov : Set (SemiRepresentableFamily.Over.{max u v} V)) : Prop :=
  (∀ T ∈ Cov, SemiRepresentableFamily.Over.IsCovering J.toPrecoverage T) ∧
    ∀ S : SemiRepresentableFamily.Over.{max u v} V,
      SemiRepresentableFamily.Over.IsCovering J.toPrecoverage S →
        ∃ T ∈ Cov, SemiRepresentableFamily.Over.Refines T S

end CategoryTheory.GrothendieckTopology

end
