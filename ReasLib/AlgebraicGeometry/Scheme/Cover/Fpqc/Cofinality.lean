module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Family

/-!
# Cofinality of fpqc covers

Fpqc covers of the spectrum of a nontrivial commutative ring do not admit a
small cofinal family under refinement.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u

namespace AlgebraicGeometry.FpqcCover

/-- A family of fpqc covers whose indices and members lie in the object universe
`u` cannot be cofinal among covers with one larger index universe.

This is a universe-bounded form of Stacks, Tag 0BBK. The smallness of both
candidate indices allows a bound on all their source residue fields; a larger
purely transcendental extension can still be constructed in `Type u`.
Increasing only the cover index universe, while allowing a family of candidates
in a larger universe, would not give the unbounded statement of Stacks. -/
theorem not_exists_smallCofinalFamily_of_spec (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ (α : Type u)
        (A : α → FpqcCover.{u, u}
          (Scheme.Spec.obj (Opposite.op (CommRingCat.of R)))),
      ∀ 𝒰 : FpqcCover.{u, u + 1}
          (Scheme.Spec.obj (Opposite.op (CommRingCat.of R))),
        ∃ a : α, Refines (A a).toOverFamily 𝒰.toOverFamily := sorry

end AlgebraicGeometry.FpqcCover
