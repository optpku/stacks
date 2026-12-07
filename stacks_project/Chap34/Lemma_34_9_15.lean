module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Cofinality

@[expose] public section

open CategoryTheory

universe u

/- Lemma 34.9.15: if `R` is a nonzero ring, then no family of fpqc covers
of `Spec R` with family and member indices in `Type u` is cofinal among covers
with indices in `Type (u + 1)`. This is the universe-bounded form of the lemma. -/
@[stacks 0BBK] #check
  (AlgebraicGeometry.FpqcCover.not_exists_smallCofinalFamily_of_spec :
    ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ¬ ∃ (α : Type u)
          (A : α → AlgebraicGeometry.FpqcCover.{u, u}
            (AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of R)))),
        ∀ 𝒰 : AlgebraicGeometry.FpqcCover.{u, u + 1}
            (AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of R))),
          ∃ a : α,
            CategoryTheory.SemiRepresentableFamily.Over.Refines
              (A a).toOverFamily 𝒰.toOverFamily)
