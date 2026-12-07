module

import ReasLib.CategoryTheory.Filtration.Complex.FiniteReplacement
import StacksCheckRecall

@[expose] public section

universe v u

open CategoryTheory

/- Exercise 111.30.10: a bounded-below complex of finite filtered objects over an abelian
category with enough injectives admits a filtered quasi-isomorphism to a bounded-below
complex of filtered-injective objects. In fact the comparison may be chosen termwise as a
strict monomorphism. -/

@[stacks 028H] #check (CategoryTheory.FilteredComplex.StrictReplacement.exists_of_finiteComplex :
  ∀ {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    (a : ℤ) (K : DecreasingFilteredObject.Finite.CochainComplex C), K.IsStrictlyGE a →
    ∃ (I : CochainComplex.FilteredInjectivePlus C) (α : K ⟶ I),
      CochainComplex.FilteredReplacement.IsStrict
        (DecreasingFilteredObject.Finite.inclusion C)
        (DecreasingFilteredObject.Finite.AssociatedGraded.functor C)
        (DecreasingFilteredObject.Finite.FilteredInjective.property C) a I α)

end
