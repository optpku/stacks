module

public import ReasLib.CategoryTheory.Filtration.Derived.InjectiveHomotopy
import StacksCheckRecall

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

namespace FilteredInjective

/- Exercise 111.30.12: in an abelian category `𝒜`, any cochain map from a bounded-below
filtered-acyclic complex of `Filᶠ(𝒜)` to a bounded-below complex of filtered injectives is
homotopic to zero. The canonical theorem also allows unbounded source complexes, as
established in the pinned `derived.tex`, lemma-filtered-acyclic-is-zero (Stacks 05TX). -/
@[stacks 028J] #check
  (CategoryTheory.DecreasingFilteredObject.FiniteDerived.FilteredInjective.nullHomotopy :
    ∀ {C : Type u} [Category.{v} C] [Abelian C]
    {K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (I : CochainComplex.FilteredInjectivePlus C)
    (α : K ⟶ (CochainComplex.FilteredInjectivePlus.ι C).obj I),
    DecreasingFilteredObject.Finite.Homotopy.acyclic C
      ((CategoryTheory.DecreasingFilteredObject.FiniteDerived.Homotopy.quotient C).obj K) →
    Nonempty (Homotopy α 0))

end FilteredInjective

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
