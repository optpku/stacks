module

public import ReasLib.CategoryTheory.Filtration.Derived.RightExact
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.Injective
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.DecreasingFilteredObject.FiniteDerived

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory (GradedObject ℤ A)] [HasDerivedCategory (GradedObject ℤ B)]

section LeftExact

variable (T : A ⥤ₗ B) [EnoughInjectives A]

/- Definition 64.8.1 (1). If T : 𝒜 ⥤ₗ ℬ is left exact and 𝒜 has enough injectives,
the filtered derived functor RT : DF⁺(𝒜) ⥤ DF⁺(ℬ) is
`DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.functor`. Its defining square on
bounded-below filtered-injective homotopy complexes commutes by
`DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.diagramIso`. -/
@[stacks 03TD] #check
  (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.functor T
    (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) :
    Plus.Category A (AssociatedGraded.inverts A) ⥤
      Plus.Category B (AssociatedGraded.inverts B))

#check (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.injectiveHomotopy T :
  HomotopyCategory.Plus (DecreasingFilteredObject.Finite.FilteredInjective.category A) ⥤
    HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category B))

#check (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.diagramIso T
  (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) :
  Plus.FilteredInjective.functor A (AssociatedGraded.inverts A) ⋙
      Plus.LeftExact.functor T (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) ≅
    Plus.LeftExact.injectiveHomotopy T ⋙ Plus.Quotient.functor B (AssociatedGraded.inverts B))

end LeftExact

section RightExact

variable (G : A ⥤ᵣ B) [EnoughProjectives A]

/- Applying an additive functor to finite filtrations uses images of the mapped stage arrows. -/
#check (CategoryTheory.DecreasingFilteredObject.Finite.imageMapFunctor :
  (F : A ⥤ B) → [F.Additive] → DecreasingFilteredObject.Finite.category A ⥤
    DecreasingFilteredObject.Finite.category B)

/- Definition 64.8.1 (2). If G : 𝒜 ⥤ᵣ ℬ is right exact and 𝒜 has enough projectives,
the filtered derived functor LG : DF⁻(𝒜) ⥤ DF⁻(ℬ) is
`DecreasingFilteredObject.FiniteDerived.Minus.RightExact.functor`. The source square with
K⁻(P) --G--> K⁻(Filᶠ(ℬ)) is
`DecreasingFilteredObject.FiniteDerived.Minus.RightExact.diagramIso`. The bottom arrow is
`DecreasingFilteredObject.FiniteDerived.Minus.RightExact.homotopy`. -/
@[stacks 03TD] #check
  (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.RightExact.functor G
    (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) :
    Minus.Category A (AssociatedGraded.inverts A) ⥤
      Minus.Category B (AssociatedGraded.inverts B))

#check (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.RightExact.homotopy G :
  HomotopyCategory.Minus (DecreasingFilteredObject.Finite.FilteredProjective.category A) ⥤
    HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category B))

#check (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.RightExact.diagramIso G
  (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) :
  Minus.FilteredProjective.functor A (AssociatedGraded.inverts A) ⋙
      Minus.RightExact.functor G (AssociatedGraded.inverts A) (AssociatedGraded.inverts B) ≅
    Minus.RightExact.homotopy G ⋙ Minus.Quotient.functor B (AssociatedGraded.inverts B))

end RightExact
