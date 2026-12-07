module

public import ReasLib.CategoryTheory.Filtration.Derived.Projective

/-! Compatibility check for the filtered-projective derived model. -/

open CategoryTheory

universe v u
namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived
variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]
variable (h_inverts : AssociatedGraded.Inverts C)

#check (DecreasingFilteredObject.FiniteDerived.Minus.FilteredProjective.functor C h_inverts :
  HomotopyCategory.Minus (DecreasingFilteredObject.Finite.FilteredProjective.category C) ⥤
    DecreasingFilteredObject.FiniteDerived.Minus.Category C h_inverts)

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
