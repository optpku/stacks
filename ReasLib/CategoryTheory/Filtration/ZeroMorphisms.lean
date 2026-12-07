module

public import ReasLib.CategoryTheory.Filtration.Category

/-!
# Zero Morphisms on Filtered Objects

When the ambient category has zero morphisms, the category of filtered objects inherits them.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace DecreasingFilteredObject

namespace Hom

variable {X Y Z : DecreasingFilteredObject C}

/-- A zero composite of filtered morphisms remains zero after forgetting the filtrations. -/
theorem hom_comp_eq_zero (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    f.hom ≫ g.hom = 0 := by
  exact congrArg (fun k : X ⟶ Z => k.hom) hfg

end Hom

end DecreasingFilteredObject

end CategoryTheory
