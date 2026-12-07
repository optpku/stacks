module

public import ReasLib.CategoryTheory.Filtration.Projective.Finite

/-! Compatibility checks for the finite filtered-projective API. -/

open CategoryTheory CategoryTheory.Limits

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

#check (CategoryTheory.DecreasingFilteredObject.Finite.FilteredProjective.property C :
  ObjectProperty (CategoryTheory.DecreasingFilteredObject.Finite.category C))
#check (CategoryTheory.DecreasingFilteredObject.Finite.FilteredProjective.category C : Type (max u v))
