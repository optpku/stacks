module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.InjectivePredicate
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Filtered-Injective Objects

This module supplies the object property and full subcategory of finite filtered-injective
objects. Its canonical owner is `DecreasingFilteredObject.Finite.FilteredInjective`; the underlying
condition remains the general `DecreasingFilteredObject.IsFilteredInjective` predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace DecreasingFilteredObject.Finite.FilteredInjective

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

namespace property

/-- Finite filtered-injective objects are invariant under isomorphism. -/
instance closedUnderIsomorphisms :
    (property C).IsClosedUnderIsomorphisms := sorry

end property

/-- Objectwise computation for the filtered-injective forgetful functor. -/
@[simp]
theorem forget_obj (I : category C) :
    (forget C).obj I = I.obj.obj.obj := sorry

/-- Morphismwise computation for the filtered-injective forgetful functor. -/
@[simp]
theorem forget_map {I J : category C} (f : I ⟶ J) :
    (forget C).map f = f.hom.hom.hom := sorry

end DecreasingFilteredObject.Finite.FilteredInjective

end CategoryTheory
