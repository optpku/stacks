module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Filtered Injectivity for Finite Filtrations

This module defines filtered injectivity for a finite decreasing filtration by
requiring each graded piece to be injective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

namespace DecreasingFiltration

namespace Finite

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [HasCokernels C]

/-- Filtered injectivity for a finite filtered object is the canonical filtered-object predicate.

This is a thin specialization: the finite subcategory carries an underlying `DecreasingFilteredObject`,
and filtered injectivity is owned by `DecreasingFilteredObject.IsFilteredInjective`. -/
abbrev IsFilteredInjective (I : DecreasingFilteredObject.Finite.category C) : Prop :=
  DecreasingFilteredObject.IsFilteredInjective I.obj

/-- A finite decreasing filtration is filtered injective exactly when all its graded pieces are
injective. -/
theorem isFilteredInjective_iff (I : DecreasingFilteredObject.Finite.category C) :
    IsFilteredInjective I ↔ ∀ p : ℤ, Injective (I.obj.gradedPiece p) :=
  ⟨fun h p => h.injective p, fun h => ⟨h⟩⟩

end Finite

end DecreasingFiltration

end CategoryTheory

namespace CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective

/-- The filtered-injective property on finite filtered objects. -/
@[stacks 015P]
abbrev property (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : ObjectProperty (DecreasingFilteredObject.Finite.category C) :=
  fun I => DecreasingFilteredObject.IsFilteredInjective I.obj

/-- The full subcategory of finite filtered-injective objects. -/
abbrev category (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] := ObjectProperty.FullSubcategory (property C)

namespace category

instance isFilteredInjective {C : Type u} [Category.{v} C] [HasZeroObject C]
    [HasZeroMorphisms C] [HasCokernels C] (I : category C) :
    DecreasingFilteredObject.IsFilteredInjective I.obj.obj := I.property

end category

/-- Inclusion of finite filtered-injective objects into finite filtered objects. -/
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : category C ⥤ DecreasingFilteredObject.Finite.category C :=
  ObjectProperty.ι (property C)

/-- Forgetful functor from finite filtered-injective objects to the ambient category. -/
abbrev forget (C : Type u) [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasCokernels C] : category C ⥤ C :=
  inclusion C ⋙ DecreasingFilteredObject.Finite.Forget.functor C

end CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective
