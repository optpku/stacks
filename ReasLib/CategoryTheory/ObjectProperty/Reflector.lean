module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reflectors of Full Subcategories

@stack 0G3E

This file exposes the canonical mathlib `Reflective` datum for an object-property
inclusion.  Compatibility accessors retain the object-property API while keeping
the reflector data owned by mathlib.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.ObjectProperty

universe v u

variable {C : Type u} [Category.{v} C]

/-! A chosen reflector is exactly the canonical reflective datum for `P.ι`. -/
@[stacks 0G3E "reflector of an object-property subcategory"]
abbrev Reflector (P : ObjectProperty C) := Reflective P.ι

namespace Reflector

/-- The left adjoint functor stored in a reflector. -/
abbrev toFullSubcategory {P : ObjectProperty C} (R : Reflector P) :
    C ⥤ P.FullSubcategory := R.L

/-- The universal reflection adjunction stored in a reflector. -/
abbrev adjunction {P : ObjectProperty C} (R : Reflector P) :
    R.toFullSubcategory ⊣ P.ι := R.adj

/-- The ambient endofunctor induced by a reflector. -/
@[stacks 0G3E "reflection endofunctor"]
def reflection {P : ObjectProperty C} (R : Reflector P) : C ⥤ C :=
  letI : Reflective P.ι := R
  CategoryTheory.reflector P.ι ⋙ P.ι

/-- The universal map from an object to its reflection. -/
@[stacks 0G3E "unit of an object-property reflection"]
def unit {P : ObjectProperty C} (R : Reflector P) : 𝟭 C ⟶ R.reflection :=
  letI : Reflective P.ι := R
  (CategoryTheory.reflectorAdjunction P.ι).unit

/-- A noncanonical reflector built from an explicit right-adjoint witness for the inclusion. -/
@[reducible, stacks 0G3E "reflector from a right adjoint"]
noncomputable def ofIsRightAdjoint (P : ObjectProperty C) (h : P.ι.IsRightAdjoint) :
    Reflector P := by
  -- Local instance justification: the explicit witness `h` selects the adjoint only inside this constructor.
  letI : P.ι.IsRightAdjoint := h
  exact { L := P.ι.leftAdjoint, adj := Adjunction.ofIsRightAdjoint P.ι }

end Reflector

end CategoryTheory.ObjectProperty
