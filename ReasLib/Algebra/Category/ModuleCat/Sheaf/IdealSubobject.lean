module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Ideal subobjects on a ringed site

This file owns subobjects of the unit module sheaf on an arbitrary site. For a
possibly noncommutative ring sheaf these are left ideal subobjects. Ringed-space
and algebraic-space ideal subobjects specialize this carrier to their structure
sheaves by definitionally equal abbreviations.

The represented module reuses mathlib's `Subobject.underlying`; no new choice of
representative is made here.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An ideal subobject of a ring sheaf is a subobject of its unit module sheaf. -/
abbrev IdealSubobject (R : Sheaf J RingCat.{w}) :=
  CategoryTheory.Subobject (unit R)

/-- The module sheaf represented by an ideal subobject, using mathlib's
representative of the subobject. -/
noncomputable abbrev IdealSubobject.toModule {R : Sheaf J RingCat.{w}}
    (I : IdealSubobject R) : SheafOfModules.{w} R :=
  CategoryTheory.Subobject.underlying.obj I

/-- The represented module is definitionally mathlib's underlying object. -/
theorem IdealSubobject.toModule_def {R : Sheaf J RingCat.{w}}
    (I : IdealSubobject R) :
    I.toModule = CategoryTheory.Subobject.underlying.obj I :=
  rfl

/-- The represented module is definitionally the subobject's coercion. -/
theorem IdealSubobject.toModule_eq {R : Sheaf J RingCat.{w}}
    (I : IdealSubobject R) :
    I.toModule = (I : SheafOfModules.{w} R) :=
  rfl

end SheafOfModules
