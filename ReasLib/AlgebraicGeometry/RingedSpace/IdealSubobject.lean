module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.IdealSubobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal subobjects of ringed spaces

This file specializes `SheafOfModules.IdealSubobject` to the structure sheaf of a
ringed space. Both the carrier and `toModule` are definitionally equal to the
site-level constructions. Kernel, pullback, and local-generation APIs live in
focused submodules.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

/-- An ideal subobject of a ringed space is a subobject of its structure sheaf, viewed as a
module over itself. -/
@[stacks 01C2 "ringed-space ideal subobject"]
abbrev IdealSubobject (X : RingedSpace.{u}) : Type (u + 1) :=
  SheafOfModules.IdealSubobject X.ringCatSheaf

/-- The module sheaf represented by an ideal subobject. -/
@[stacks 01C2 "ideal subobject module"]
noncomputable abbrev IdealSubobject.toModule {X : RingedSpace.{u}}
    (I : IdealSubobject X) : X.Modules :=
  SheafOfModules.IdealSubobject.toModule I

end AlgebraicGeometry.RingedSpace
