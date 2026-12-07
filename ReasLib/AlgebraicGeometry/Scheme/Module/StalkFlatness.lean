module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The stalk of a source module, regarded as a module over the target local ring via the
stalk map of a scheme morphism. -/
abbrev targetStalkOver (F : X.Modules) (f : X ⟶ Y) (point : X) :
    ModuleCat (Y.presheaf.stalk (f point)) :=
  SheafOfModules.targetStalkModule F f.toShHom point

/-- Compatibility spelling for relative flatness of a scheme module over its target. -/
abbrev IsStalkFlatOver (F : X.Modules) (f : X ⟶ Y) : Prop :=
  flatOver F f

/-- Stalkwise relative flatness is equivalent to flatness of every stalk module after
restriction of scalars along the target local-ring map. -/
theorem isStalkFlatOver_iff (F : X.Modules) (f : X ⟶ Y) :
    IsStalkFlatOver F f ↔
      ∀ point : X, Module.Flat (Y.presheaf.stalk (f point)) (targetStalkOver F f point) :=
  flatOver_iff_forall_flatOverAt F f

end AlgebraicGeometry.Scheme.Modules
