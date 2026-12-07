module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Noncommutative

@[expose] public section
open CategoryTheory
universe u v w z
namespace SheafOfModules.RingedSite.Noncommutative
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Left modules reuse the canonical owner for general ring sheaves. -/
abbrev LeftModule (R : Sheaf J RingCat.{w}) := SheafOfModules.{z} R
/-- A right module is a left module over the opposite sheaf. -/
abbrev RightModule (R : Sheaf J RingCat.{w}) := SheafOfModules.{z} (oppositeSheaf R)
/-- The presheaf counterpart, with no parallel category of module data. -/
abbrev RightPresheaf (R : Cᵒᵖ ⥤ RingCat.{w}) :=
  PresheafOfModules.{z} (oppositePresheaf R)

instance rightPresheafModule (R : Cᵒᵖ ⥤ RingCat.{w})
    (M : RightPresheaf.{u, v, w, z} R) (U : Cᵒᵖ) :
    Module (R.obj U)ᵐᵒᵖ (M.obj U) := (M.obj U).isModule

end SheafOfModules.RingedSite.Noncommutative
