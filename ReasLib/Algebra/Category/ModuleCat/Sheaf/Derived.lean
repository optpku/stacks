module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.Category

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Compatibility alias for the standard derived-category structure.
The unique instance is `SheafOfModules.Derived.hasDerivedCategory`. -/
noncomputable abbrev hasDerivedCategory
    (𝒪 : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [IsGrothendieckAbelian.{w} (SheafOfModules.{w} 𝒪)] :
    HasDerivedCategory (SheafOfModules.{w} 𝒪) :=
  SheafOfModules.Derived.hasDerivedCategory 𝒪

end SheafOfModules

end
