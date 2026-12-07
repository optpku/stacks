module
public import Mathlib.Algebra.Category.ModuleCat.AB

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe r w
namespace ModuleCat
variable (R : Type r) [Ring R]

/-- Filtered colimits of modules are exact, independently of the universe of the ring. -/
instance ab5OfUniverse : AB5 (ModuleCat.{w} R) where
  ofShape J _ _ :=
    HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

/-- Modules over a ring small in the carrier universe form a Grothendieck abelian category. -/
instance isGrothendieckAbelianOfSmall [Small.{w} R] :
    IsGrothendieckAbelian.{w} (ModuleCat.{w} R) where

end ModuleCat
