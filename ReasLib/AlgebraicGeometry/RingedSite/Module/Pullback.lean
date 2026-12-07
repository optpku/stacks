module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse images of modules on ringed sites

This module gives the module-valued inverse-image functor attached to a morphism
of ringed sites. The structure-level `CommRing/Pullback` leaf gives the commutative inverse-image
structure-sheaf presentation. Both are independent of flatness and of any
particular geometric category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

/-- A specified inverse image for ringed sites with supplied small presentations.
The presentations are actual equivalences, and the coefficient/module universe is retained. -/
def modulePullbackOfSmallPresentation.{uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) {C D : Type w} [SmallCategory C] [SmallCategory D]
    (c : Y.carrier ≌ C) (d : X.carrier ≌ D) :
    ModuleCat.{w} Y ⥤ ModuleCat.{w} X := by
  letI : f.base.IsContinuous Y.siteTopology X.siteTopology := f.base_isContinuous
  exact SheafOfModules.pullbackOfSmallPresentation c d f.structureSheafMap

/-- The unit and counit of the specified ringed-site inverse image are transported
from the small-site presheaf pullback followed by sheafification. -/
def modulePullbackOfSmallPresentationAdjunction.{uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) {C D : Type w} [SmallCategory C] [SmallCategory D]
    (c : Y.carrier ≌ C) (d : X.carrier ≌ D) :
    f.modulePullbackOfSmallPresentation c d ⊣ f.modulePushforward.{w} := by
  letI : f.base.IsContinuous Y.siteTopology X.siteTopology := f.base_isContinuous
  exact SheafOfModules.pullbackOfSmallPresentationAdjunction c d f.structureSheafMap

/-- The inverse-image functor on module sheaves attached to a morphism of
ringed sites. -/
@[stacks 03D6 "(2)"]
abbrev modulePullback.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y)
    [(f.modulePushforward.{z}).IsRightAdjoint] :
    ModuleCat.{z} Y ⥤ ModuleCat.{z} X :=
  @SheafOfModules.pullback.{z} _ _ _ _ Y.siteTopology X.siteTopology f.base
    Y.structureSheaf X.structureSheaf f.base_isContinuous f.structureSheafMap inferInstance

/- The site-sized coefficient universe carries the canonical plus-construction adjunction.  This
   owner exposes that witness at the natural module universe, so ordinary source-facing pullback
   APIs can infer the right-adjoint certificate instead of requiring callers to restate it. -/
noncomputable instance modulePushforwardIsRightAdjoint_of_univLE.{uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}] :
    (f.modulePushforward.{w}).IsRightAdjoint := by
  letI : f.base.IsContinuous Y.siteTopology X.siteTopology := f.base_isContinuous
  exact SheafOfModules.pushforward_isRightAdjoint_of_univLE f.structureSheafMap

end RingedSite.Hom
