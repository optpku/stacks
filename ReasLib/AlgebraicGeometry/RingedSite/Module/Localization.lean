module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Restriction of modules to localized ringed sites

The restriction functor from a ringed site to its localization at an object is the
fixed-ring-sheaf restriction `SheafOfModules.Localization.restriction` of the structure sheaf,
spelled on bundled ringed sites.  Its additivity and exactness are the canonical instances of
that owner and are found by typeclass inference.  Complex- and derived-level restriction functors
are induced from it in their respective layers.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

namespace RingedSite.Hom

/-- Restriction of module sheaves from a ringed site to the ringed site localized at an object. -/
@[stacks 04IX "restriction of module sheaves"]
abbrev localizedRestriction.{z, u, v, w}
    (X : RingedSite.{u, v, w}) (U : X.carrier) :
    ModuleCat.{z} X ⥤ ModuleCat.{z} (X.localization U) :=
  SheafOfModules.Localization.restriction X.structureSheaf U

end RingedSite.Hom
