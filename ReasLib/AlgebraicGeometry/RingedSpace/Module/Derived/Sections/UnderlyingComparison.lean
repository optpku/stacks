module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingSectionsComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying-additive derived sections

This facade exposes the concrete natural isomorphism already owned by the opens-ringed-site layer.
The source-facing `isomorphic` bridge keeps the cochain-derived RingedSpace notation available,
while `comparisonIso` and `appIso` are the canonical functor/object interfaces for downstream use.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

-- Pin the standard derived-category model used by the opens-site derived functors.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

-- Supply the Grothendieck witness for the concrete opens-ringed-site presentation.
-- The right-derived sections declarations require this witness as an explicit
-- typeclass argument, and the generic witness is not a global instance.
local instance opensModuleGrothendieck (X : RingedSpace.{u}) :
    IsGrothendieckAbelian.{u} (RingedSite.ModuleCat.{u} X.opensRingedSite) :=
  RingedSite.CommRingPresentation.moduleIsGrothendieckAbelian
    (Opens.grothendieckTopology X.carrier) X.sheaf

-- Name the corrected underlying-sections witness explicitly so elaboration does not
-- search through the derived-category model aliases.
local instance opensUnderlyingSectionsHasRightDerived (X : RingedSpace.{u})
    (U : Opens X.carrier) :
    Functor.HasRightDerivedFunctor
      (RingedSite.Hom.ModuleSections.Underlying.sectionsToDerived.{u}
        X.opensRingedSite U)
      (RingedSite.Hom.ModuleQis.{u} X.opensRingedSite) :=
  RingedSite.Hom.ModuleSections.Underlying.sectionsToDerived_hasRightDerivedFunctor
    X.opensRingedSite U

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison

variable {X : RingedSpace.{u}}

/-- The canonical opens-site source of the underlying-additive section comparison. -/
@[stacks 0D5Y "underlying-additive derived sections source"]
abbrev canonicalSource (X : RingedSpace.{u}) (U : Opens X.carrier) :
    ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  RingedSite.Hom.ModuleSections.sectionsSourceDerived X.opensRingedSite U

/-- The canonical opens-site target of the underlying-additive section comparison. -/
@[stacks 0D5Y "underlying-additive derived sections target"]
abbrev canonicalTarget (X : RingedSpace.{u}) (U : Opens X.carrier) :
    ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  RingedSite.Hom.ModuleSections.sectionsTargetDerived X.opensRingedSite U

/-- The functor-level underlying-additive derived section comparison. -/
@[stacks 0D5Y "underlying-additive derived sections comparison"]
noncomputable def comparisonIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    canonicalSource X U ≅ canonicalTarget X U :=
  RingedSite.Hom.ModuleSections.sectionsIso X.opensRingedSite U

/-- The objectwise component of the underlying-additive derived section comparison. -/
@[stacks 0D5Y "underlying-additive derived sections component"]
noncomputable def appIso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : ModuleDerived X) :
    (canonicalSource X U).obj K ≅ (canonicalTarget X U).obj K :=
  (comparisonIso X U).app K

/-- The source-facing RingedSpace formulation of the derived section comparison. -/
@[stacks 0D5Y "derived sections agree after forgetting module structure"]
theorem isomorphic (X : RingedSpace.{u}) (U : Opens X.carrier)
    [IsGrothendieckAbelian X.Modules] :
    IsIsomorphic
      (moduleDerivedSectionsAtOpenToAb X U)
      (moduleSectionsAsAbelianDerived X U) := sorry

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison

end
