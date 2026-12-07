module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.Functor.Derived.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections after direct image

This leaf specializes the generic bounded-below right-derived square to sections over an open
subset.  It exposes both one-stage composition comparisons and the resulting natural isomorphism
between the two paths in the textbook derived square.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Pushforward

variable {X Y : RingedSpace.{u}}

-- Pin the proved geometric and module-category certificates used to form the derived data.
local instance : HasInjectiveResolutions X.Modules := Modules.hasInjectiveResolutions X
local instance : IsGrothendieckAbelian.{u} X.Modules := Modules.isGrothendieckAbelian X
local instance : EnoughInjectives X.Modules :=
  SheafOfModules.LargeSite.enoughInjectives _ X.ringCatSheaf
local instance (R : Type u) [Ring R] : EnoughInjectives (ModuleCat.{u} R) :=
  ModuleCat.enoughInjectives R

local instance restriction_preservesFiniteLimits (f : X ⟶ Y) (V : Opens Y.carrier) :
    Limits.PreservesFiniteLimits (moduleSectionsRestrictionFunctor f V) :=
  ModuleCat.restrictScalars_preservesFiniteLimits (sectionsMapOnOpen f V).hom

local instance restriction_preservesFiniteColimits (f : X ⟶ Y) (V : Opens Y.carrier) :
    Limits.PreservesFiniteColimits (moduleSectionsRestrictionFunctor f V) :=
  ModuleCat.restrictScalars_preservesFiniteColimits (sectionsMapOnOpen f V).hom

-- Direct image adds coefficient morphisms section by section.
local instance pushforward_additive (f : X ⟶ Y) : (RingedSpace.Hom.pushforward f).Additive where
  map_add {M N} a b := by
    ext V x
    rfl

-- Restriction of scalars has enough-injective derivability independently of the deferred
-- generic exact-functor existence instance.
local instance restriction_hasRightDerivedFunctor (f : X ⟶ Y) (V : Opens Y.carrier) :
    (moduleSectionsRestrictionFunctor f V :
      ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
        ModuleCat.{u} (sectionsRingOnOpen Y V)).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)))) := by
  exact @Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _ _ _
    (moduleSectionsRestrictionFunctor f V).toBoundedBelowDerived _
    ((HomotopyCategory.Plus.localizerMorphism_derives
      (moduleSectionsRestrictionFunctor f V).toBoundedBelowDerived).hasPointwiseRightDerivedFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Exact restriction of scalars already computes its bounded-below right derived functor. -/
theorem restrictionDerivedUnit_isIso (f : X ⟶ Y) (V : Opens Y.carrier) :
    IsIso (Functor.RightDerived.Bounded.unit.{u+1,u+1}
      (moduleSectionsRestrictionFunctor f V :
        ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
          ModuleCat.{u} (sectionsRingOnOpen Y V))) := by
  let G : ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
      ModuleCat.{u} (sectionsRingOnOpen Y V) := moduleSectionsRestrictionFunctor f V
  have hG : (HomotopyCategory.Plus.quasiIso
      (ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)))).IsInvertedBy
      G.toBoundedBelowDerived := by
    intro K L g hg
    have : IsIso (DerivedCategory.Plus.ι.map (G.toBoundedBelowDerived.map g)) := by
      change IsIso ((Functor.Homotopy.toDerived G).map g.hom)
      exact (Functor.RightDerived.Exact.isInvertedBy G) _ hg
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  exact Functor.isIso_of_isRightDerivedFunctor_of_inverts
    (L := (DerivedCategory.Plus.Qh :
      HomotopyCategory.Plus (ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V))) ⥤
        DerivedCategory.Plus (ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)))))
    (Functor.RightDerived.Bounded.functor.{u+1,u+1} G)
    (Functor.RightDerived.Bounded.unit.{u+1,u+1} G) hG

set_option backward.isDefEq.respectTransparency false in
/-- Localizing termwise scalar restriction agrees with the right derived restriction. -/
noncomputable def restrictionLocalizationIso (f : X ⟶ Y) (V : Opens Y.carrier) :
    (moduleSectionsRestrictionFunctor f V :
      ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
        ModuleCat.{u} (sectionsRingOnOpen Y V)).mapCochainComplexPlus ⋙
          DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙
        Functor.RightDerived.Bounded.functor.{u+1,u+1}
          (moduleSectionsRestrictionFunctor f V :
            ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
              ModuleCat.{u} (sectionsRingOnOpen Y V)) := by
  let G : ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V)) ⥤
      ModuleCat.{u} (sectionsRingOnOpen Y V) := moduleSectionsRestrictionFunctor f V
  letI : IsIso (Functor.RightDerived.Bounded.unit.{u+1,u+1} G) :=
    restrictionDerivedUnit_isIso f V
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.Homotopy.Plus.quotientIso G) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.quotient
      (ModuleCat.{u} (sectionsRingOnOpen X (preimageOpen f V))))
      (asIso (Functor.RightDerived.Bounded.unit.{u+1,u+1} G)) ≪≫
    (Functor.associator _ _ _).symm

/-- The two-stage functor obtained by deriving sections on `f ⁻¹ᵁ V` and then restriction of
scalars. -/
@[stacks 01EZ "derived sections/direct-image square source"]
abbrev source (f : X ⟶ Y) (V : Opens Y.carrier) :=
  Square.source (moduleSectionsEvaluationFunctor X (preimageOpen f V))
    (moduleSectionsRestrictionFunctor f V)

/-- The two-stage functor obtained by derived direct image followed by derived sections on `V`. -/
@[stacks 01EZ "derived sections/direct-image square target"]
abbrev target (f : X ⟶ Y) (V : Opens Y.carrier) :=
  Square.target (RingedSpace.Hom.pushforward f) (moduleSectionsEvaluationFunctor Y V)

/-- The one-stage/two-stage comparison for sections on the preimage open followed by restriction
of scalars. -/
@[stacks 01EZ "derived restricted-sections comparison"]
noncomputable abbrev sourceComparison (f : X ⟶ Y) (V : Opens Y.carrier) :=
  Functor.RightDerived.Composition.BoundedBelow.comparison
    (moduleSectionsEvaluationFunctor X (preimageOpen f V))
    (moduleSectionsRestrictionFunctor f V)

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of restriction of scalars makes the source composition comparison invertible. -/
@[stacks 01EZ "derived restricted-sections comparison isomorphism"]
noncomputable instance sourceComparison_isIso (f : X ⟶ Y) (V : Opens Y.carrier) :
    IsIso (sourceComparison f V) := by
  exact comparisonIsIsoOfSecondExact
    (moduleSectionsEvaluationFunctor X (preimageOpen f V))
    (moduleSectionsRestrictionFunctor f V)

/-- The canonical source composition isomorphism for the derived sections square. -/
@[stacks 01EZ "derived restricted-sections comparison isomorphism"]
noncomputable def sourceComparisonIso (f : X ⟶ Y) (V : Opens Y.carrier) :=
  asIso (sourceComparison f V)

/-- The one-stage/two-stage comparison for direct image followed by sections over `V`. -/
@[stacks 01EZ "derived direct-image sections comparison"]
noncomputable abbrev targetComparison (f : X ⟶ Y) (V : Opens Y.carrier) :=
  Functor.RightDerived.Composition.BoundedBelow.comparison
    (RingedSpace.Hom.pushforward f) (moduleSectionsEvaluationFunctor Y V)

/-- Pushforwards of injectives are acyclic for sections, so the target composition comparison is
canonically invertible. -/
@[stacks 01EZ "derived direct-image sections comparison isomorphism"]
noncomputable instance targetComparison_isIso (f : X ⟶ Y) (V : Opens Y.carrier) :
    IsIso (targetComparison f V) := sorry

/-- The canonical target composition isomorphism for the derived sections square. -/
@[stacks 01EZ "derived direct-image sections comparison isomorphism"]
noncomputable def targetComparisonIso (f : X ⟶ Y) (V : Opens Y.carrier) :=
  asIso (targetComparison f V)

/-- The bounded-below derived map between the two paths in the sections/direct-image square. -/
@[stacks 01EZ "derived sections and direct image"]
noncomputable def map (f : X ⟶ Y) (V : Opens Y.carrier) :
    source f V ⟶ target f V :=
  Square.mapOfIso (Module.Sections.Pushforward.comparisonIso f V).hom
    (sourceComparisonIso f V)

/-- The derived sections/direct-image map satisfies the canonical comparison equation. -/
@[stacks 01EZ "derived sections/direct-image square specification"]
abbrev IsMap (f : X ⟶ Y) (V : Opens Y.carrier)
    (η : source f V ⟶ target f V) : Prop :=
  Square.IsMapOfIso (Module.Sections.Pushforward.comparisonIso f V).hom
    (sourceComparisonIso f V) η

/-- The canonical derived sections/direct-image map satisfies its comparison specification. -/
@[stacks 01EZ "derived sections/direct-image square specification"]
theorem map_isMap (f : X ⟶ Y) (V : Opens Y.carrier) : IsMap f V (map f V) := by
  dsimp only [IsMap, map, Square.IsMapOfIso, Square.mapOfIso]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The bounded-below derived sections/direct-image map is invertible. -/
@[stacks 01EZ "derived sections/direct-image isomorphism"]
noncomputable instance map_isIso (f : X ⟶ Y) (V : Opens Y.carrier) :
    IsIso (map f V) := by
  let e := Functor.RightDerived.mapNatIso
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus X.Modules ⥤ DerivedCategory.Plus X.Modules)
    (HomotopyCategory.Plus.quasiIso X.Modules)
    (NatIso.toBoundedBelowDerived (Module.Sections.Pushforward.comparisonIso f V))
  letI : IsIso (Functor.RightDerived.Bounded.map
      (Module.Sections.Pushforward.comparisonIso f V).hom) := e.isIso_hom
  dsimp only [map, Square.mapOfIso]
  infer_instance

/-- Lemma 20.13.1: the natural isomorphism between derived sections on `f ⁻¹ᵁ V`, with scalars
restricted to `Γ(V, 𝒪_Y)`, and derived direct image followed by derived sections on `V`. -/
@[stacks 01EZ "derived sections and direct image"]
noncomputable def iso (f : X ⟶ Y) (V : Opens Y.carrier) : source f V ≅ target f V :=
  asIso (map f V)

/-- The component of the derived sections/direct-image isomorphism at a bounded-below complex. -/
@[stacks 01EZ "derived sections and direct image"]
noncomputable def appIso (f : X ⟶ Y) (V : Opens Y.carrier)
    (K : DerivedCategory.Plus X.Modules) :
    (source f V).obj K ≅ (target f V).obj K :=
  (iso f V).app K

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Pushforward
