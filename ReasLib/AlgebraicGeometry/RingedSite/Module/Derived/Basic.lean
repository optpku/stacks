module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.CategoryTheory.Abelian.StructureTransport
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Model

@[expose] public section

/-!
# Derived categories of modules on ringed sites

This module builds the unbounded derived category from the ordinary module category, and owns the
homotopy-level functors whose total derived functors define derived pullback and pushforward along
a morphism of ringed sites.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

set_option checkBinderAnnotations false

namespace RingedSite.RingPresentation

/-- Module sheaves over a sheaf of rings have the standard unbounded derived category. -/
instance moduleHasDerivedCategory.{z, u, v, w}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : Sheaf J RingCat.{w}) [UnivLE.{max u v, z}] :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)} (SheafOfModules.{z} O) :=
  HasDerivedCategory.standard (SheafOfModules.{z} O)

end RingedSite.RingPresentation

namespace RingedSite.Hom

/-- The canonical standard derived-category structure on module sheaves over a ringed site. -/
@[reducible]
noncomputable def moduleCat_hasDerivedCategory.{z, u, v, w}
    (X : RingedSite.{u, v, w}) [UnivLE.{max u v, z}] :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)} (ModuleCat.{z} X) :=
  HasDerivedCategory.standard (ModuleCat.{z} X)

namespace RingPresentation

/-- The standard derived-category structure on a ring-sheaf presentation. -/
@[stacks 0FPB "ringed-site derived-category presentation", reducible]
noncomputable def moduleHasDerivedCategory.{z, u, v, w}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : Sheaf J RingCat.{w}) [UnivLE.{max u v, z}] :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)}
      (SheafOfModules.{z} O) :=
  moduleCat_hasDerivedCategory (RingedSite.ofRingSheaf J O)

end RingPresentation

namespace CommRingPresentation

/-- The standard derived-category structure on a commutative ring-sheaf presentation. -/
@[stacks 0FPB "commutative ringed-site derived-category presentation", reducible]
noncomputable def moduleHasDerivedCategory.{z, u, v, w}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (O : Sheaf J CommRingCat.{w}) [UnivLE.{max u v, z}] :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)}
      (ringedSiteModuleCategory.{u, v, z, w} J O) :=
  moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)

end CommRingPresentation

/-- The unbounded derived category of module sheaves on a ringed site. -/
abbrev ModuleDerived.{z, u, v, w}
    (X : RingedSite.{u, v, w}) [UnivLE.{max u v, z}] :=
  @DerivedCategory.{max (max (max u v) w) (z + 1)}
    (ModuleCat.{z} X) inferInstance inferInstance (moduleCat_hasDerivedCategory X)

/-- The homotopy category of unbounded cochain complexes of module sheaves on a ringed site. -/
abbrev ModuleHomotopy.{z, u, v, w} (X : RingedSite.{u, v, w}) :=
  HomotopyCategory (ModuleCat.{z} X) (up ℤ)

/-- The quasi-isomorphisms used to localize the homotopy category of module sheaves. -/
abbrev ModuleQis.{z, u, v, w}
    (X : RingedSite.{u, v, w}) [UnivLE.{max u v, z}] :=
  HomotopyCategory.quasiIso (ModuleCat.{z} X) (up ℤ)

/-- The canonical localization from the homotopy category to the derived category of module
sheaves on a ringed site. -/
abbrev moduleLocalization.{z, u, v, w}
    (X : RingedSite.{u, v, w}) [UnivLE.{max u v, z}] :=
  @DerivedCategory.Qh.{max (max (max u v) w) (z + 1)}
    (ModuleCat.{z} X) inferInstance inferInstance (moduleCat_hasDerivedCategory X)

/-- The homotopy-to-derived functor induced by direct image on module sheaves. -/
abbrev modulePushforwardToDerived.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y) [UnivLE.{max uY vY, z}] :
    ModuleHomotopy.{z} X ⥤ ModuleDerived.{z} Y :=
  (modulePushforward.{z} f).mapHomotopyCategory (up ℤ) ⋙
    moduleLocalization.{z} Y

section

universe z uX vX uY vY w

/-- A Grothendieck-abelian source gives the ringed-site direct image its canonical total right
derived functor.  This bridge exposes the generic K-injective instance through the
`modulePushforwardToDerived` presentation used by ringed-site APIs. -/
@[stacks 05TH]
theorem modulePushforwardToDerived.hasRightDerived
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X) := by
  exact @Functor.RightDerived.KInjective.hasDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    (ModuleCat.{z} Y) inferInstance inferInstance (moduleCat_hasDerivedCategory.{z} Y)
    (modulePushforward.{z} f) inferInstance inferInstance

end

/-- The unbounded total right derived direct-image functor on module sheaves. -/
noncomputable abbrev modulePushforwardDerived.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)] :
    ModuleDerived.{z} X ⥤ ModuleDerived.{z} Y :=
  Functor.totalRightDerived (modulePushforwardToDerived.{z} f)
    (moduleLocalization.{z} X) (ModuleQis.{z} X)

section KInjectiveModel

universe z uX vX uY vY w

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [IsGrothendieckAbelian (ModuleCat.{z} X)]

/-- The specified K-injective model of module direct image, with its actual descended
augmentation. Its functor is constructed from K-injective replacement, rather than selected
from `HasRightDerivedFunctor`. -/
noncomputable def modulePushforwardKInjectiveModel :
    Functor.RightDerived.Model (modulePushforwardToDerived.{z} f)
      (moduleLocalization.{z} X) (ModuleQis.{z} X) where
  functor := Functor.KInjectiveModel.derived (modulePushforward.{z} f)
  unit := Functor.KInjectiveModel.Homotopy.unit (modulePushforward.{z} f)
  isRightDerived := Functor.KInjectiveModel.Homotopy.isRightDerived _

/-- The selected total right derived functor comes from the specified K-injective model.
The comparison is determined by the two universal properties and their structure maps. -/
noncomputable def modulePushforwardDerivedIsoKInjective
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)] :
    modulePushforwardDerived.{z} f ≅ (modulePushforwardKInjectiveModel.{z} f).functor :=
  Functor.RightDerived.Model.iso
    ⟨modulePushforwardDerived.{z} f,
      (modulePushforwardToDerived.{z} f).totalRightDerivedUnit
        (moduleLocalization.{z} X) (ModuleQis.{z} X), inferInstance⟩
    (modulePushforwardKInjectiveModel.{z} f)

/-- The K-injective comparison carries the selected derived unit to the actual augmentation. -/
@[reassoc]
theorem modulePushforwardDerivedIsoKInjective_unit
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)] :
    (modulePushforwardToDerived.{z} f).totalRightDerivedUnit
        (moduleLocalization.{z} X) (ModuleQis.{z} X) ≫
      Functor.whiskerLeft (moduleLocalization.{z} X)
        (modulePushforwardDerivedIsoKInjective.{z} f).hom =
      (modulePushforwardKInjectiveModel.{z} f).unit :=
  Functor.RightDerived.Model.unit_iso_hom
    ⟨modulePushforwardDerived.{z} f,
      (modulePushforwardToDerived.{z} f).totalRightDerivedUnit
        (moduleLocalization.{z} X) (ModuleQis.{z} X), inferInstance⟩
    (modulePushforwardKInjectiveModel.{z} f)

end KInjectiveModel

/-- The homotopy-to-derived functor induced by inverse image on module sheaves. -/
abbrev modulePullbackToDerived.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [(f.modulePushforward.{z}).IsRightAdjoint] :
    ModuleHomotopy.{z} Y ⥤ ModuleDerived.{z} X :=
  (modulePullback.{z} f).mapHomotopyCategory (up ℤ) ⋙
    moduleLocalization.{z} X

section

universe z uX vX uY vY w

/-- The generic `Functor.Homotopy.toDerived` spelling of module pullback has the same canonical
total-left-derived-functor witness as the homotopy-adjunction presentation. -/
theorem modulePullback.DerivedCategory.hasLeftDerived
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [hDerived : Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)] :
    Functor.HasLeftDerivedFunctor
      (@Functor.Homotopy.toDerived
        (ModuleCat.{z} Y) inferInstance inferInstance
        (ModuleCat.{z} X) inferInstance inferInstance (moduleCat_hasDerivedCategory X)
        (modulePullback.{z} f) inferInstance)
      (ModuleQis.{z} Y) := hDerived

end

/-- The unbounded total left derived inverse-image functor on module sheaves. -/
noncomputable abbrev modulePullbackDerived.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)] :
    ModuleDerived.{z} Y ⥤ ModuleDerived.{z} X :=
  Functor.totalLeftDerived (modulePullbackToDerived.{z} f)
    (moduleLocalization.{z} Y) (ModuleQis.{z} Y)

end RingedSite.Hom

/- The notation is scoped so ordinary ReasLib imports do not alter parsing globally.  It mirrors the
ringed-space derived-pushforward notation while pointing at the site-level canonical owner. -/
namespace RingedSiteDerived

/-- Notation for the total derived direct image on ringed-site modules. -/
scoped notation:max "R(" f ")_*" =>
  RingedSite.Hom.modulePushforwardDerived f

/-- Notation for the total derived inverse image on ringed-site modules. -/
scoped notation:max "L(" f ")^*" =>
  RingedSite.Hom.modulePullbackDerived f

end RingedSiteDerived


namespace RingedSite.NativeDerived

universe z u v w

variable (X : RingedSite.{u, v, w}) [a : Abelian (ModuleCat.{z} X)]

/-- The abelian structure on module sheaves with their native addition of morphisms. -/
@[reducible]
def abelian : Abelian (ModuleCat.{z} X) where
  toPreadditive := SheafOfModules.instPreadditive X.structureSheaf
  toIsNormalMonoCategory := by
    have h : @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
        a.toPreadditive =
        @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
          (SheafOfModules.instPreadditive X.structureSheaf) := Subsingleton.elim _ _
    exact h ▸ a.toIsNormalMonoCategory
  toIsNormalEpiCategory := by
    have h : @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
        a.toPreadditive =
        @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
          (SheafOfModules.instPreadditive X.structureSheaf) := Subsingleton.elim _ _
    exact h ▸ a.toIsNormalEpiCategory
  has_finite_products := a.has_finite_products
  has_kernels := by
    have h : @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
        a.toPreadditive =
        @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
          (SheafOfModules.instPreadditive X.structureSheaf) := Subsingleton.elim _ _
    exact h ▸ a.has_kernels
  has_cokernels := by
    have h : @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
        a.toPreadditive =
        @Preadditive.preadditiveHasZeroMorphisms (ModuleCat.{z} X) _
          (SheafOfModules.instPreadditive X.structureSheaf) := Subsingleton.elim _ _
    exact h ▸ a.has_cokernels

/-- The normalized abelian structure uses native module-sheaf preadditivity. -/
theorem abelian_toPreadditive :
    (abelian X).toPreadditive = SheafOfModules.instPreadditive X.structureSheaf := rfl

/-- Native module sheaves have homology for their native zero morphisms. -/
theorem categoryWithHomology :
    @CategoryWithHomology (ModuleCat.{z} X) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (SheafOfModules.instPreadditive X.structureSheaf)) :=
  @CategoryTheory.categoryWithHomology_of_abelian _ _ (abelian X)

/-- The standard derived-category construction for the normalized module category. -/
@[reducible]
def hasDerivedCategory :=
  @HasDerivedCategory.standard (ModuleCat.{z} X) _ (abelian X)

/-- The unbounded standard derived category of module sheaves. -/
abbrev category :=
  @DerivedCategory (ModuleCat.{z} X) _ (abelian X) (hasDerivedCategory X)

/-- Quasi-isomorphisms in the native homotopy category of module sheaves. -/
abbrev quasiIso : MorphismProperty (Hom.ModuleHomotopy.{z} X) :=
  @HomotopyCategory.quasiIso (ModuleCat.{z} X) _ ℤ (up ℤ)
    (SheafOfModules.instPreadditive X.structureSheaf) (categoryWithHomology X)

/-- Localization of the native module homotopy category into its standard derived category. -/
abbrev localization : Hom.ModuleHomotopy.{z} X ⥤ category X :=
  @DerivedCategory.Qh (ModuleCat.{z} X) _ (abelian X) (hasDerivedCategory X)

/-- The native homotopy-to-derived functor localizes at quasi-isomorphisms. -/
theorem localizationIsLocalization :
    (localization X).IsLocalization (quasiIso X) := by
  dsimp only [localization, quasiIso]
  infer_instance

end RingedSite.NativeDerived
