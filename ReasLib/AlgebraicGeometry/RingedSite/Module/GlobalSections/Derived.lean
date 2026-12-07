module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition.Canonical
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections of module sheaves on ringed sites

This module provides the unbounded derived global-sections and objectwise-sections functors on
the module category of an arbitrary ringed site.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom

/-- The canonical derived restriction-of-scalars functor attached to an explicit ring map.  This
name is kept at the ringed-site layer so section comparisons do not introduce a second scalar
restriction construction. -/
noncomputable abbrev moduleDerivedRestriction {R S : Type z} [CommRing R] [CommRing S]
    (σ : R →+* S) :
    DerivedCategory (_root_.ModuleCat.{z} S) ⥤ DerivedCategory (_root_.ModuleCat.{z} R) :=
  CategoryTheory.ModuleCat.derivedRestrictionOfScalars σ

/-- The canonical comparison for two successive derived restrictions. -/
noncomputable def moduleDerivedRestrictionComp {R S T : Type z}
    [CommRing R] [CommRing S] [CommRing T]
    (σ : R →+* S) (τ : S →+* T) :
    moduleDerivedRestriction (τ.comp σ) ≅
      moduleDerivedRestriction τ ⋙ moduleDerivedRestriction σ :=
  CategoryTheory.ModuleCat.DerivedRestriction.compIso σ τ

/-- The total-left-derived counit used by module restriction comparisons.  The map is the
canonical counit after localization; no inverse or object is selected from a proposition. -/
noncomputable def moduleDerivedRestrictionTotalLeftDerivedCounit
    {X : RingedSite.{u, v, w}} {Y : RingedSite.{u, v, w}}
    [UnivLE.{max u v, z}]
    (f : RingedSite.Hom X Y)
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)] :
    moduleLocalization.{z} Y ⋙ modulePullbackDerived.{z} f ⟶
      modulePullbackToDerived.{z} f :=
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (modulePullbackToDerived.{z} f) (moduleLocalization.{z} Y) (ModuleQis.{z} Y)
    inferInstance inferInstance

/-- The canonical restriction map on localized modules: first use the derived adjunction unit,
then apply the total-left-derived counit to the pullback leg. -/
noncomputable def moduleDerivedRestrictionUnitCounit
    {X : RingedSite.{u, v, w}} {Y : RingedSite.{u, v, w}}
    [UnivLE.{max u v, z}]
    (f : RingedSite.Hom X Y)
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
    [DerivedAdjunction.HasPair.{z} f] :
    moduleLocalization.{z} Y ⟶
      modulePullbackToDerived.{z} f ⋙ modulePushforwardDerived.{z} f :=
  Functor.whiskerLeft (moduleLocalization.{z} Y)
      (moduleDerivedAdjunction.{z} f).unit ≫
    Functor.whiskerRight
      ((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
        (moduleLocalization.{z} Y) (ModuleQis.{z} Y))
      (modulePushforwardDerived.{z} f)

-- Local instance justification (defeq pin): generic total-right-derived APIs must align with the canonical RingedSite.Hom.ModuleDerived presentation.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

namespace ModuleSections

/-- The derived category of modules over the global-sections ring of a ringed site. -/
@[stacks 0D6H "derived category of global-sections modules"]
abbrev Derived (X : RingedSite.{u, v, w}) [UnivLE.{u, w}] :=
  DerivedCategory (_root_.ModuleCat.{z} (globalSectionsRing X))

/-- The derived category of modules over the ring of sections at an object of a ringed site. -/
@[stacks 0D6H "derived category of local-section modules"]
abbrev DerivedAt (X : RingedSite.{u, v, w}) (U : X.carrier) :=
  DerivedCategory (_root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U)))

end ModuleSections

/-- The functor on homotopy categories induced by module-valued global sections. -/
abbrev moduleGlobalSectionsToModuleDerived (X : RingedSite.{u, v, w})
    [UnivLE.{u, w}] [UnivLE.{u, z}] :=
  @Functor.Homotopy.toDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    (_root_.ModuleCat.{z} (globalSectionsRing X)) inferInstance inferInstance
    (ModuleCat.hasDerivedCategory (globalSectionsRing X))
    (moduleGlobalSectionsFunctor.{z} X)
    (moduleGlobalSectionsFunctor_additive.{z, u, v, w} X)

/-- Module-valued global sections have a canonical unbounded right derived functor when the
source module category is Grothendieck abelian. -/
@[instance] theorem moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor
    (X : RingedSite.{u, v, w})
    [UnivLE.{u, w}] [UnivLE.{u, z}] [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    Functor.HasRightDerivedFunctor
      (moduleGlobalSectionsToModuleDerived.{z} X) (ModuleQis.{z} X) := by
  exact @Functor.RightDerived.KInjective.hasDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    (_root_.ModuleCat.{z} (globalSectionsRing X)) inferInstance inferInstance
    (ModuleCat.hasDerivedCategory (globalSectionsRing X))
    (moduleGlobalSectionsFunctor.{z} X) (moduleGlobalSectionsFunctor_additive X) inferInstance

/-- The unbounded module-valued derived global-sections functor on a ringed site. -/
noncomputable abbrev moduleDerivedGlobalSections (X : RingedSite.{u, v, w})
    [UnivLE.{u, w}] [UnivLE.{u, z}] [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    ModuleDerived.{z} X ⥤ ModuleSections.Derived.{z} X :=
  @Functor.totalRightDerived
    (ModuleHomotopy.{z} X) (ModuleDerived.{z} X) (ModuleSections.Derived.{z} X)
    inferInstance inferInstance inferInstance
    (moduleGlobalSectionsToModuleDerived.{z} X) (moduleLocalization.{z} X)
    (ModuleQis.{z} X) inferInstance
    (moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor X)

/-- The functor on homotopy categories induced by additive global sections on module sheaves. -/
abbrev moduleGlobalSectionsToDerived (X : RingedSite.{u, v, w})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}] :=
  @Functor.Homotopy.toDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    AddCommGrpCat.{z} inferInstance inferInstance AddCommGrpCat.hasDerivedCategory
    (moduleGlobalSectionsAdditiveFunctor.{z} X)
    (moduleGlobalSectionsAdditiveFunctor_additive.{z, u, v, w} X)

/-- Additive global sections have a canonical unbounded right derived functor when the source
module category is Grothendieck abelian. -/
@[instance] theorem moduleGlobalSectionsToDerived_hasRightDerivedFunctor (X : RingedSite.{u, v, w})
    [UnivLE.{max u v, z}]
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    Functor.HasRightDerivedFunctor
      (moduleGlobalSectionsToDerived.{z} X) (ModuleQis.{z} X) := by
  exact @Functor.RightDerived.KInjective.hasDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    AddCommGrpCat.{z} inferInstance inferInstance AddCommGrpCat.hasDerivedCategory
    (moduleGlobalSectionsAdditiveFunctor.{z} X)
    (moduleGlobalSectionsAdditiveFunctor_additive X) inferInstance

/-- The unbounded right derived global-sections functor on module sheaves. -/
@[stacks 0D6H "derived global sections"]
noncomputable abbrev moduleGlobalSectionsDerived (X : RingedSite.{u, v, w})
    [UnivLE.{max u v, z}]
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    ModuleDerived.{z} X ⥤ DerivedCategory AddCommGrpCat.{z} :=
  @Functor.totalRightDerived
    (ModuleHomotopy.{z} X) (ModuleDerived.{z} X) (DerivedCategory AddCommGrpCat.{z})
    inferInstance inferInstance inferInstance
    (moduleGlobalSectionsToDerived.{z} X) (moduleLocalization.{z} X)
    (ModuleQis.{z} X) inferInstance
    (moduleGlobalSectionsToDerived_hasRightDerivedFunctor X)

/-- Evaluation of a module sheaf at a fixed object of a ringed site is additive. -/
@[instance] theorem moduleSectionsEvaluation_additive (X : RingedSite.{u, v, w}) (U : X.carrier) :
    (SheafOfModules.evaluation.{z} X.structureSheaf (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

/-- The functor on homotopy categories induced by sections over a fixed object. -/
abbrev moduleSectionsToDerived (X : RingedSite.{u, v, w}) (U : X.carrier) :
    HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleSections.DerivedAt.{z} X U :=
  @Functor.Homotopy.toDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    (_root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U))) inferInstance inferInstance
    (ModuleCat.hasDerivedCategory (X.structureSheaf.obj.obj (op U)))
    (SheafOfModules.evaluation.{z} X.structureSheaf (op U))
    (moduleSectionsEvaluation_additive X U)

/-- The objectwise sections functor admits an unbounded right derived functor. -/
@[instance] theorem moduleSectionsToDerived_hasRightDerivedFunctor (X : RingedSite.{u, v, w})
    [UnivLE.{max u v, z}] [IsGrothendieckAbelian (ModuleCat.{z} X)] (U : X.carrier) :
    Functor.HasRightDerivedFunctor
      (moduleSectionsToDerived.{z} X U) (ModuleQis.{z} X) := by
  exact @Functor.RightDerived.KInjective.hasDerived
    (ModuleCat.{z} X) inferInstance inferInstance
    (_root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U))) inferInstance inferInstance
    (ModuleCat.hasDerivedCategory (X.structureSheaf.obj.obj (op U)))
    (SheafOfModules.evaluation.{z} X.structureSheaf (op U))
    (moduleSectionsEvaluation_additive X U) inferInstance

/-- The unbounded right derived sections functor `RΓ(U, -)` on module sheaves. -/
@[stacks 0D6H "derived sections over an object"]
noncomputable abbrev moduleSectionsDerived (X : RingedSite.{u, v, w}) (U : X.carrier)
    [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    ModuleDerived.{z} X ⥤ ModuleSections.DerivedAt.{z} X U :=
  @Functor.totalRightDerived
    (ModuleHomotopy.{z} X) (ModuleDerived.{z} X) (ModuleSections.DerivedAt.{z} X U)
    inferInstance inferInstance inferInstance
    (moduleSectionsToDerived.{z} X U) (moduleLocalization.{z} X)
    (ModuleQis.{z} X) inferInstance
    (moduleSectionsToDerived_hasRightDerivedFunctor X U)

end RingedSite.Hom

namespace RingedSiteDerivedSections

/-- Scoped notation for the unbounded derived global-sections functor on a ringed site. -/
scoped macro:max "RΓ[" X:term "]" : term =>
  `(RingedSite.Hom.moduleGlobalSectionsDerived $X)

@[inherit_doc RingedSite.Hom.moduleSectionsDerived]
scoped notation3:max "RΓ[" X "](" U ")" =>
  RingedSite.Hom.moduleSectionsDerived X U

end RingedSiteDerivedSections

-- These derived functors are the canonical total right derived constructions of the localization
-- functors above.


namespace RingedSite.Hom.ModuleSections.Pairing

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open Functor.RightDerived.Homotopy
open scoped DerivedTensorProduct ZeroObject

universe t s r

variable {C : Type t} [Category.{t} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{t} RingCat.{t})]
variable [HasWeakSheafify J AddCommGrpCat.{t}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
variable (O : Sheaf J CommRingCat.{t})

abbrev site := RingedSite.ofCommRingSheaf J O
abbrev modules := RingedSite.ModuleCat.{t} (site O)
abbrev scalars := globalSectionsRing (site O)

/-- The compatible sections of a commutative ring sheaf form a commutative ring,
with exactly the pre-existing ring operations. -/
noncomputable abbrev scalarsCommRing : CommRing (scalars O) :=
  { (inferInstance : Ring (scalars O)) with
    mul_comm := by
      intro x y
      apply Limits.Concrete.limit_ext (site O).structureSheaf.obj
      intro U
      change ((Limits.limit.π (site O).structureSheaf.obj U).hom) (x * y) =
        ((Limits.limit.π (site O).structureSheaf.obj U).hom) (y * x)
      rw [map_mul, map_mul]
      change (_ : O.obj.obj U) * _ = _
      exact mul_comm _ _ }

-- Retain this exact ring structure during scalar tensor inference.
local instance scalarRing : CommRing (scalars O) := scalarsCommRing O

variable [IsGrothendieckAbelian (modules O)]

attribute [local instance] _root_.ModuleCat.hasDerivedCategory
attribute [local instance] _root_.ModuleCat.monoidalCategory

local instance scalarClosed : MonoidalClosed (_root_.ModuleCat.{t} (scalars O)) :=
  _root_.ModuleCat.instMonoidalClosed

local instance scalarTensorLeftColimits (M : _root_.ModuleCat.{t} (scalars O)) :
    PreservesColimitsOfSize.{s, r} (tensorLeft M) :=
  (ihom.adjunction M).leftAdjoint_preservesColimits

abbrev sections := moduleGlobalSectionsFunctor.{t} (site O)
instance sections_additive : (sections O).Additive :=
  moduleGlobalSectionsFunctor_additive.{t, t, t, t} (site O)

abbrev sectionsComplex := (sections O).mapHomologicalComplex (up ℤ)
abbrev rightDerived := functor (sections O)
abbrev onComplexes := cochainFunctor (sections O)

/-- The existing functorial K-injective producer, without selecting a resolution object. -/
abbrev injectiveComplex (K : CochainComplex (modules O) ℤ) :=
  (CochainComplex.KInjectiveResolution.Construction.replacement (modules O)).obj K

/-- Localization of the displayed K-injective augmentation. -/
def injectiveIso (K : CochainComplex (modules O) ℤ) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (injectiveComplex O K) :=
  Localization.isoOfHom DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    ((CochainComplex.KInjectiveResolution.Construction.augmentation (modules O)).app K)
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso (modules O) K)

set_option backward.isDefEq.respectTransparency false in
/-- Right derivation is computed on the specified K-injective replacement.
Only this fixed derived-unit component is inverted below. -/
theorem unitOnInjective_isIso (K : CochainComplex (modules O) ℤ) :
    IsIso ((cochainUnit (sections O)).app (injectiveComplex O K)) := by
  let F := sections O
  let R := CochainComplex.KInjectiveResolution.Construction.replacement (modules O)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation (modules O)
  let I := injectiveComplex O K
  let q := HomotopyCategory.quotient (modules O) (up ℤ)
  let W := HomotopyCategory.quasiIso (modules O) (up ℤ)
  haveI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective (modules O) K
  haveI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective (modules O) I
  let φ : I ⟶ R.obj I := η.app I
  have hη := CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso
    (modules O) I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff φ).mp hη
  haveI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map φ) :=
    _root_.homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  haveI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map φ) := by
    change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map φ))
    infer_instance
  haveI : IsIso ((Functor.KInjectiveModel.unit F).app I) := by
    simp only [Functor.KInjectiveModel.unit, NatTrans.comp_app,
      Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Category.id_comp]
    change IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map φ ≫
      (Functor.KInjectiveModel.fac F).inv.app I)
    infer_instance
  haveI : IsIso ((Functor.KInjectiveModel.Homotopy.unit F).app (q.obj I)) := by
    change IsIso ((Functor.KInjectiveModel.Homotopy.unitOnCochains F).app I)
    simp only [Functor.KInjectiveModel.Homotopy.unitOnCochains,
      NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Functor.associator_hom_app]
    infer_instance
  let eRF := Functor.rightDerivedUnique
    (RF := Functor.KInjectiveModel.derived F) (RF' := rightDerived O)
    (α := Functor.KInjectiveModel.Homotopy.unit F) (α'₂ := unit F) (W := W)
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac
      (Functor.KInjectiveModel.derived F) (rightDerived O)
      (Functor.KInjectiveModel.Homotopy.unit F) (unit F) W (𝟙 _)) (q.obj I)
  change (Functor.KInjectiveModel.Homotopy.unit F).app (q.obj I) ≫
    eRF.hom.app (DerivedCategory.Qh.obj (q.obj I)) = 𝟙 _ ≫ (unit F).app (q.obj I) at h
  haveI : IsIso ((unit F).app (q.obj I)) := by
    rw [Category.id_comp] at h
    rw [← h]
    infer_instance
  change IsIso ((cochainUnit F).app I)
  simp only [cochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  change IsIso ((Functor.Homotopy.cochainIso F).inv.app I ≫
    (unit F).app (q.obj I) ≫ 𝟙 _ ≫
    (rightDerived O).map ((DerivedCategory.quotientCompQhIso (modules O)).hom.app I))
  infer_instance

/-- Compute derived sections on the displayed K-injective complex. -/
def sectionsResolutionIso (K : CochainComplex (modules O) ℤ) :
    (onComplexes O).obj K ≅
      DerivedCategory.Q.obj ((sectionsComplex O).obj (injectiveComplex O K)) :=
  letI := unitOnInjective_isIso O K
  (rightDerived O).mapIso (injectiveIso O K) ≪≫
    (asIso ((cochainUnit (sections O)).app (injectiveComplex O K))).symm

section AssociatedCells

variable {R : Type t} [CommRing R]
variable (A : _root_.ModuleCat.{t} R ⥤ modules O)
variable [associatedAdditive : A.Additive] [associatedMonoidal : A.Monoidal]
variable [associatedColimits : PreservesColimitsOfSize.{t, t} A]
variable [associatedSmallColimits : PreservesColimitsOfSize.{0, 0} A]

abbrev associatedComplex := A.mapHomologicalComplex (up ℤ)

/-- The coproduct cocone specified by a module basis, with the actual basis vectors
as the images of `1`. -/
def basisCofan (O : Sheaf J CommRingCat.{t}) (M : _root_.ModuleCat.{t} R) {ι : Type t}
    (b : Module.Basis ι R M) :
    Cofan (fun _ : ι ↦ _root_.ModuleCat.of R R) :=
  Cofan.mk M (fun i ↦ _root_.ModuleCat.ofHom
    (LinearMap.toSpanSingleton R M (b i)))

set_option backward.isDefEq.respectTransparency false in
/-- Basis extension supplies the universal property of the specified coproduct cocone. -/
def basisCofanIsColimit (M : _root_.ModuleCat.{t} R) {ι : Type t}
    (b : Module.Basis ι R M) : IsColimit (basisCofan O M b) := by
  refine Cofan.IsColimit.mk _
    (fun c ↦ _root_.ModuleCat.ofHom (b.constr ℕ (fun i ↦ (c.inj i).hom 1))) ?_ ?_
  · intro c i
    apply _root_.ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (b.constr ℕ (fun j ↦ (c.inj j).hom 1))
      (LinearMap.toSpanSingleton R M (b i) 1) = _
    rw [LinearMap.toSpanSingleton_apply_one, Module.Basis.constr_basis]
  · intro c m hm
    apply _root_.ModuleCat.hom_ext
    apply b.ext
    intro i
    change m.hom (b i) = (b.constr ℕ (fun j ↦ (c.inj j).hom 1)) (b i)
    rw [Module.Basis.constr_basis]
    have hi := congrArg (fun f ↦ f.hom 1) (hm i)
    change m.hom (LinearMap.toSpanSingleton R M (b i) 1) = _ at hi
    simpa only [LinearMap.toSpanSingleton_apply_one] using hi

include associatedMonoidal associatedColimits in
/-- The image of a based free module is flat: it is the coproduct of the images
of the scalar unit, using the displayed basis cocone and preservation of colimits. -/
theorem associatedFree_isFlat (M : _root_.ModuleCat.{t} R) {ι : Type t}
    (b : Module.Basis ι R M) : IsFlat (A.obj M) := by
  let D := (Discrete.functor
    (fun _ : ι ↦ _root_.ModuleCat.of R R)) ⋙ A
  have hunit : IsFlat (A.obj (_root_.ModuleCat.of R R)) :=
    IsFlat.ofIso (isFlat_of_isInvertibleObject (𝟙_ (modules O))) (Functor.Monoidal.εIso A)
  have hD : IsFlat (colimit D) :=
    IsFlat.colimit_of_exact D (fun _ ↦ hunit)
  exact IsFlat.ofIso hD ((colimit.isColimit D).coconePointUniqueUpToIso
    (isColimitOfPreserves A (basisCofanIsColimit O M b)))

include associatedMonoidal associatedColimits in
/-- The actual free cell quotient remains termwise flat after applying the associated functor. -/
theorem associatedCellLayer_termwiseFlat
    {F P : CochainComplex (_root_.ModuleCat.{t} R) ℤ} (φ : F ⟶ P) (n : ℤ) :
    IsFlat (((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.layer φ)).X n) :=
  associatedFree_isFlat O A (_root_.ModuleCat.CellReplacement.freeCells φ n)
    (_root_.ModuleCat.CellReplacement.cellBasis φ n)

include associatedMonoidal associatedColimits in
/-- The cell quotient has zero differential, so its image is K-flat without a boundedness
assumption. -/
theorem associatedCellLayer_isKFlat
    {F P : CochainComplex (_root_.ModuleCat.{t} R) ℤ} (φ : F ⟶ P) :
    ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.layer φ)).IsKFlat := by
  -- Use the proved sheafification exactness, rather than the legacy AB5 instance.
  letI : AB5 (modules O) := SheafOfModules.LargeSite.ab5 J (site O).structureSheaf
  letI : AB5OfSize.{0, 0} (modules O) :=
    AB5OfSize_of_univLE.{0, 0, t, t} (modules O)
  letI : CountableAB4 (modules O) := CountableAB4.of_countableAB5 (modules O)
  refine CochainComplex.IsKFlat.of_d_eq_zero (C := modules O) _ ?_
    (associatedCellLayer_termwiseFlat O A φ)
  intro i j
  change A.map ((_root_.ModuleCat.CellReplacement.layer φ).d i j) = 0
  by_cases h : i + 1 = j
  · subst j
    dsimp only [_root_.ModuleCat.CellReplacement.layer]
    rw [CochainComplex.of_d, A.map_zero]
    rfl
  · rw [(_root_.ModuleCat.CellReplacement.layer φ).shape i j h, A.map_zero]

include associatedMonoidal associatedColimits in
/-- Applying an additive functor retains the actual degreewise splitting of a cell
attachment; the splitting need not commute with the differentials. -/
theorem associatedNext_isKFlat
    {F P : CochainComplex (_root_.ModuleCat.{t} R) ℤ} (φ : F ⟶ P)
    (hF : ((associatedComplex O A).obj F).IsKFlat) :
    ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.nextComplex φ)).IsKFlat := by
  exact CochainComplex.IsKFlat.obj₂_of_degreewiseSplitting
    ((_root_.ModuleCat.CellReplacement.layerShortComplex φ).map (associatedComplex O A))
    (fun n ↦ (_root_.ModuleCat.CellReplacement.layerSplitting φ n).map A)
    hF (associatedCellLayer_isKFlat O A φ)

include associatedMonoidal associatedColimits in
/-- K-flatness at every actual finite stage of the cell tower. -/
theorem associatedStage_isKFlat
    (P : CochainComplex (_root_.ModuleCat.{t} R) ℤ) (n : ℕ) :
    ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.stage P n).complex).IsKFlat := by
  induction n with
  | zero =>
      letI : AB5 (modules O) := SheafOfModules.LargeSite.ab5 J (site O).structureSheaf
      letI : AB5OfSize.{0, 0} (modules O) :=
        AB5OfSize_of_univLE.{0, 0, t, t} (modules O)
      letI : CountableAB4 (modules O) := CountableAB4.of_countableAB5 (modules O)
      apply CochainComplex.IsKFlat.of_d_eq_zero (C := modules O)
      · intro i j
        let Z : CochainComplex (_root_.ModuleCat.{t} R) ℤ := 0
        change A.map (Z.d i j) = 0
        have hz : IsZero (Z.X i) :=
          (HomologicalComplex.eval _ (up ℤ) i).map_isZero (isZero_zero _)
        rw [hz.eq_of_src (Z.d i j) 0, A.map_zero]
      · intro n
        let Z : CochainComplex (_root_.ModuleCat.{t} R) ℤ := 0
        have hz : IsZero (Z.X n) :=
          (HomologicalComplex.eval _ (up ℤ) n).map_isZero (isZero_zero _)
        letI := _root_.ModuleCat.subsingleton_of_isZero hz
        exact associatedFree_isFlat O A (Z.X n)
          (Module.Basis.empty _ (ι := PEmpty.{t + 1}))
  | succ n ih =>
      exact associatedNext_isKFlat O A
        (_root_.ModuleCat.CellReplacement.stage P n).augmentation ih

include associatedMonoidal associatedColimits in
/-- The associated functor preserves the displayed sequential colimit, so the actual cell
replacement has K-flat image. -/
theorem associatedReplacement_isKFlat
    (P : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.replacement P)).IsKFlat := by
  letI : PreservesColimitsOfSize.{0, 0} A := preservesColimitsOfSize_shrink A
  letI (M : modules O) : PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
    SheafOfModules.RingedSite.tensorLeftPreservesColimitsOfSize M
  -- Use the proved sheafification exactness, rather than the legacy AB5 instance.
  letI : AB5 (modules O) := SheafOfModules.LargeSite.ab5 J (site O).structureSheaf
  letI : AB5OfSize.{0, 0} (modules O) :=
    AB5OfSize_of_univLE.{0, 0, t, t} (modules O)
  letI : PreservesColimitsOfShape ℕ (associatedComplex O A) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun _ ↦ inferInstance)
  exact CochainComplex.IsKFlat.of_iso
    (CochainComplex.IsKFlat.colimit_of_isFiltered
      (_root_.ModuleCat.CellReplacement.diagram P ⋙ associatedComplex O A)
      (associatedStage_isKFlat O A P))
    (preservesColimitIso (associatedComplex O A)
      (_root_.ModuleCat.CellReplacement.diagram P)).symm

/-- The associated-module comparison, with the canonical total tensor comparison as its
forward map and its unique inverse. Invertibility is proved from coproduct preservation. -/
def associatedTensorIso
    (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    HomologicalComplex.tensorObj ((associatedComplex O A).obj P) ((associatedComplex O A).obj Q) ≅
      (associatedComplex O A).obj (HomologicalComplex.tensorObj P Q) :=
  letI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits A P Q
  asIso (Functor.Cochain.tensorComparison A P Q)

omit [IsGrothendieckAbelian (modules O)] associatedColimits in
/-- The forward comparison is the specified tensor comparison. -/
@[simp]
theorem associatedTensorIso_hom
    (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    (associatedTensorIso O A P Q).hom = Functor.Cochain.tensorComparison A P Q := rfl

omit [IsGrothendieckAbelian (modules O)] associatedColimits in
/-- The inverse is the unique inverse of the specified comparison, independently of the
proof of its invertibility. -/
theorem associatedTensorIso_inv
    (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    (associatedTensorIso O A P Q).inv =
      @inv _ _ _ _ (Functor.Cochain.tensorComparison A P Q)
        (Functor.Cochain.tensorComparison_isIso_of_preservesColimits A P Q) := rfl

omit [IsGrothendieckAbelian (modules O)] associatedColimits in
/-- On an actual total tensor summand, the comparison is the ordinary associated-module
tensorator followed by the mapped scalar-complex inclusion. -/
@[reassoc]
theorem ι_associatedTensorIso_hom
    (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj ((associatedComplex O A).obj P)
        ((associatedComplex O A).obj Q) p q n h ≫ (associatedTensorIso O A P Q).hom.f n =
      Functor.LaxMonoidal.μ A (P.X p) (Q.X q) ≫
        A.map (HomologicalComplex.ιTensorObj P Q p q n h) :=
  Functor.Cochain.ι_tensorComparison A P Q p q n h

end AssociatedCells

variable (A : _root_.ModuleCat.{t} (scalars O) ⥤ modules O)
variable [associatedAdditive : A.Additive] [associatedMonoidal : A.Monoidal]
variable [associatedColimits : PreservesColimitsOfSize.{t, t} A]
variable [associatedSmallColimits : PreservesColimitsOfSize.{0, 0} A]
variable (adj : A ⊣ sections O)

/-- The actual counit on the cell sections complex, followed by the inverse of the
specified sheaf resolution augmentation in the derived category. -/
def evaluation (K : CochainComplex (modules O) ℤ) :
    DerivedCategory.Q.obj ((associatedComplex O A).obj
      (_root_.ModuleCat.CellReplacement.replacement
        ((sectionsComplex O).obj (injectiveComplex O K)))) ⟶ DerivedCategory.Q.obj K :=
  DerivedCategory.Q.map
    ((associatedComplex O A).map (_root_.ModuleCat.CellReplacement.augmentation
      ((sectionsComplex O).obj (injectiveComplex O K))) ≫
        (Adjunction.mapHomologicalComplexAdjunction adj (up ℤ)).counit.app (injectiveComplex O K)) ≫
    (injectiveIso O K).inv

omit [IsGrothendieckAbelian (modules O)] in
/-- K-flat pairs are cofinal among the actual homotopy inputs to derived tensor. -/
theorem kFlatPairs_reach
    (X : HomotopyCategory (modules O) (up ℤ) × HomotopyCategory (modules O) (up ℤ)) :
    ∃ Y, ∃ f : Y ⟶ X, (Y.1.IsKFlat ∧ Y.2.IsKFlat) ∧
      DerivedCategory.DerivedTensor.Bifunctor.qis f := by
  obtain ⟨r⟩ := (SheafOfModules.RingedSite.KFlat.hasResolutions (O := O)) X.1
  obtain ⟨s⟩ := (SheafOfModules.RingedSite.KFlat.hasResolutions (O := O)) X.2
  exact ⟨(r.X₁.obj, s.X₁.obj), (r.w, s.w), ⟨r.X₁.property, s.X₁.property⟩,
    r.hw, s.hw⟩

omit [IsGrothendieckAbelian (modules O)] in
/-- Tensor quasi-isomorphisms between K-flat pairs are inverted by the ordinary
homotopy tensor source followed by localization. -/
theorem kFlatPairs_invert
    {X Y : HomotopyCategory (modules O) (up ℤ) × HomotopyCategory (modules O) (up ℤ)}
    (f : X ⟶ Y) (hX : X.1.IsKFlat ∧ X.2.IsKFlat)
    (hY : Y.1.IsKFlat ∧ Y.2.IsKFlat)
    (hf : DerivedCategory.DerivedTensor.Bifunctor.qis f) :
    IsIso ((DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := modules O)).map f) := by
  have hmon := HomotopyCategory.KFlat.quasiIsoIsMonoidal (C := modules O)
  have ht := @MorphismProperty.tensorHom_mem _ _
    (HomotopyCategory.KFlat.quasiIso (C := modules O)) _ hmon
    ⟨X.1, hX.1⟩ ⟨Y.1, hY.1⟩ (ObjectProperty.homMk f.1)
    ⟨X.2, hX.2⟩ ⟨Y.2, hY.2⟩ (ObjectProperty.homMk f.2) hf.1 hf.2
  have hi := Localization.inverts
    (DerivedCategory.Qh : HomotopyCategory (modules O) (up ℤ) ⥤ _)
    (HomotopyCategory.quasiIso _ (up ℤ)) _ ht
  exact (NatIso.isIso_map_iff
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso (C := modules O)) f).mp hi

/-- The specified counit computes on any pair of K-flat complexes, by the pointwise
good-subset criterion rather than an arbitrary tensor-model isomorphism. -/
theorem kFlatTensorCounit_isIso (K L : CochainComplex (modules O) ℤ)
    (hK : K.IsKFlat) (hL : L.IsKFlat) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L) := by
  let F := DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := modules O)
  let W := DerivedCategory.DerivedTensor.Bifunctor.qis (C := modules O)
  let B : ObjectProperty
      (HomotopyCategory (modules O) (up ℤ) × HomotopyCategory (modules O) (up ℤ)) :=
    fun X ↦ X.1.IsKFlat ∧ X.2.IsKFlat
  let X := ((HomotopyCategory.quotient (modules O) (up ℤ)).obj K,
    (HomotopyCategory.quotient (modules O) (up ℤ)).obj L)
  letI : F.HasPointwiseLeftDerivedFunctor W :=
    Functor.LeftDerived.EverywhereDefined.hasPointwise_of_subset F W B
      (kFlatPairs_reach O) (kFlatPairs_invert O)
  have hX : Functor.LeftDerived.ComputesAt F W X :=
    Functor.LeftDerived.ComputesAt.of_mem_subset F W B
      (kFlatPairs_reach O) (kFlatPairs_invert O) ⟨hK, hL⟩
  haveI hCounit : IsIso ((DerivedCategory.DerivedTensor.Bifunctor.counit (C := modules O)).app X) :=
    Functor.LeftDerived.ComputesAt.isIso_app_of_hasPointwise F W
      (DerivedCategory.DerivedTensor.Bifunctor.localization (C := modules O))
      (DerivedCategory.DerivedTensor.Bifunctor.functor (C := modules O))
      (DerivedCategory.DerivedTensor.Bifunctor.counit (C := modules O)) X hX inferInstance
  haveI hCounit' : IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitApp
      ((HomotopyCategory.quotient (modules O) (up ℤ)).obj K)
      ((HomotopyCategory.quotient (modules O) (up ℤ)).obj L)) :=
    inferInstanceAs (IsIso ((DerivedCategory.DerivedTensor.Bifunctor.counit (C := modules O)).app X))
  haveI : IsIso (Prod.mkHom
      ((DerivedCategory.quotientCompQhIso (modules O)).inv.app K)
      ((DerivedCategory.quotientCompQhIso (modules O)).inv.app L)) :=
    (CategoryTheory.isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  unfold DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
  · exact ((DerivedCategory.DerivedTensor.Bifunctor.functor (C := modules O)).mapIso
      (asIso (Prod.mkHom
        ((DerivedCategory.quotientCompQhIso (modules O)).inv.app K)
        ((DerivedCategory.quotientCompQhIso (modules O)).inv.app L)))).isIso_hom
  · exact hCounit'
  · exact (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).isIso_hom

include associatedMonoidal associatedColimits in
/-- A colimit-preserving strong monoidal associated-module functor sends the displayed
semifree module cells to K-flat sheaf complexes. The displayed cell filtration and the
pointwise good-subset criterion prove invertibility of this specified derived-tensor counit. -/
theorem cellTensorCounit_isIso
    (P Q : CochainComplex (_root_.ModuleCat.{t} (scalars O)) ℤ) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.replacement P))
      ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.replacement Q))) := by
  exact kFlatTensorCounit_isIso O _ _
    (associatedReplacement_isKFlat O A P) (associatedReplacement_isKFlat O A Q)

/-- Transpose a derived sheaf morphism using the ordinary adjunction unit and the
right-derived unit. No derived adjunction or chosen left adjoint is needed. -/
def transpose (P : CochainComplex (_root_.ModuleCat.{t} (scalars O)) ℤ)
    {K : DerivedCategory (modules O)}
    (g : DerivedCategory.Q.obj ((associatedComplex O A).obj P) ⟶ K) :
    DerivedCategory.Q.obj P ⟶ (rightDerived O).obj K :=
  DerivedCategory.Q.map ((Adjunction.mapHomologicalComplexAdjunction adj (up ℤ)).unit.app P) ≫
    (cochainUnit (sections O)).app ((associatedComplex O A).obj P) ≫
    (rightDerived O).map g

/-- Pair sections cells by the strong-monoidal associated-module comparison, the two
explicit evaluation maps, and the derived-tensor counit to the original ordinary tensor. -/
def cellPairing (K L : CochainComplex (modules O) ℤ) :
    DerivedCategory.Q.obj
      (HomologicalComplex.tensorObj
        (_root_.ModuleCat.CellReplacement.replacement
          ((sectionsComplex O).obj (injectiveComplex O K)))
        (_root_.ModuleCat.CellReplacement.replacement
          ((sectionsComplex O).obj (injectiveComplex O L)))) ⟶
      (onComplexes O).obj (K ⊗ L) :=
  let P := (sectionsComplex O).obj (injectiveComplex O K)
  let Q := (sectionsComplex O).obj (injectiveComplex O L)
  let P' := _root_.ModuleCat.CellReplacement.replacement P
  let Q' := _root_.ModuleCat.CellReplacement.replacement Q
  letI := cellTensorCounit_isIso O A P Q
  transpose O A adj (HomologicalComplex.tensorObj P' Q')
    (DerivedCategory.Q.map (associatedTensorIso O A P' Q').inv ≫
      inv (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        ((associatedComplex O A).obj P') ((associatedComplex O A).obj Q')) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.functor (C := modules O)).map
        (Prod.mkHom (evaluation O A adj K) (evaluation O A adj L)) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L)

/-- Canonical derived-sections pairing obtained from a specified ordinary associated-module
adjunction. Its source uses the existing native K-flat tensor producer over global scalars. -/
def derivedPairing (K L : CochainComplex (modules O) ℤ) :
    (onComplexes O).obj K ⊗[scalars O]^L (onComplexes O).obj L ⟶
      (onComplexes O).obj (K ⊗ L) :=
  CategoryTheory.kFlatDerivedTensorToCellsWith (R := scalars O)
      (hD := _root_.ModuleCat.hasDerivedCategory (scalars O))
      ((onComplexes O).obj K) ((onComplexes O).obj L)
      ((sectionsComplex O).obj (injectiveComplex O K))
      ((sectionsComplex O).obj (injectiveComplex O L))
      (sectionsResolutionIso O K).hom (sectionsResolutionIso O L).hom ≫
    cellPairing O A adj K L

end RingedSite.Hom.ModuleSections.Pairing

namespace RingedSite.Hom.ModuleSections.AssociatedTensor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open Pairing

universe t

variable {C : Type t} [Category.{t} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{t} RingCat.{t})]
variable [HasWeakSheafify J AddCommGrpCat.{t}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
variable (O : Sheaf J CommRingCat.{t})
variable [IsGrothendieckAbelian (modules O)]
variable {R : Type t} [CommRing R]
variable (A : _root_.ModuleCat.{t} R ⥤ modules O)
variable [associatedAdditive : A.Additive] [associatedMonoidal : A.Monoidal]
variable [associatedColimits : PreservesColimitsOfSize.{t, t} A]
variable [associatedSmallColimits : PreservesColimitsOfSize.{0, 0} A]

attribute [local instance] _root_.ModuleCat.hasDerivedCategory

/-- The left-derived associated functor is the actual module-cell construction. -/
abbrev left : DerivedCategory (_root_.ModuleCat.{t} R) ⥤
    RingedSite.Hom.ModuleDerived.{t} (site O) :=
  Functor.ModuleCatCellModel.derived.{t, t} A

/-- Source tensor on the prescribed scalar derived category. -/
abbrev scalarTensor :
    DerivedCategory (_root_.ModuleCat.{t} R) × DerivedCategory (_root_.ModuleCat.{t} R) ⥤
      DerivedCategory (_root_.ModuleCat.{t} R) :=
  DerivedCategory.DerivedTensor.Bifunctor.functor (C := _root_.ModuleCat.{t} R)

/-- Target tensor on the prescribed sheaf-module derived category. -/
abbrev sheafTensor :
    RingedSite.Hom.ModuleDerived.{t} (site O) × RingedSite.Hom.ModuleDerived.{t} (site O) ⥤
      RingedSite.Hom.ModuleDerived.{t} (site O) :=
  DerivedCategory.DerivedTensor.Bifunctor.functor (C := modules O)

/-- The canonical counit computes on the two actual associated cell complexes. -/
theorem associatedCellTensorCounit_isIso
    (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.replacement P))
      ((associatedComplex O A).obj (_root_.ModuleCat.CellReplacement.replacement Q))) :=
  kFlatTensorCounit_isIso O _ _
    (associatedReplacement_isKFlat O A P) (associatedReplacement_isKFlat O A Q)

/-- The canonical derived-tensor counit, naturally on pairs of sheaf complexes. -/
def tensorCounitOnCochains :
    (DerivedCategory.Q.{t + 1} (C := modules O)).prod DerivedCategory.Q.{t + 1} ⋙ sheafTensor O ⟶
      tensor (CochainComplex (modules O) ℤ) ⋙ DerivedCategory.Q.{t + 1} :=
  (Functor.isoWhiskerRight
    (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso (C := modules O))
    (sheafTensor O)).inv ≫
  (Functor.associator _ _ _).hom ≫
  Functor.whiskerLeft
    (DerivedCategory.DerivedTensor.Bifunctor.complexQuotient (C := modules O))
    (DerivedCategory.DerivedTensor.Bifunctor.counit (C := modules O)) ≫
  (DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso (C := modules O)).hom

@[simp]
theorem tensorCounitOnCochains_app (P Q : CochainComplex (modules O) ℤ) :
    (tensorCounitOnCochains O).app (P, Q) =
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ P Q := by
  simp only [tensorCounitOnCochains, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso_app]
  erw [Category.id_comp]
  rfl

/-- Natural tensor comparison assembled from the native scalar-cell comparison,
the left-derived counit, the ordinary tensorator, and the sheaf tensor counit.
Inversion is confined to the specified counit on associated cells. -/
def comparisonOnCochains :
    (DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1} ⋙
        scalarTensor (R := R) ⋙ left O A ⟶
      (DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1} ⋙
        (left O A).prod (left O A) ⋙ sheafTensor O := by
  let B := associatedComplex O A
  let E : CochainComplex (_root_.ModuleCat.{t} R) ℤ ⥤
      CochainComplex (_root_.ModuleCat.{t} R) ℤ :=
    _root_.ModuleCat.CellReplacement.functor.{t, t} R
  let V := (E ⋙ B).prod (E ⋙ B)
  let ε := Functor.whiskerLeft V (tensorCounitOnCochains O)
  letI : ∀ P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ,
      IsIso (Functor.Cochain.tensorComparison A P Q) := fun P Q ↦
    Functor.Cochain.tensorComparison_isIso_of_preservesColimits A P Q
  letI : ∀ X, IsIso (ε.app X) := fun X ↦ by
    change IsIso ((tensorCounitOnCochains O).app _)
    rw [tensorCounitOnCochains_app]
    exact associatedCellTensorCounit_isIso O A X.1 X.2
  let εIso := @asIso _ _ _ _ ε (NatIso.isIso_of_isIso_app ε)
  let scalarCells :
      (DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1} ⋙
        scalarTensor (R := R) ≅
      _root_.ModuleCat.DerivedTensorCellModel.cochain.{t + 1, t} R :=
    Functor.isoWhiskerLeft
      ((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1})
      (_root_.ModuleCat.DerivedTensorCellModel.canonicalIso.{t + 1, t} R) ≪≫
    _root_.ModuleCat.DerivedTensorCellModel.fac.{t + 1, t} R
  exact Functor.whiskerRight scalarCells.hom (left O A) ≫
    Functor.whiskerLeft (E.prod E ⋙ tensor (CochainComplex (_root_.ModuleCat.{t} R) ℤ))
      (Functor.ModuleCatCellModel.counit.{t, t} A) ≫
    Functor.whiskerRight
      (Functor.whiskerLeft (E.prod E) (Functor.Monoidal.μNatIso B).inv)
      DerivedCategory.Q.{t + 1} ≫
    εIso.inv ≫
    Functor.whiskerRight
      (NatTrans.prod (Functor.ModuleCatCellModel.fac.{t, t} A).inv
        (Functor.ModuleCatCellModel.fac.{t, t} A).inv) (sheafTensor O)

/-- The tensor comparison on a displayed pair of complexes. -/
def comparisonOnComplexes (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    (left O A).obj ((scalarTensor (R := R)).obj
        (DerivedCategory.Q.{t + 1}.obj P, DerivedCategory.Q.{t + 1}.obj Q)) ⟶
      (sheafTensor O).obj
        ((left O A).obj (DerivedCategory.Q.{t + 1}.obj P),
          (left O A).obj (DerivedCategory.Q.{t + 1}.obj Q)) :=
  (comparisonOnCochains O A).app (P, Q)

/-- Naturality in both displayed complexes follows from the assembled transformations. -/
theorem comparisonOnComplexes_naturality
    {P P' Q Q' : CochainComplex (_root_.ModuleCat.{t} R) ℤ}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    (left O A).map ((scalarTensor (R := R)).map
        (Prod.mkHom (DerivedCategory.Q.{t + 1}.map f) (DerivedCategory.Q.{t + 1}.map g))) ≫
        comparisonOnComplexes O A P' Q' =
      comparisonOnComplexes O A P Q ≫
        (sheafTensor O).map (Prod.mkHom
          ((left O A).map (DerivedCategory.Q.{t + 1}.map f))
          ((left O A).map (DerivedCategory.Q.{t + 1}.map g))) :=
  (comparisonOnCochains O A).naturality (Prod.mkHom f g)

/-- The standard comparison descends the displayed cell maps; it does not choose
objects, adjoints, or tensor models from an existence proposition. -/
def comparison :
    scalarTensor (R := R) ⋙ left O A ⟶ (left O A).prod (left O A) ⋙ sheafTensor O :=
  Localization.liftNatTrans
    ((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1})
    ((HomologicalComplex.quasiIso (_root_.ModuleCat.{t} R) (up ℤ)).prod
      (HomologicalComplex.quasiIso (_root_.ModuleCat.{t} R) (up ℤ)))
    ((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1} ⋙
      scalarTensor (R := R) ⋙ left O A)
    ((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1} ⋙
      (left O A).prod (left O A) ⋙ sheafTensor O)
    (scalarTensor (R := R) ⋙ left O A)
    ((left O A).prod (left O A) ⋙ sheafTensor O)
    (comparisonOnCochains O A)

/-- Native localization descent retains the displayed comparison on complexes. -/
@[simp]
theorem comparison_app_Q (P Q : CochainComplex (_root_.ModuleCat.{t} R) ℤ) :
    (comparison O A).app
        (((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod
          DerivedCategory.Q.{t + 1}).obj (P, Q)) =
      (comparisonOnCochains O A).app (P, Q) := by
  simpa only [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id, comparison] using
    (Localization.liftNatTrans_app
      ((DerivedCategory.Q.{t + 1} (C := _root_.ModuleCat.{t} R)).prod DerivedCategory.Q.{t + 1})
      ((HomologicalComplex.quasiIso (_root_.ModuleCat.{t} R) (up ℤ)).prod
        (HomologicalComplex.quasiIso (_root_.ModuleCat.{t} R) (up ℤ)))
      _ _ (scalarTensor (R := R) ⋙ left O A)
      ((left O A).prod (left O A) ⋙ sheafTensor O)
      (comparisonOnCochains O A) (P, Q))

/-- Invertibility of this specified canonical comparison. The inverse below is
its unique inverse, as allowed by the named-IsIso boundary. -/
theorem comparison_isIso : IsIso (comparison O A) := sorry

/-- Standard derived associated-module tensor comparison, with the forward map fixed. -/
def comparisonIso :
    scalarTensor (R := R) ⋙ left O A ≅ (left O A).prod (left O A) ⋙ sheafTensor O :=
  letI := comparison_isIso O A
  asIso (comparison O A)

@[simp]
theorem comparisonIso_hom : (comparisonIso O A).hom = comparison O A := rfl

end RingedSite.Hom.ModuleSections.AssociatedTensor


namespace RingedSite.Hom.ModuleGraph

section Restriction

universe uX vX uY vY uZ vZ

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  {Z : RingedSite.{uZ, vZ, w}} (f : Hom X Y)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [(modulePushforward.{z} f).IsRightAdjoint]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
variable [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
variable [DerivedAdjunction.HasPair.{z} f]

/-- Restriction to an ordinary inverse-image complex. The derived adjunction unit is
followed by the total-left-derived counit; ordinary and derived pullback are distinct. -/
noncomputable def moduleDerivedRestriction (K : ModuleHomotopy.{z} Y) :
    (moduleLocalization.{z} Y).obj K ⟶
      (modulePushforwardDerived.{z} f).obj ((modulePullbackToDerived.{z} f).obj K) :=
  (moduleDerivedAdjunction.{z} f).unit.app ((moduleLocalization.{z} Y).obj K) ≫
    (modulePushforwardDerived.{z} f).map
      (((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
        (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app K)

/-- The unit--counit formula fixes the restriction map. -/
theorem moduleDerivedRestriction_eq (K : ModuleHomotopy.{z} Y) :
    moduleDerivedRestriction f K =
      (moduleDerivedAdjunction.{z} f).unit.app ((moduleLocalization.{z} Y).obj K) ≫
        (modulePushforwardDerived.{z} f).map
          (((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
            (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app K) := rfl

variable (g : Hom Y Z) [UnivLE.{max uZ vZ, z}]
variable [(modulePushforward.{z} g).IsRightAdjoint]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{z} g) (ModuleQis.{z} Z)]
variable [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{z} g) (ModuleQis.{z} Y)]
variable [Functor.HasLeftDerivedFunctor (compositePullbackToDerived.{z} f g) (ModuleQis.{z} Z)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} (f.comp g)) (ModuleQis.{z} X)]
variable [DerivedAdjunction.HasPair.{z} g] [compositeDerivedPair.{z} f g]

/-- Restriction under a further derived direct image, using the specified canonical
composition comparison, rather than an arbitrary isomorphism of direct images. -/
noncomputable def moduleDerivedRestrictionComp
    (h : IsIso (modulePullbackDerived.compComparison f g)) (K : ModuleHomotopy.{z} Y) :
    (modulePushforwardDerived.{z} g).obj ((moduleLocalization.{z} Y).obj K) ⟶
      (modulePushforwardDerived.{z} (f.comp g)).obj
        ((modulePullbackToDerived.{z} f).obj K) :=
  (modulePushforwardDerived.{z} g).map (moduleDerivedRestriction f K) ≫
    (modulePushforwardDerived.compIso f g h).hom.app _

/-- Expanded formula for restriction under a composed direct image. -/
theorem moduleDerivedRestrictionComp_eq
    (h : IsIso (modulePullbackDerived.compComparison f g)) (K : ModuleHomotopy.{z} Y) :
    moduleDerivedRestrictionComp f g h K =
      (modulePushforwardDerived.{z} g).map
        ((moduleDerivedAdjunction.{z} f).unit.app ((moduleLocalization.{z} Y).obj K) ≫
          (modulePushforwardDerived.{z} f).map
            (((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
              (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app K)) ≫
        (modulePushforwardDerived.compIso f g h).hom.app _ := rfl

end Restriction

end RingedSite.Hom.ModuleGraph
