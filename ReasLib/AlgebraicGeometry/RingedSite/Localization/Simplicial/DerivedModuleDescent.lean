module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedAdjunction

/-!
# Unbounded derived module descent for terminal hypercoverings
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily (overSiteDiagram overSiteTotalTopology totalForget)

variable {X : RingedSite.{u, v, w}}
variable (K : HypercoveringOf.Terminal.{ι} X.siteTopology)
variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ ⥤ Type w,
    (totalForget K.simplicial).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology K.simplicial).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

-- Use precisely the standard localization already selected by the ToposHom owner.
attribute [local instance] Hom.moduleCat_hasDerivedCategory
attribute [local instance] ToposHom.modulePullback_additive ToposHom.modulePushforward_additive

/-- The specified functorial K-injective replacement of the degreewise pullback.
No representing object is selected from an existence theorem. -/
def unitResolutionComplex (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    CochainComplex (ModuleCat.{w} (site K.simplicial)) ℤ := by
  letI := totalModules_isGrothendieckAbelian K.simplicial
  letI := ToposHom.modulePullback_additive (toAmbient K.simplicial)
  exact (CochainComplex.KInjectiveResolution.Construction.replacement.{w}
    (ModuleCat.{w} (site K.simplicial))).obj
      (((toAmbient K.simplicial).modulePullback.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

/-- The actual augmentation of the specified K-injective replacement. -/
def unitResolutionMap (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    ((toAmbient K.simplicial).modulePullback.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ unitResolutionComplex K I := by
  letI := totalModules_isGrothendieckAbelian K.simplicial
  exact (CochainComplex.KInjectiveResolution.Construction.augmentation.{w}
    (ModuleCat.{w} (site K.simplicial))).app _

/-- The replacement map is a quasi-isomorphism before applying direct image. -/
theorem unitResolutionMap_quasiIso (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    QuasiIso (unitResolutionMap K I) := by
  letI := totalModules_isGrothendieckAbelian K.simplicial
  exact CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ _

/-- The replacement complex is K-injective on the total site. -/
theorem unitResolutionComplex_isKInjective (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    (unitResolutionComplex K I).IsKInjective := by
  letI := totalModules_isGrothendieckAbelian K.simplicial
  exact CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ _

/-- The concrete unbounded descent comparison is the degreewise module unit
followed by direct image of the specified K-injective augmentation. -/
def unitResolutionComparison (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    I ⟶ ((toAmbient K.simplicial).modulePushforward.mapHomologicalComplex (ComplexShape.up ℤ)).obj (unitResolutionComplex K I) := by
  letI := ToposHom.modulePullback_additive (toAmbient K.simplicial)
  letI := ToposHom.modulePushforward_additive (toAmbient K.simplicial)
  exact (Adjunction.mapHomologicalComplexAdjunction
    (toAmbient K.simplicial).moduleAdjunction (ComplexShape.up ℤ)).unit.app I ≫
      ((toAmbient K.simplicial).modulePushforward.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (unitResolutionMap K I)

/-- Component formula fixing the comparison as a particular map, rather than
an arbitrary isomorphism between its source and target. -/
theorem unitResolutionComparison_f (I : CochainComplex (ModuleCat.{w} X) ℤ) (n : ℤ) :
    (unitResolutionComparison K I).f n =
      (toAmbient K.simplicial).moduleAdjunction.unit.app (I.X n) ≫
        (toAmbient K.simplicial).modulePushforward.map ((unitResolutionMap K I).f n) := rfl

/-- The remaining unbounded descent obligation for the specified comparison.
It requires the hypercovering Cech/K-injective product-totalization argument;
exactness and the ordinary module unit alone do not prove it. -/
theorem unitResolutionComparison_quasiIso [HasEqualizers X.carrier] [HasPullbacks X.carrier]
    (I : CochainComplex (ModuleCat.{w} X) ℤ) :
    QuasiIso (unitResolutionComparison K I) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The actual derived unit is invertible on every localized homotopy object,
using the concrete comparison and K-injective computation of direct image. -/
theorem derivedUnit_app_localization_isIso [HasEqualizers X.carrier] [HasPullbacks X.carrier]
    (I : Hom.ModuleHomotopy.{w} X) :
    IsIso ((derivedUnit K).app ((Hom.moduleLocalization X).obj I)) := by
  let f := toAmbient K.simplicial
  letI := toAmbient_hasModulePullbackDerived K.simplicial
  letI := toAmbient_hasModulePushforwardDerived K.simplicial
  letI := toAmbient_hasModuleDerivedAdjunction K.simplicial
  letI := totalModules_isGrothendieckAbelian K.simplicial
  letI := ToposHom.modulePullback_additive f
  letI := ToposHom.modulePushforward_additive f
  let J := (HomotopyCategory.quotient (ModuleCat.{w} (site K.simplicial))
    (ComplexShape.up ℤ)).obj (unitResolutionComplex K I.as)
  let r : f.modulePullbackHomotopy.obj I ⟶ J :=
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (unitResolutionMap K I.as)
  have hr : Hom.ModuleQis (site K.simplicial) r :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (unitResolutionMap_quasiIso K I.as)
  have hc : Hom.ModuleQis X
      ((ToposHom.moduleHomotopyAdjunction f).unit.app I ≫
        (ToposHom.modulePushforwardHomotopy f).map r) := by
    change Hom.ModuleQis X
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
          ((Adjunction.mapHomologicalComplexAdjunction f.moduleAdjunction
            (ComplexShape.up ℤ)).unit.app I.as) ≫
        (f.modulePushforward.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
            (unitResolutionMap K I.as)))
    rw [Functor.mapHomotopyCategory_map, ← Functor.map_comp]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (unitResolutionComparison_quasiIso K I.as)
  letI := unitResolutionComplex_isKInjective K I.as
  have hJ := ToposHom.modulePushforwardDerivedUnit_isIso_of_isKInjective f
    (unitResolutionComplex K I.as)
  letI : PreservesFiniteLimits f.modulePullback := (toAmbient_modulePullback_exact K.simplicial).1
  letI : PreservesFiniteColimits f.modulePullback := (toAmbient_modulePullback_exact K.simplicial).2
  exact ToposHom.moduleDerivedAdjunction_unit_isIso_of_resolution f I J r hr hc hJ

/-- The canonical derived module unit of a terminal hypercovering is invertible at
every object of the unbounded derived category of module sheaves. -/
theorem derivedUnit_app_isIso [HasEqualizers X.carrier] [HasPullbacks X.carrier]
    (E : Hom.ModuleDerived.{w} X) :
    IsIso ((derivedUnit K).app E) := by
  obtain ⟨I, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (Hom.moduleLocalization X) E
  letI := derivedUnit_app_localization_isIso K I
  have hComp : IsIso ((derivedUnit K).app ((Hom.moduleLocalization X).obj I) ≫
      (derivedPullback K.simplicial ⋙ derivedPushforward K.simplicial).map e.hom) :=
    inferInstance
  have h : e.hom ≫ (derivedUnit K).app E =
      (derivedUnit K).app ((Hom.moduleLocalization X).obj I) ≫
        (derivedPullback K.simplicial ⋙ derivedPushforward K.simplicial).map e.hom :=
    (derivedUnit K).naturality e.hom
  letI : IsIso (e.hom ≫ (derivedUnit K).app E) := h.symm ▸ hComp
  exact IsIso.of_isIso_comp_left e.hom ((derivedUnit K).app E)

/-- The canonical derived module unit of a terminal hypercovering is an isomorphism
of functors on the unbounded derived category of module sheaves. -/
theorem derivedUnit_isIso [HasEqualizers X.carrier] [HasPullbacks X.carrier] :
    IsIso (derivedUnit K) := by
  letI := derivedUnit_app_isIso K
  exact NatIso.isIso_of_isIso_app _

end RingedSite.Localization.AtSimplicialSR
