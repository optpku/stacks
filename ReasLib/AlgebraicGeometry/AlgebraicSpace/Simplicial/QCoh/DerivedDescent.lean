module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfHypercovering
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.Complex
public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Unbounded quasi-coherent descent along fppf hypercoverings -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open Functor
open scoped Simplicial

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.QCohDerived

section ExactModel

universe uC vC uD vD h vH

/-- An invertible localization comparison supplies explicit terminal extension maps. -/
private theorem leftOfIso {C : Type uC} {D : Type uD} {H : Type h}
    [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : C ⥤ H) (T : D ⥤ H) (e : L ⋙ T ≅ F) :
    T.IsLeftDerivedFunctor e.hom W := by
  let ff := Localization.fullyFaithfulWhiskeringLeft L W H
  refine ⟨⟨⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk (ff.preimage (E.hom ≫ e.inv)) ?_)
    (fun E φ ↦ ?_)⟩⟩⟩
  · change ((whiskeringLeft _ _ _).obj L).map
      (ff.preimage (E.hom ≫ e.inv)) ≫ e.hom = E.hom
    rw [ff.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply CostructuredArrow.hom_ext
    apply ff.map_injective
    change whiskerLeft L φ.left = ((whiskeringLeft _ _ _).obj L).map
      (ff.preimage (E.hom ≫ e.inv))
    rw [ff.map_preimage]
    apply (cancel_mono e.hom).1
    have hφ : whiskerLeft L φ.left ≫ e.hom = E.hom := CostructuredArrow.w φ
    exact hφ.trans (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end ExactModel

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- The total augmentation's inverse image is additive by its actual module adjunction. -/
private theorem pullbackAdditive : (modulePullback a).Additive :=
  @RingedSite.ToposHom.modulePullback_additive _ _ _ _
    (spacesEtaleAugmentationRinged U a) (restrictScalars_structureMap_isRightAdjoint a)

/-- Quasi-coherent modules on the total étale site of an fppf hypercovering form a weak Serre class. -/
theorem quasiCoherent_isWeakSerreClass (ha : IsFppfHypercovering a) :
    (quasiCoherentModuleProperty U).IsWeakSerreClass := sorry

/-- Inverse image along an fppf hypercovering is exact on native module sheaves. -/
theorem pullback_exact (ha : IsFppfHypercovering a) :
    exactFunctor (RingedSite.ModuleCat.{u} (spacesRingedSite X))
      (RingedSite.ModuleCat.{u} (etaleTotalRingedSite U)) (modulePullback a) := sorry

/-- Exact inverse image on the module categories of the total étale augmentation. -/
def exactPullback (ha : IsFppfHypercovering a) :
    RingedSite.ModuleCat.{u} (spacesRingedSite X) ⥤ₑ
      RingedSite.ModuleCat.{u} (etaleTotalRingedSite U) :=
  ⟨modulePullback a, pullback_exact a ha⟩

/-- The exact native derived action of inverse image along the total étale augmentation. -/
def ambientPullback (ha : IsFppfHypercovering a) :
    RingedSite.NativeDerived.category.{u} (spacesRingedSite X) ⥤
      RingedSite.NativeDerived.category.{u} (etaleTotalRingedSite U) := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  exact (exactPullback a ha).mapDerivedCategory

/-- The canonical unbounded right-derived direct image along the total étale augmentation. -/
abbrev ambientPushforward := EtaleModuleDerived.pushforward a

/-- The native homotopy localization comparison for exact inverse image. -/
private def pullbackFactors (ha : IsFppfHypercovering a) :
    RingedSite.NativeDerived.localization.{u} (spacesRingedSite X) ⋙ ambientPullback a ha ≅
      (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback a)
        (pullbackAdditive a) (ComplexShape.up ℤ)) ⋙
        RingedSite.NativeDerived.localization.{u} (etaleTotalRingedSite U) := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  exact (exactPullback a ha).obj.mapDerivedCategoryFactorsh

/-- The exact native inverse image has the displayed terminal extension witness. -/
theorem ambientPullback_isLeftDerived (ha : IsFppfHypercovering a) :
    (ambientPullback a ha).IsLeftDerivedFunctor
      (@Functor.mapDerivedCategoryFactorsh _ _
        (RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X))
        (RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)) _ _
        (RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U))
        (RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U))
        (exactPullback a ha).obj inferInstance
        (exactPullback a ha).property.1 (exactPullback a ha).property.2).hom
      (RingedSite.NativeDerived.quasiIso.{u} (spacesRingedSite X)) := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  exact leftOfIso _ _ _ _ (pullbackFactors a ha)

/-- Postcomposition of exact inverse image retains its explicit terminal extension maps. -/
theorem ambientPullbackPushforward_isLeftDerived (ha : IsFppfHypercovering a) :
    (ambientPullback a ha ⋙ ambientPushforward a).IsLeftDerivedFunctor
      ((Functor.associator (RingedSite.NativeDerived.localization.{u} (spacesRingedSite X))
        (ambientPullback a ha) (ambientPushforward a)).inv ≫
          Functor.whiskerRight (@Functor.mapDerivedCategoryFactorsh _ _
        (RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X))
        (RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)) _ _
        (RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U))
        (RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U))
        (exactPullback a ha).obj inferInstance
        (exactPullback a ha).property.1 (exactPullback a ha).property.2).hom (ambientPushforward a))
      (RingedSite.NativeDerived.quasiIso.{u} (spacesRingedSite X)) := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  exact leftOfIso _ _ _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (pullbackFactors a ha) (ambientPushforward a))

/-- Postcomposition of derived direct image retains its actual K-injective initial maps. -/
theorem ambientPushforwardPullback_isRightDerived (ha : IsFppfHypercovering a) :
    (ambientPushforward a ⋙ ambientPullback a ha).IsRightDerivedFunctor
      (Functor.whiskerRight (EtaleModuleDerived.pushforwardUnit a) (ambientPullback a ha) ≫
        (Functor.associator (RingedSite.NativeDerived.localization.{u} (etaleTotalRingedSite U))
          (ambientPushforward a) (ambientPullback a ha)).hom)
      (RingedSite.NativeDerived.quasiIso.{u} (etaleTotalRingedSite U)) := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  -- Local instance justification (proof-local temporary data): the actual canonical total-right-derived model supplies this particular native unit certificate.
  letI : (ambientPushforward a).IsRightDerivedFunctor (EtaleModuleDerived.pushforwardUnit a)
      (RingedSite.NativeDerived.quasiIso.{u} (etaleTotalRingedSite U)) :=
    by
      dsimp only [ambientPushforward, EtaleModuleDerived.pushforward,
        EtaleModuleDerived.pushforwardUnit, RingedSite.ToposHom.NativeDerived.pushforward]
      infer_instance
  -- Local instance justification (defeq pin): the postcomposed K-injective witness requires the explicit direct-image additive certificate for these native abelian structures.
  letI := EtaleModuleDerived.pushforward_additive a
  exact Functor.KInjectiveModel.Homotopy.postcompose (modulePushforward a) (ambientPushforward a)
    (EtaleModuleDerived.pushforwardUnit a) (ambientPullback a ha)

/-- The actual native derived inverse-image/direct-image adjunction of the total augmentation. -/
def ambientAdjunction (ha : IsFppfHypercovering a) :
    ambientPullback a ha ⊣ ambientPushforward a := by
  -- Local instance justification (defeq pin): use native addition on the base module category in the standard derived-category construction.
  letI := RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): use the same native addition on the total site.
  letI := RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U)
  -- Local instance justification (defeq pin): retain the base category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)
  -- Local instance justification (defeq pin): retain the total category's native localization.
  letI := RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U)
  -- Local instance justification (proof-local temporary data): the chosen exact action carries the explicit localization terminal witness used in this derived adjunction.
  letI := ambientPullback_isLeftDerived a ha
  -- Local instance justification (proof-local temporary data): retain the postcomposed terminal witness of the same exact comparison.
  letI := ambientPullbackPushforward_isLeftDerived a ha
  -- Local instance justification (proof-local temporary data): retain the postcomposed K-injective initial witness and its actual direct-image unit.
  letI := ambientPushforwardPullback_isRightDerived a ha
  -- Local instance justification (proof-local temporary data): use the canonical native total-derived unit, whose existence stores the actual K-injective model witness.
  letI : (ambientPushforward a).IsRightDerivedFunctor (EtaleModuleDerived.pushforwardUnit a)
      (RingedSite.NativeDerived.quasiIso.{u} (etaleTotalRingedSite U)) :=
    by
      dsimp only [ambientPushforward, EtaleModuleDerived.pushforward,
        EtaleModuleDerived.pushforwardUnit, RingedSite.ToposHom.NativeDerived.pushforward]
      infer_instance
  exact (@Adjunction.mapHomotopyCategoryAdjunction _ _ _ _ _ _ _ _
    (pullbackAdditive a) (EtaleModuleDerived.pushforward_additive a) (moduleAdjunction a)).derived
    (RingedSite.NativeDerived.quasiIso.{u} (spacesRingedSite X))
    (RingedSite.NativeDerived.quasiIso.{u} (etaleTotalRingedSite U))
    (@Functor.mapDerivedCategoryFactorsh _ _
      (RingedSite.NativeDerived.abelian.{u} (spacesRingedSite X))
      (RingedSite.NativeDerived.hasDerivedCategory.{u} (spacesRingedSite X)) _ _
      (RingedSite.NativeDerived.abelian.{u} (etaleTotalRingedSite U))
      (RingedSite.NativeDerived.hasDerivedCategory.{u} (etaleTotalRingedSite U))
      (exactPullback a ha).obj inferInstance
      (exactPullback a ha).property.1 (exactPullback a ha).property.2).hom
    (EtaleModuleDerived.pushforwardUnit a)

/-- Exact derived inverse image preserves quasi-coherent homology in every integer degree. -/
theorem pullback_le_inverseImage (ha : IsFppfHypercovering a) :
    baseProperty X ≤ (totalProperty U).inverseImage (ambientPullback a ha) := sorry

/-- Unbounded derived direct image along an fppf hypercovering preserves quasi-coherent homology. -/
theorem pushforward_le_inverseImage (ha : IsFppfHypercovering a) :
    totalProperty U ≤ (baseProperty X).inverseImage (ambientPushforward a) := sorry

/-- Exact inverse image restricted to the unbounded quasi-coherent derived categories. -/
def pullback (ha : IsFppfHypercovering a) : Base X ⥤ Total U :=
  FullSubcategory.restrict (ambientPullback a ha) (pullback_le_inverseImage a ha)

/-- The underlying derived object of restricted inverse image is the exact ambient action. -/
theorem pullback_obj (ha : IsFppfHypercovering a) (E : Base X) :
    ((pullback a ha).obj E).obj = (ambientPullback a ha).obj E.obj := rfl

/-- Canonical unbounded derived direct image restricted to quasi-coherent homology. -/
def pushforward (ha : IsFppfHypercovering a) : Total U ⥤ Base X :=
  FullSubcategory.restrict (ambientPushforward a) (pushforward_le_inverseImage a ha)

/-- The underlying restricted direct image is the canonical total derived direct image. -/
theorem pushforward_obj (ha : IsFppfHypercovering a) (E : Total U) :
    ((pushforward a ha).obj E).obj = (EtaleModuleDerived.pushforward a).obj E.obj := rfl

/-- The native ambient adjunction restricts with the same actual unit and counit components. -/
def adjunction (ha : IsFppfHypercovering a) : pullback a ha ⊣ pushforward a ha where
  unit :=
    { app E := ObjectProperty.homMk ((ambientAdjunction a ha).unit.app E.obj)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _
        ((ambientAdjunction a ha).unit.naturality f.hom) }
  counit :=
    { app E := ObjectProperty.homMk ((ambientAdjunction a ha).counit.app E.obj)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _
        ((ambientAdjunction a ha).counit.naturality f.hom) }
  left_triangle_components := fun E ↦ ObjectProperty.hom_ext _
    ((ambientAdjunction a ha).left_triangle_components E.obj)
  right_triangle_components := fun E ↦ ObjectProperty.hom_ext _
    ((ambientAdjunction a ha).right_triangle_components E.obj)

/-- The restricted unit is precisely the actual ambient derived-adjunction unit. -/
theorem adjunction_unit_app_hom (ha : IsFppfHypercovering a) (E : Base X) :
    ((adjunction a ha).unit.app E).hom = (ambientAdjunction a ha).unit.app E.obj := rfl

/-- The restricted counit is precisely the actual ambient derived-adjunction counit. -/
theorem adjunction_counit_app_hom (ha : IsFppfHypercovering a) (E : Total U) :
    ((adjunction a ha).counit.app E).hom = (ambientAdjunction a ha).counit.app E.obj := rfl

/-- The actual ambient derived-adjunction unit is invertible on quasi-coherent base objects. -/
theorem unit_app_isIso (ha : IsFppfHypercovering a) (E : Base X) :
    IsIso ((ambientAdjunction a ha).unit.app E.obj) := sorry

/-- The actual ambient derived-adjunction counit is invertible on quasi-coherent total objects. -/
theorem counit_app_isIso (ha : IsFppfHypercovering a) (E : Total U) :
    IsIso ((ambientAdjunction a ha).counit.app E.obj) := sorry

/-- Exact pullback along an fppf hypercovering is an equivalence on unbounded
derived categories with quasi-coherent homology, with restricted derived direct image as
the right adjoint. -/
instance pullback_isEquivalence (ha : IsFppfHypercovering a) :
    (pullback a ha).IsEquivalence := sorry

end AlgebraicGeometry.AlgebraicSpace.Simplicial.QCohDerived
