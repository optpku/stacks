module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AssociatedExt
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization

@[expose] public section

open CategoryTheory CategoryTheory.Functor.RightDerived CategoryTheory.Limits
open AlgebraicGeometry Opposite

universe u

namespace SheafOfModules.AffineAdeq

/-- The category of modules on the big `τ`-site of `Spec A`, pinned at universe `u`. -/
abbrev ambientModuleCat (τ : StandardTopology) (A : CommRingCat.{u}) :=
  RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A)))

/-- The ambient module category of the big `τ`-site of `Spec A` is a normal mono category. -/
lemma ambient_isNormalMonoCategory (τ : StandardTopology) (A : CommRingCat.{u}) :
    IsNormalMonoCategory (ambientModuleCat τ A) := sorry

/-- The ambient module category of the big `τ`-site of `Spec A` is a normal epi category. -/
lemma ambient_isNormalEpiCategory (τ : StandardTopology) (A : CommRingCat.{u}) :
    IsNormalEpiCategory (ambientModuleCat τ A) := sorry

/-- The ambient module category of the big `τ`-site of `Spec A` has finite products. -/
lemma ambient_hasFiniteProducts (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasFiniteProducts (ambientModuleCat τ A) := sorry

/-- The ambient module category of the big `τ`-site of `Spec A` has kernels. -/
lemma ambient_hasKernels (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasKernels (ambientModuleCat τ A) := sorry

/-- The ambient module category of the big `τ`-site of `Spec A` has cokernels. -/
lemma ambient_hasCokernels (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasCokernels (ambientModuleCat τ A) := sorry

/-- The category of modules on the big `τ`-site of `Spec A` is abelian. -/
noncomputable instance ambientAbelian (τ : StandardTopology) (A : CommRingCat.{u}) :
    Abelian (ambientModuleCat τ A) where
  toPreadditive := inferInstance
  toIsNormalMonoCategory := ambient_isNormalMonoCategory τ A
  toIsNormalEpiCategory := ambient_isNormalEpiCategory τ A
  has_finite_products := ambient_hasFiniteProducts τ A
  has_kernels := ambient_hasKernels τ A
  has_cokernels := ambient_hasCokernels τ A

/-- The affine-adequate coreflector evaluates on affines, applies the specified
generator-colimit coreflector, and realizes the result by actual sheafification. -/
noncomputable def coreflector (τ : StandardTopology) (A : CommRingCat.{u}) :
    ambientModuleCat τ A ⥤ AffineAdeq τ A :=
  affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A))) ⋙
    ModuleValuedFunctor.TensorAdequate.coreflector A ⋙ adequateRealization τ A

/-- The underlying sheaf of the coreflector is the actual sections sheafification
of the specified module-valued coreflector. -/
@[simp] theorem coreflector_obj (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ambientModuleCat τ A) :
    ((coreflector τ A).obj F).obj =
      (sectionsSheafificationFunctor τ A).obj
        ((ModuleValuedFunctor.TensorAdequate.coreflector A).obj
          (affineEvaluation F.val A (𝟙 (Scheme.Spec.obj (op A))))) := rfl

/-- The map of the coreflector is realization of the specified colimit map. -/
@[simp] theorem coreflector_map (τ : StandardTopology) (A : CommRingCat.{u})
    {F G : ambientModuleCat τ A} (f : F ⟶ G) :
    ((coreflector τ A).map f).hom =
      (sectionsSheafificationFunctor τ A).map
        ((ModuleValuedFunctor.TensorAdequate.coreflector A).map
          ((affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A)))).map f)) := rfl

/-- Affine evaluation recovers the specified module-valued coreflector. -/
noncomputable def coreflectorEvaluationIso (τ : StandardTopology) (A : CommRingCat.{u}) :
    coreflector τ A ⋙ affineEvaluationAdequate τ A ≅
      affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A))) ⋙
        ModuleValuedFunctor.TensorAdequate.coreflector A :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (ModuleValuedFunctor.TensorAdequate.coreflector A)
          (evaluationRealizationIso τ A) ≪≫ Functor.rightUnitor _)

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction of maps from a realization, followed by the specified
module-valued coreflection, gives an adjunction without choosing preimages. -/
noncomputable def realizationCoreflectionAdjunction
    (τ : StandardTopology) (A : CommRingCat.{u}) :
    realization τ A ⊣
      affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A))) ⋙
        ModuleValuedFunctor.TensorAdequate.coreflector A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦ (affineReconstructionHomEquiv τ A F G).trans
        ((ModuleValuedFunctor.TensorAdequate.inclusion_adjunction A).homEquiv F _)
      homEquiv_naturality_left_symm := by
        intro F' F G f g
        change affineReconstruction τ A F' G
            (((ModuleValuedFunctor.TensorAdequate.inclusion_adjunction A).homEquiv F' _).symm
              (f ≫ g)) =
          (sectionsSheafificationFunctor τ A).map f ≫
            affineReconstruction τ A F G
              (((ModuleValuedFunctor.TensorAdequate.inclusion_adjunction A).homEquiv F _).symm g)
        rw [Adjunction.homEquiv_naturality_left_symm]
        exact affineReconstruction_precomp τ A f G _
      homEquiv_naturality_right := by
        intro F G G' f g
        change (ModuleValuedFunctor.TensorAdequate.inclusion_adjunction A).homEquiv F _
            (sectionsSheafificationComparison τ A F ≫
              (affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A)))).map (f ≫ g)) =
          (ModuleValuedFunctor.TensorAdequate.inclusion_adjunction A).homEquiv F _
              (sectionsSheafificationComparison τ A F ≫
                (affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A)))).map f) ≫
            (ModuleValuedFunctor.TensorAdequate.coreflector A).map
              ((affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A)))).map g)
        rw [Functor.map_comp, ← Category.assoc, Adjunction.homEquiv_naturality_right] }

set_option backward.isDefEq.respectTransparency false in
/-- The specified scheme coreflector is right adjoint to the inclusion. -/
noncomputable def coreflectorAdjunction (τ : StandardTopology) (A : CommRingCat.{u}) :
    inclusion τ A ⊣ coreflector τ A :=
  ((realizationEquivalence τ A).toAdjunction.comp
    (realizationCoreflectionAdjunction τ A)).ofNatIsoLeft
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (realizationUnitIso τ A).symm (inclusion τ A) ≪≫
        Functor.leftUnitor _)

/-- The specified coreflection counit is invertible on included adequate sheaves. -/
instance coreflectorCounitAppIsIso (τ : StandardTopology) (A : CommRingCat.{u})
    (F : AffineAdeq τ A) :
    IsIso ((coreflectorAdjunction τ A).counit.app ((inclusion τ A).obj F)) := by
  apply Adjunction.isIso_counit_app_of_iso
  exact Iso.refl _

/-- The affine-adequate category on the big `τ`-site of `Spec A` is a normal mono category. -/
lemma affineAdeq_isNormalMonoCategory (τ : StandardTopology) (A : CommRingCat.{u}) :
    IsNormalMonoCategory (AffineAdeq τ A) := sorry

/-- The affine-adequate category on the big `τ`-site of `Spec A` is a normal epi category. -/
lemma affineAdeq_isNormalEpiCategory (τ : StandardTopology) (A : CommRingCat.{u}) :
    IsNormalEpiCategory (AffineAdeq τ A) := sorry

/-- The affine-adequate category on the big `τ`-site of `Spec A` has finite products. -/
lemma affineAdeq_hasFiniteProducts (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasFiniteProducts (AffineAdeq τ A) := sorry

/-- The affine-adequate category on the big `τ`-site of `Spec A` has kernels. -/
lemma affineAdeq_hasKernels (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasKernels (AffineAdeq τ A) := sorry

/-- The affine-adequate category on the big `τ`-site of `Spec A` has cokernels. -/
lemma affineAdeq_hasCokernels (τ : StandardTopology) (A : CommRingCat.{u}) :
    HasCokernels (AffineAdeq τ A) := sorry

/-- The affine-adequate category on the big `τ`-site of `Spec A` is abelian. -/
noncomputable instance affineAdeqAbelian (τ : StandardTopology) (A : CommRingCat.{u}) :
    Abelian (AffineAdeq τ A) where
  toPreadditive := inferInstance
  toIsNormalMonoCategory := affineAdeq_isNormalMonoCategory τ A
  toIsNormalEpiCategory := affineAdeq_isNormalEpiCategory τ A
  has_finite_products := affineAdeq_hasFiniteProducts τ A
  has_kernels := affineAdeq_hasKernels τ A
  has_cokernels := affineAdeq_hasCokernels τ A

/-- The affine-adequate coreflector is additive. -/
instance coreflectorAdditive (τ : StandardTopology) (A : CommRingCat.{u}) :
    (coreflector τ A).Additive :=
  (coreflectorAdjunction τ A).right_adjoint_additive

/-- Every positive-degree right-derived value of the affine-adequate coreflector
is zero on an affine-adequate module sheaf. -/
theorem coreflectorRightDerivedIsZero (τ : StandardTopology) (A : CommRingCat.{u})
    (ℱ : AffineAdeq τ A)
    [HasInjectiveResolutions (ambientModuleCat τ A)] (p : ℕ) (hp : 0 < p) :
    IsZero (((coreflector τ A).rightDerived p).obj ((inclusion τ A).obj ℱ)) := sorry

/-- The affine-adequate coreflector has vanishing positive-degree right-derived
values on every affine-adequate module sheaf. -/
theorem coreflectorVanishesAboveZero (τ : StandardTopology) (A : CommRingCat.{u})
    (ℱ : AffineAdeq τ A)
    [HasInjectiveResolutions (ambientModuleCat τ A)] :
    Vanishes.aboveZero (coreflector τ A) ((inclusion τ A).obj ℱ) := sorry

end SheafOfModules.AffineAdeq
