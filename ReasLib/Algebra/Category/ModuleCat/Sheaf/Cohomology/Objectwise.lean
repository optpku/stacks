module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Ordinary objectwise cohomology of sheaves of modules

The coefficients are modules over the ring of sections at the chosen object.
The functor being derived is module evaluation itself. In particular this model
does not require the functor to additive sheaves to preserve injective objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{r})
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [HasInjectiveResolutions (SheafOfModules.{m} R)]

/-- Module evaluation preserves addition of coefficient morphisms pointwise. -/
instance objectwiseEvaluation_additive (X : Cᵒᵖ) :
    (evaluation.{m} R X).Additive where
  map_add := rfl

/-- Ordinary right-derived module evaluation over a site object. -/
abbrev cohomologyOverObjectFunctor (U : C) (n : ℕ) :
    SheafOfModules.{m} R ⥤ ModuleCat.{m} (R.obj.obj (op U)) :=
  (evaluation R (op U)).rightDerived n

/-- Objectwise cohomology with its native module coefficients. -/
abbrev cohomologyOverObject (F : SheafOfModules.{m} R) (U : C) (n : ℕ) :
    ModuleCat.{m} (R.obj.obj (op U)) :=
  (cohomologyOverObjectFunctor R U n).obj F

/-- Compute ordinary module cohomology using an actual module-sheaf injective resolution. -/
def cohomologyOverObjectIso {F : SheafOfModules.{m} R}
    (I : InjectiveResolution F) (U : C) (n : ℕ) :
    cohomologyOverObject R F U n ≅
      (((evaluation R (op U)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homology n :=
  I.isoRightDerivedObj (evaluation R (op U)) n

/-- The computation isomorphism is natural in the coefficient sheaf for every
resolution map extending the given coefficient morphism. -/
@[reassoc]
theorem cohomologyOverObjectIso_hom_naturality
    {F G : SheafOfModules.{m} R} (f : F ⟶ G)
    (I : InjectiveResolution F) (K : InjectiveResolution G)
    (φ : I.cocomplex ⟶ K.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ K.ι.f 0) (U : C) (n : ℕ) :
    (cohomologyOverObjectFunctor R U n).map f ≫
        (cohomologyOverObjectIso R K U n).hom =
      (cohomologyOverObjectIso R I U n).hom ≫
        ((evaluation R (op U)).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ _ n).map φ :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality f I K φ comm
    (evaluation R (op U)) n

/-- Inverse naturality for the same actual resolution map. -/
@[reassoc]
theorem cohomologyOverObjectIso_inv_naturality
    {F G : SheafOfModules.{m} R} (f : F ⟶ G)
    (I : InjectiveResolution F) (K : InjectiveResolution G)
    (φ : I.cocomplex ⟶ K.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ K.ι.f 0) (U : C) (n : ℕ) :
    (cohomologyOverObjectIso R I U n).inv ≫
        (cohomologyOverObjectFunctor R U n).map f =
      ((evaluation R (op U)).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ _ n).map φ ≫
        (cohomologyOverObjectIso R K U n).inv :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality f I K φ comm
    (evaluation R (op U)) n

/-- Degree zero recovers module evaluation by its canonical left-exact comparison. -/
def cohomologyOverObjectFunctorZeroIso (U : C) :
    cohomologyOverObjectFunctor R U 0 ≅ evaluation R (op U) :=
  (evaluation R (op U)).rightDerivedZeroIsoSelf

/-- Native objectwise cohomology vanishes in positive degrees on injective module sheaves. -/
theorem isZero_cohomologyOverObject_of_injective
    (F : SheafOfModules.{m} R) [Injective F] (U : C) (n : ℕ) (hn : 0 < n) :
    IsZero (cohomologyOverObject R F U n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (evaluation R (op U)).isZero_rightDerived_obj_injective_succ k F

end SheafOfModules

namespace CategoryTheory.Sheaf.ConstantModule.Carrier

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type r) [Ring Λ]
variable [HasWeakSheafify J RingCat.{r}] [J.WEqualsLocallyBijective RingCat.{r}]
variable [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{m} Λ) AddCommGrpCat.{m})]

instance toNative_isEquivalence : (toNative J Λ : Sheaf J (ModuleCat.{m} Λ) ⥤ _).IsEquivalence :=
  (coefficientEquivalence J Λ).isEquivalence_functor

/-- The constant-module equivalence supplies the abelian structure without a bound on
the universe of site objects or a module-valued sheafification assumption. -/
noncomputable instance (priority := low) moduleValuedSheavesAbelian :
    Abelian (Sheaf J (ModuleCat.{m} Λ)) :=
  abelianOfEquivalence (toNative J Λ)

instance toNative_additive : (toNative J Λ : Sheaf J (ModuleCat.{m} Λ) ⥤ _).Additive :=
  (toNative J Λ).additive_of_preserves_binary_products

/-- Evaluation retains the original fixed coefficient ring and module carrier. -/
abbrev fixedEvaluation (U : C) : Sheaf J (ModuleCat.{m} Λ) ⥤ ModuleCat.{m} Λ :=
  sheafToPresheaf J (ModuleCat.{m} Λ) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{m} Λ)).obj (op U)

instance fixedEvaluation_additive (U : C) : (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _).Additive where
  map_add := rfl

/-- Restrict section scalars along the actual constant-ring sheafification unit. -/
abbrev evaluationRestriction (U : C) :
    ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) ⥤ ModuleCat.{m} Λ :=
  ModuleCat.restrictScalars ((ringMap (J := J) (R := Λ)).app (op U)).hom

instance evaluationRestriction_preservesHomology (U : C) :
    (evaluationRestriction J Λ U : ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) ⥤ _).PreservesHomology where
  preservesKernels f := by infer_instance
  preservesCokernels f := by infer_instance

/-- Reverse conversion keeps every section and restricts its scalar action along
the specified unit. Both directions of this comparison are identities on sections. -/
def fromNativeEvaluationIso (U : C) :
    fromNative J Λ ⋙ (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _) ≅
      SheafOfModules.evaluation (ringSheaf J Λ) (op U) ⋙ evaluationRestriction J Λ U :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The underived comparison is evaluation of the specified sheafification unit. -/
def fixedEvaluationIso (U : C) :
    (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _) ≅
      toNative J Λ ⋙
        (SheafOfModules.evaluation (ringSheaf J Λ) (op U) ⋙ evaluationRestriction J Λ U) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (unitNatIso J Λ) (fixedEvaluation J Λ U) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (fromNativeEvaluationIso J Λ U)

/-- On sections the comparison is exactly the module-sheafification unit. -/
theorem fixedEvaluationIso_hom_apply (U : C) (F : Sheaf J (ModuleCat.{m} Λ))
    (x : F.obj.obj (op U)) :
    (fixedEvaluationIso J Λ U).hom.app F x =
      (((_root_.PresheafOfModules.sheafificationAdjunction
        (ringMap (J := J) (R := Λ))).unit.app (modulePresheaf F)).app (op U)) x :=
  sectionComparison_apply J Λ F (op U) x

/-- Transport an actual fixed-coefficient injective resolution through the proved
constant-module equivalence. No new resolution is selected here. -/
def nativeResolution {F : Sheaf J (ModuleCat.{m} Λ)} (P : InjectiveResolution F) :
    InjectiveResolution ((toNative J Λ).obj F) where
  cocomplex := ((toNative J Λ).mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  ι := (HomologicalComplex.singleMapHomologicalComplex (toNative J Λ)
      (ComplexShape.up ℕ) 0).inv.app F ≫
    ((toNative J Λ).mapHomologicalComplex (ComplexShape.up ℕ)).map P.ι
  injective n := by
    change Injective ((toNative J Λ).obj (P.cocomplex.X n))
    exact (toNative J Λ).injective_obj_of_injective (P.injective n)
  quasiIso := by infer_instance

@[simp] theorem nativeResolution_ι_f_zero
    {F : Sheaf J (ModuleCat.{m} Λ)} (P : InjectiveResolution F) :
    (nativeResolution J Λ P).ι.f 0 = (toNative J Λ).map (P.ι.f 0) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- The comparison on section complexes is induced termwise by the same unit. -/
def fixedEvaluationComplexIso (U : C) :
    (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (toNative J Λ).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        ((SheafOfModules.evaluation (ringSheaf J Λ) (op U)).mapHomologicalComplex
          (ComplexShape.up ℕ) ⋙
          (evaluationRestriction J Λ U).mapHomologicalComplex (ComplexShape.up ℕ)) :=
  NatIso.mapHomologicalComplex (fixedEvaluationIso J Λ U) _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm

/-- Exact scalar restriction commutes with the homology of the actual section complex. -/
def fixedEvaluationComplexCohomologyIso (U : C) (n : ℕ) :
    (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{m} Λ) (ComplexShape.up ℕ) n ≅
      (toNative J Λ).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        (((SheafOfModules.evaluation (ringSheaf J Λ) (op U)).mapHomologicalComplex
          (ComplexShape.up ℕ) ⋙ HomologicalComplex.homologyFunctor _ _ n) ⋙
          evaluationRestriction J Λ U) :=
  Functor.isoWhiskerRight (fixedEvaluationComplexIso J Λ U) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (HomologicalComplex.mapHomologyFunctorIso
          (evaluationRestriction J Λ U) n) ≪≫ (Functor.associator _ _ _).symm)

variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{m} Λ))]
variable [HasInjectiveResolutions (SheafOfModules.{m} (ringSheaf J Λ))]

/-- The comparison computed on a supplied actual resolution. Its two maps come from
the unit on complexes and the standard resolution and homology isomorphisms. -/
def resolutionCohomologyIso {F : Sheaf J (ModuleCat.{m} Λ)}
    (P : InjectiveResolution F) (U : C) (n : ℕ) :
    ((fixedEvaluation J Λ U).rightDerived n).obj F ≅
      (evaluationRestriction J Λ U).obj
        (SheafOfModules.cohomologyOverObject (ringSheaf J Λ) ((toNative J Λ).obj F) U n) :=
  P.isoRightDerivedObj (fixedEvaluation J Λ U) n ≪≫
    (fixedEvaluationComplexCohomologyIso J Λ U n).app P.cocomplex ≪≫
    (evaluationRestriction J Λ U).mapIso
      ((nativeResolution J Λ P).isoRightDerivedObj
        (SheafOfModules.evaluation (ringSheaf J Λ) (op U)) n).symm

/-- Compatibility holds for every resolution map extending the coefficient morphism. -/
@[reassoc]
theorem resolutionCohomologyIso_hom_naturality
    {F G : Sheaf J (ModuleCat.{m} Λ)} (f : F ⟶ G)
    (P : InjectiveResolution F) (Q : InjectiveResolution G)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0) (U : C) (n : ℕ) :
    ((fixedEvaluation J Λ U).rightDerived n).map f ≫
        (resolutionCohomologyIso J Λ Q U n).hom =
      (resolutionCohomologyIso J Λ P U n).hom ≫
        (evaluationRestriction J Λ U).map
          ((SheafOfModules.cohomologyOverObjectFunctor (ringSheaf J Λ) U n).map
            ((toNative J Λ).map f)) := by
  let T := toNative J Λ
  let L := SheafOfModules.evaluation (ringSheaf J Λ) (op U)
  let S := evaluationRestriction J Λ U
  let ψ := (T.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hψ : (nativeResolution J Λ P).ι.f 0 ≫ ψ.f 0 =
      T.map f ≫ (nativeResolution J Λ Q).ι.f 0 := by
    rw [nativeResolution_ι_f_zero, nativeResolution_ι_f_zero]
    change T.map (P.ι.f 0) ≫ T.map (φ.f 0) = T.map f ≫ T.map (Q.ι.f 0)
    simpa only [← T.map_comp] using T.congr_map comm
  have h := congrArg (fun k => S.map k)
    (InjectiveResolution.isoRightDerivedObj_inv_naturality
      (T.map f) (nativeResolution J Λ P) (nativeResolution J Λ Q) ψ hψ L n)
  simp only [Functor.map_comp] at h
  simp only [resolutionCohomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f P Q φ comm]
  have hα := (fixedEvaluationComplexCohomologyIso J Λ U n).hom.naturality φ
  simp only [Functor.comp_map] at hα
  rw [reassoc_of% hα]
  simpa only [T, L, S, ψ, SheafOfModules.cohomologyOverObjectFunctor,
    Functor.comp_map, Category.assoc] using
    congrArg (fun k => (P.isoRightDerivedObj (fixedEvaluation J Λ U) n).hom ≫
      (fixedEvaluationComplexCohomologyIso J Λ U n).hom.app P.cocomplex ≫ k) h.symm

/-- Computing the comparison on a different resolution gives the same specified map. -/
theorem resolutionCohomologyIso_hom_eq
    {F : Sheaf J (ModuleCat.{m} Λ)} (P Q : InjectiveResolution F) (U : C) (n : ℕ) :
    (resolutionCohomologyIso J Λ P U n).hom =
      (resolutionCohomologyIso J Λ Q U n).hom := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    (resolutionCohomologyIso_hom_naturality J Λ (𝟙 F) P Q
    (InjectiveResolution.desc (𝟙 F) Q P)
    (InjectiveResolution.desc_commutes_zero (𝟙 F) Q P) U n).symm

/-- All-degree comparison with the native cohomology of the constant-module view.
The scalar action is restricted along `ringMap`; the carriers and the coefficient ring
are the original ones, independently of the site object universe. -/
def cohomologyComparisonIso (U : C) (n : ℕ) :
    (fixedEvaluation J Λ U : Sheaf J (ModuleCat.{m} Λ) ⥤ _).rightDerived n ≅
      toNative J Λ ⋙
        (SheafOfModules.cohomologyOverObjectFunctor (ringSheaf J Λ) U n ⋙
          evaluationRestriction J Λ U) :=
  NatIso.ofComponents (fun F => resolutionCohomologyIso J Λ (injectiveResolution F) U n)
    (fun {F G} f => resolutionCohomologyIso_hom_naturality J Λ f
      (injectiveResolution F) (injectiveResolution G)
      (InjectiveResolution.desc f (injectiveResolution G) (injectiveResolution F))
      (InjectiveResolution.desc_commutes_zero f (injectiveResolution G) (injectiveResolution F))
      U n)

end CategoryTheory.Sheaf.ConstantModule.Carrier
