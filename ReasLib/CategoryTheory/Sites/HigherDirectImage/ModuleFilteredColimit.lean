module

public import ReasLib.CategoryTheory.Sites.HigherDirectImage.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.Objectwise
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.FilteredColimitNative
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Native module cohomology and scalar restriction

This leaf supplies the forward evaluation comparison from the specified module
sheafification unit, exposes the fixed/native coefficient equivalence owned by
`Constant.lean`, and transports the native filtered-colimit theorem through
restriction of scalars. Model identities are expressed by the specified units,
counits, and evaluation comparison; no definitionally equal model is assumed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v r m

namespace CategoryTheory.Sheaf.HigherDirectImage.NativeModuleComparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Evaluation

variable (A : Type r) [Ring A]
variable [HasWeakSheafify J RingCat.{r}]
variable [J.WEqualsLocallyBijective RingCat.{r}]
variable [HasWeakSheafify J AddCommGrpCat.{max r m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max r m}]

/-- Evaluate a constant-ring module sheaf and restrict along the specified
constant-ring sheafification map. -/
abbrev restrictedEvaluation (U : C) :=
  SheafOfModules.evaluation.{max r m}
      ((constantSheaf J RingCat.{r}).obj (RingCat.of A)) (op U) ⋙
    ModuleCat.restrictScalars ((ConstantModule.ringMap (J := J) (R := A)).app (op U)).hom

/-- The canonical forward comparison is the evaluation of the module
sheafification unit, not a chosen isomorphism between coefficient models. -/
def evaluationComparison (U : C) :
    sheafToPresheaf J (ModuleCat.{max r m} A) ⋙
        (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{max r m} A)).obj (op U) ⟶
      ConstantModule.sheafFunctor ⋙ restrictedEvaluation (J := J) A U where
  app F :=
    ((PresheafOfModules.sheafificationAdjunction
      (ConstantModule.ringMap (J := J) (R := A))).unit.app
        (ConstantModule.presheaf F)).app (op U)
  naturality {F G} f := by
    exact congrArg (fun k => k.app (op U))
      ((PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := A))).unit.naturality
          (ConstantModule.presheafMap f))

/-- On sections the forward comparison is exactly the specified unit. -/
@[simp]
theorem evaluationComparison_app (U : C) (F : Sheaf J (ModuleCat.{max r m} A)) :
    (evaluationComparison (J := J) A U).app F =
      ((PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := A))).unit.app
          (ConstantModule.presheaf F)).app (op U) := rfl

end Evaluation

section DerivedFixedModel

variable (A : Type r) [Ring A]
variable [HasSheafify J (ModuleCat.{max r m} A)]
variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{max r m} A))]
variable [HasWeakSheafify J RingCat.{r}]
variable [J.WEqualsLocallyBijective RingCat.{r}]
variable [HasWeakSheafify J AddCommGrpCat.{max r m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max r m}]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max r m} A) AddCommGrpCat.{max r m})]

/-- The fixed-coefficient objectwise derived evaluation occurring in
`ModuleCoefficients.evaluationIso`. -/
abbrev fixedCohomologyEvaluation (U : C) (n : ℕ) :
    Sheaf J (ModuleCat.{max r m} A) ⥤ ModuleCat.{max r m} A :=
  ModuleCoefficients.cohomologyPresheafFunctor (JC := J) A n ⋙
    (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{max r m} A)).obj (op U)

/-- The native evaluation functor after applying the canonical constant-module view. -/
abbrev nativeCompositeEvaluation (U : C) :
    Sheaf J (ModuleCat.{max r m} A) ⥤ ModuleCat.{max r m} A :=
  ConstantModule.sheafFunctor ⋙ restrictedEvaluation (J := J) A U

/-- The explicit fixed/native coefficient equivalence supplied by the
constant-module owner, retained here as the bridge consumed by derived APIs. -/
abbrev coefficientEquivalence :=
  ConstantModule.Carrier.coefficientEquivalence (J := J) (Λ := A)

abbrev coefficientUnitIso (F : Sheaf J (ModuleCat.{max r m} A)) :=
  ConstantModule.Carrier.unitIso (J := J) (Λ := A) F

abbrev coefficientCounitIso
    (M : SheafOfModules.{max r m} (ConstantModule.Carrier.ringSheaf J A)) :=
  ConstantModule.Carrier.counitIso (J := J) (Λ := A) M

/-- The canonical all-degree fixed-model comparison supplied by the
`ModuleCoefficients` owner. -/
abbrev fixedEvaluationIso (U : C) (n : ℕ) :=
  ModuleCoefficients.evaluationIso (JC := J) A U n

/-- Fixed-module higher direct images satisfy the existing derived-evaluation
covering criterion, whose conclusion is the specified `colimit.post`. -/
theorem fixedColimitComparison_isIso_of_derivedEvaluation_cover
    {D : Type u} [Category.{v} D] {JD : GrothendieckTopology D}
    (u : D ⥤ C) [Functor.IsContinuous u JD J]
    [HasSheafify JD (ModuleCat.{max r m} A)]
    [JD.WEqualsLocallyBijective (ModuleCat.{max r m} A)]
    {I : Type m} [Category.{m} I]
    [HasColimitsOfShape I (ModuleCat.{max r m} A)]
    [HasColimitsOfShape I (Sheaf J (ModuleCat.{max r m} A))]
    [HasColimitsOfShape I (Sheaf JD (ModuleCat.{max r m} A))]
    (F : I ⥤ Sheaf J (ModuleCat.{max r m} A)) (p : ℕ)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V), S g →
        IsIso (colimit.post F
          ((sheafToPresheaf J (ModuleCat.{max r m} A) ⋙
            (evaluation Cᵒᵖ (ModuleCat.{max r m} A)).obj (op (u.obj W))).rightDerived p))) :
    IsIso (ModuleCoefficients.colimitComparison (JD := JD) A u F p) :=
  ModuleCoefficients.colimitComparison_isIso_of_derivedEvaluation_cover
    (JC := J) (JD := JD) A u F p hcover

end DerivedFixedModel

section Cohomology

variable (R : Sheaf J RingCat.{r})
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [HasInjectiveResolutions (SheafOfModules.{m} R)]
variable (A : Type r) [Ring A] (U : C) (φ : A →+* R.obj.obj (op U))

/-- Native ordinary cohomology, followed by scalar restriction. No preservation
of injectives by an additive forgetful functor is used. -/
abbrev restrictedCohomology (n : ℕ) : SheafOfModules.{m} R ⥤ ModuleCat.{m} A :=
  SheafOfModules.cohomologyOverObjectFunctor R U n ⋙ ModuleCat.restrictScalars φ

variable {I : Type m} [SmallCategory I]

/-- The transported map remains the specified `colimit.post`. -/
abbrev restrictedComparison (F : I ⥤ SheafOfModules.{m} R) (n : ℕ) :=
  colimit.post F (restrictedCohomology R A U φ n)

@[reassoc (attr := simp)]
theorem ι_restrictedComparison (F : I ⥤ SheafOfModules.{m} R) (n : ℕ) (i : I) :
    colimit.ι (F ⋙ restrictedCohomology R A U φ n) i ≫
        restrictedComparison R A U φ F n =
      (restrictedCohomology R A U φ n).map (colimit.ι F i) :=
  colimit.ι_post F _ i

set_option backward.isDefEq.respectTransparency false in
/-- Injection formulas identify the transported native comparison with the
canonical comparison for the composite functor. -/
theorem restrictedComparison_eq (F : I ⥤ SheafOfModules.{m} R) (n : ℕ) :
    restrictedComparison R A U φ F n =
      colimit.post (F ⋙ SheafOfModules.cohomologyOverObjectFunctor R U n)
          (ModuleCat.restrictScalars φ) ≫
        (ModuleCat.restrictScalars φ).map
          (SheafOfModules.FilteredColimitNative.cohomologyComparison R F U n) := by
  apply colimit.hom_ext
  intro i
  rw [ι_restrictedComparison]
  change (ModuleCat.restrictScalars φ).map
      ((SheafOfModules.cohomologyOverObjectFunctor R U n).map (colimit.ι F i)) =
    colimit.ι ((F ⋙ SheafOfModules.cohomologyOverObjectFunctor R U n) ⋙
        ModuleCat.restrictScalars φ) i ≫
      colimit.post (F ⋙ SheafOfModules.cohomologyOverObjectFunctor R U n)
        (ModuleCat.restrictScalars φ) ≫
      (ModuleCat.restrictScalars φ).map
        (SheafOfModules.FilteredColimitNative.cohomologyComparison R F U n)
  rw [colimit.ι_post_assoc, ← Functor.map_comp,
    SheafOfModules.FilteredColimitNative.ι_cohomologyComparison]

set_option backward.isDefEq.respectTransparency false in
/-- Finite-cover hypotheses imply invertibility after scalar restriction in
every degree, by the native theorem and preservation of colimits by scalar
restriction. Invertibility is a conclusion, not an input. -/
theorem restrictedComparison_isIso [IsFiltered I] [UnivLE.{max v r, m}]
    {B : Set C} {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} V)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B Cov)
    (hU : U ∈ B) (F : I ⥤ SheafOfModules.{m} R) (n : ℕ) :
    IsIso (restrictedComparison R A U φ F n) := by
  rw [restrictedComparison_eq]
  letI := SheafOfModules.FilteredColimitNative.cohomologyComparison_isIso R hCov F hU n
  infer_instance

end Cohomology

end CategoryTheory.Sheaf.HigherDirectImage.NativeModuleComparison

namespace CategoryTheory.Sheaf.HigherDirectImage.NativeModuleComparison

section NativeBridge

universe uD vD

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (A : Type r) [Ring A]
variable [HasSheafify J (ModuleCat.{m} A)]
variable [HasWeakSheafify J RingCat.{r}] [J.WEqualsLocallyBijective RingCat.{r}]
variable [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{m} A) AddCommGrpCat.{m})]
variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{m} A))]
variable [HasInjectiveResolutions (SheafOfModules.{m} (ConstantModule.Carrier.ringSheaf J A))]

/-- All-degree comparison from the fixed-coefficient cohomology presheaf to native
module-sheaf cohomology, with scalars restricted along the specified `ringMap`.
It is the composite of `ModuleCoefficients.evaluationIso` and the actual
resolution comparison owned by `Objectwise`. -/
def objectCohomologyIso (U : C) (n : ℕ) :
    ModuleCoefficients.cohomologyPresheafFunctor (JC := J) A n ⋙
        (evaluation Cᵒᵖ (ModuleCat.{m} A)).obj (op U) ≅
      ConstantModule.Carrier.toNative.{u, v, r, m} J A ⋙
        (SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m}
          (ConstantModule.Carrier.ringSheaf J A) U n ⋙
            ConstantModule.Carrier.evaluationRestriction.{u, v, r, m} J A U) :=
  ModuleCoefficients.evaluationIso A U n ≪≫
    ConstantModule.Carrier.cohomologyComparisonIso.{u, v, r, m} J A U n

/-- Compatibility with the specified fixed-coefficient `evaluationIso`, in every degree. -/
@[simp]
theorem objectCohomologyIso_hom_app (U : C) (n : ℕ)
    (F : Sheaf J (ModuleCat.{m} A)) :
    (objectCohomologyIso (J := J) A U n).hom.app F =
      (ModuleCoefficients.evaluationIso A U n).hom.app F ≫
        (ConstantModule.Carrier.cohomologyComparisonIso.{u, v, r, m} J A U n).hom.app F := rfl

/-- The comparison on any coefficient-colimit injection is induced by the same
native coefficient injection, with the original module carrier universe. -/
@[reassoc]
theorem objectCohomologyIso_colimit_ι
    {I : Type m} [SmallCategory I] (F : I ⥤ Sheaf J (ModuleCat.{m} A))
    [HasColimit F] (U : C) (n : ℕ) (i : I) :
    (ModuleCoefficients.cohomologyPresheafFunctor (JC := J) A n ⋙
        (evaluation Cᵒᵖ (ModuleCat.{m} A)).obj (op U)).map (colimit.ι F i) ≫
        (objectCohomologyIso (J := J) A U n).hom.app (colimit F) =
      (objectCohomologyIso (J := J) A U n).hom.app (F.obj i) ≫
        (ConstantModule.Carrier.evaluationRestriction.{u, v, r, m} J A U).map
          ((SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m}
            (ConstantModule.Carrier.ringSheaf J A) U n).map
              ((ConstantModule.Carrier.toNative.{u, v, r, m} J A).map (colimit.ι F i))) :=
  (objectCohomologyIso (J := J) A U n).hom.naturality (colimit.ι F i)

set_option backward.isDefEq.respectTransparency false in
/-- Across both coefficient models the transported map is exactly the canonical
`colimit.post`: scalar restriction, native cohomology comparison, and the
coefficient-sheaf comparison occur in this order. The proof checks each original
colimit injection and assumes no preservation of these colimits. -/
theorem objectCohomologyIso_colimit_post
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I]
    (F : I ⥤ Sheaf J (ModuleCat.{m} A)) [HasColimit F] (U : C) (n : ℕ) :
    let Q := ModuleCoefficients.cohomologyPresheafFunctor (JC := J) A n ⋙
      (evaluation Cᵒᵖ (ModuleCat.{m} A)).obj (op U)
    let T : Sheaf J (ModuleCat.{m} A) ⥤ _ := ConstantModule.Carrier.toNative.{u, v, r, m} J A
    let H := SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m}
      (ConstantModule.Carrier.ringSheaf J A) U n
    let S := ConstantModule.Carrier.evaluationRestriction.{u, v, r, m} J A U
    colimit.post F Q ≫ (objectCohomologyIso (J := J) A U n).hom.app (colimit F) =
      colimMap (Functor.whiskerLeft F (objectCohomologyIso (J := J) A U n).hom) ≫
        colimit.post ((F ⋙ T) ⋙ H) S ≫
          S.map (SheafOfModules.FilteredColimitNative.cohomologyComparison
            (ConstantModule.Carrier.ringSheaf J A) (F ⋙ T) U n) ≫
              S.map (H.map (colimit.post F T)) := by
  dsimp only
  let T : Sheaf J (ModuleCat.{m} A) ⥤ _ := ConstantModule.Carrier.toNative.{u, v, r, m} J A
  let H := SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m}
    (ConstantModule.Carrier.ringSheaf J A) U n
  let S := ConstantModule.Carrier.evaluationRestriction.{u, v, r, m} J A U
  apply colimit.hom_ext
  intro i
  simp only [colimit.ι_post_assoc, ι_colimMap_assoc, Functor.whiskerLeft_app]
  change _ = (objectCohomologyIso (J := J) A U n).hom.app (F.obj i) ≫
    colimit.ι (((F ⋙ T) ⋙ H) ⋙ S) i ≫ colimit.post ((F ⋙ T) ⋙ H) S ≫
      S.map (colimit.post (F ⋙ T) H) ≫ S.map (H.map (colimit.post F T))
  rw [colimit.ι_post_assoc, ← S.map_comp_assoc, colimit.ι_post,
    ← S.map_comp, ← H.map_comp, colimit.ι_post]
  exact (objectCohomologyIso (J := J) A U n).hom.naturality (colimit.ι F i)

/-- Under the native finite sieve-cofinal hypotheses, the canonical ordinary
right-derived evaluation comparison for fixed module coefficients is invertible.
The native theorem is applied to the actual diagram `F ⋙ toNative`. -/
theorem fixedDerivedEvaluation_colimit_post_isIso
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I] [IsFiltered I]
    {B : Set C} {Cov : ∀ U : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B Cov)
    (F : I ⥤ Sheaf J (ModuleCat.{m} A)) [HasColimit F]
    {U : C} (hU : U ∈ B) (n : ℕ) :
    IsIso (colimit.post F
      ((sheafToPresheaf J (ModuleCat.{m} A) ⋙
        (evaluation Cᵒᵖ (ModuleCat.{m} A)).obj (op U)).rightDerived n)) := by
  let T : Sheaf J (ModuleCat.{m} A) ⥤ _ := ConstantModule.Carrier.toNative.{u, v, r, m} J A
  let H := SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m}
    (ConstantModule.Carrier.ringSheaf J A) U n
  let S := ConstantModule.Carrier.evaluationRestriction.{u, v, r, m} J A U
  letI : IsIso (colimit.post (F ⋙ T) H) :=
    SheafOfModules.FilteredColimitNative.cohomologyComparison_isIso
      (ConstantModule.Carrier.ringSheaf J A) hCov (F ⋙ T) hU n
  letI : PreservesColimit (F ⋙ T) H := preservesColimit_of_isIso_post H (F ⋙ T)
  letI : PreservesColimit ((F ⋙ T) ⋙ H) S := inferInstance
  letI : PreservesColimit F (T ⋙ (H ⋙ S)) := inferInstance
  letI : PreservesColimit F
      ((ConstantModule.Carrier.fixedEvaluation.{u, v, r, m} J A U).rightDerived n) :=
    preservesColimit_of_natIso F (ConstantModule.Carrier.cohomologyComparisonIso.{u, v, r, m} J A U n).symm
  infer_instance

/-- Native finite-cover object-cohomology comparison implies the fixed-module
higher-direct-image colimit comparison. The only covering input concerns membership
in the selected finite sieve system; no final `IsIso` or preservation is assumed. -/
theorem higherDirectImage_colimit_post_isIso_of_finiteSieveSystem
    {D : Type uD} [Category.{vD} D] {JD : GrothendieckTopology D}
    (u : D ⥤ C) [Functor.IsContinuous u JD J]
    [HasSheafify JD (ModuleCat.{m} A)] [JD.WEqualsLocallyBijective (ModuleCat.{m} A)]
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I (Sheaf J (ModuleCat.{m} A))]
    [HasColimitsOfShape I (Sheaf JD (ModuleCat.{m} A))]
    {B : Set C} {Cov : ∀ U : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B Cov)
    (F : I ⥤ Sheaf J (ModuleCat.{m} A)) (n : ℕ)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V), S g → u.obj W ∈ B) :
    IsIso (ModuleCoefficients.colimitComparison (JC := J) (JD := JD) A u F n) := by
  apply ModuleCoefficients.colimitComparison_isIso_of_derivedEvaluation_cover A u F n
  intro V
  obtain ⟨S, hS, hB⟩ := hcover V
  exact ⟨S, hS, fun {_} g hg =>
    fixedDerivedEvaluation_colimit_post_isIso A hCov F (hB g hg) n⟩

end NativeBridge

end CategoryTheory.Sheaf.HigherDirectImage.NativeModuleComparison
