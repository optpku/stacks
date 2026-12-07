module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Total
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck

/-!
# Functorial nonnegative Čech totals

Iterating the cokernel of the Grothendieck injective embedding gives an actual nonnegative
resolution functor. Its maps are induced by the same embedding and cokernel functors, rather
than chosen lifts between independent resolutions. Applying the existing Čech totalization
then gives a filtered-complex functor on all coefficient sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace ComplexShape

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

namespace FunctorialResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasFunctorialInjectives C]

/-- The cokernel of the specified natural injective embedding, including its induced maps. -/
def quotient : C ⥤ C :=
  (HasFunctorialInjectives.ι (C := C)).arrowFunctor ⋙ coker C

/-- Successive cokernels, before embedding in the next injective term. -/
def syzygy : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => syzygy n ⋙ quotient

/-- The degree-`n` injective term is the injective target of the `n`th syzygy. -/
abbrev term (n : ℕ) : C ⥤ C :=
  syzygy n ⋙ HasFunctorialInjectives.functor

/-- The natural cokernel projection of the specified embedding. -/
def projection : HasFunctorialInjectives.functor (C := C) ⟶ quotient :=
  Functor.whiskerLeft (HasFunctorialInjectives.ι (C := C)).arrowFunctor (coker.π C)

/-- The resolution differential is the cokernel projection followed by the next embedding. -/
def differential (n : ℕ) : term (C := C) n ⟶ term (n + 1) :=
  Functor.whiskerLeft (syzygy n) projection ≫
    Functor.whiskerLeft (syzygy (n + 1)) HasFunctorialInjectives.ι

/-- Consecutive differentials compose to zero by the defining cokernel relation. -/
theorem differential_sq (n : ℕ) (F : C) :
    (differential n).app F ≫ (differential (n + 1)).app F = 0 := by
  simp only [differential, projection, NatTrans.comp_app, Functor.whiskerLeft_app]
  change (cokernel.π (HasFunctorialInjectives.ι.app ((syzygy n).obj F)) ≫
    HasFunctorialInjectives.ι.app ((syzygy (n + 1)).obj F)) ≫
    (cokernel.π (HasFunctorialInjectives.ι.app ((syzygy (n + 1)).obj F)) ≫
      HasFunctorialInjectives.ι.app ((syzygy (n + 1 + 1)).obj F)) = 0
  simp only [Category.assoc, cokernel.condition_assoc, comp_zero, zero_comp]

/-- An explicit complex, concentrated in nonnegative degrees. -/
def complex (F : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => (term n).obj F)
    (fun n => (differential n).app F) (fun n => differential_sq n F)

/-- Computation of the actual adjacent differential. -/
@[simp]
theorem complex_d (F : C) (n : ℕ) :
    (complex F).d n (n + 1) = (differential n).app F := by
  dsimp only [complex]
  exact CochainComplex.of_d (fun i => (term i).obj F) (fun i => (differential i).app F) n

/-- The whole resolution, including its strict action on coefficient morphisms. -/
def functor : C ⥤ CochainComplex C ℕ where
  obj := complex
  map f := CochainComplex.ofHom (fun n => (term n).map f) (fun n => by
    simpa only [complex_d] using (differential n).naturality f)
  map_id F := by
    ext n
    exact (term n).map_id F
  map_comp f g := by
    ext n
    exact (term n).map_comp f g

/-- Component formula for the strict resolution maps. -/
@[simp]
theorem functor_map_f {F G : C} (f : F ⟶ G) (n : ℕ) :
    ((functor (C := C)).map f).f n = (term n).map f := rfl

/-- The specified embedding supplies the augmentation in degree zero. -/
def augmentation (F : C) : (CochainComplex.single₀ C).obj F ⟶ complex F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨HasFunctorialInjectives.ι.app F, by
      rw [show (1 : ℕ) = 0 + 1 from rfl, complex_d]
      change HasFunctorialInjectives.ι.app F ≫
        (cokernel.π (HasFunctorialInjectives.ι.app F) ≫ _) = 0
      simp only [cokernel.condition_assoc, zero_comp]⟩

/-- The augmentation is natural already as a map of nonnegative complexes. -/
theorem augmentation_naturality {F G : C} (f : F ⟶ G) :
    (CochainComplex.single₀ C).map f ≫ augmentation G =
      augmentation F ≫ (functor (C := C)).map f := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((CochainComplex.single₀ C).map f).f 0 ≫ (augmentation G).f 0 =
    (augmentation F).f 0 ≫ ((functor (C := C)).map f).f 0
  simp only [CochainComplex.single₀_map_f_zero, augmentation,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, functor_map_f]
  exact (HasFunctorialInjectives.ι (C := C)).naturality f

/-- Each term is an injective target, with no extra condition on the coefficient. -/
theorem term_injective (F : C) (n : ℕ) : Injective ((complex F).X n) :=
  HasFunctorialInjectives.injective_obj _

/-- The augmented short complex is exact in degree zero. -/
theorem exact_zero (F : C) :
    (ShortComplex.mk (HasFunctorialInjectives.ι.app F) ((differential 0).app F)
      (by
        change HasFunctorialInjectives.ι.app F ≫
          (cokernel.π (HasFunctorialInjectives.ι.app F) ≫ _) = 0
        simp only [cokernel.condition_assoc, zero_comp])).Exact := by
  let α : ShortComplex.mk (HasFunctorialInjectives.ι.app F)
      (cokernel.π (HasFunctorialInjectives.ι.app F)) (cokernel.condition _) ⟶
      ShortComplex.mk (HasFunctorialInjectives.ι.app F) ((differential 0).app F)
        (by
        change HasFunctorialInjectives.ι.app F ≫
          (cokernel.π (HasFunctorialInjectives.ι.app F) ≫ _) = 0
        simp only [cokernel.condition_assoc, zero_comp]) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := HasFunctorialInjectives.ι.app ((syzygy 1).obj F) }
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

/-- Exactness in every positive degree follows from the preceding cokernel projection. -/
theorem exact_succ (F : C) (n : ℕ) : (complex F).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  let e := HasFunctorialInjectives.ι.app ((syzygy (n + 1)).obj F)
  let α : (complex F).sc' n (n + 1) (n + 1 + 1) ⟶
      ShortComplex.mk e ((differential (n + 1)).app F)
        (by
          change e ≫ (cokernel.π e ≫ _) = 0
          simp only [cokernel.condition_assoc, zero_comp]) :=
    { τ₁ := cokernel.π (HasFunctorialInjectives.ι.app ((syzygy n).obj F))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change cokernel.π (HasFunctorialInjectives.ι.app ((syzygy n).obj F)) ≫ e =
          (complex F).d n (n + 1) ≫ 𝟙 _
        rw [Category.comp_id, complex_d]
        rfl
      comm₂₃ := by
        change (𝟙 ((term (n + 1)).obj F)) ≫ (differential (n + 1)).app F =
          (complex F).d (n + 1) (n + 1 + 1) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id, complex_d] }
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact exact_zero ((syzygy (n + 1)).obj F)

/-- The explicit augmentation is a quasi-isomorphism. -/
theorem augmentation_quasiIso (F : C) : QuasiIso (augmentation F) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨exact_zero F, HasFunctorialInjectives.mono_app F⟩
      refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        change HasFunctorialInjectives.ι.app F = (augmentation F).f 0
        simp only [augmentation, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      · change (𝟙 _) ≫ (differential 0).app F = (complex F).d 0 1 ≫ (𝟙 _)
        rw [Category.id_comp, Category.comp_id]
        exact (complex_d F 0).symm
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact exact_succ F n
    · apply CochainComplex.exactAt_succ_single_obj

/-- This resolution has explicit complex and augmentation data; no existence theorem is selected. -/
def resolution (F : C) : CategoryTheory.InjectiveResolution F where
  cocomplex := complex F
  injective := term_injective F
  ι := augmentation F
  quasiIso := augmentation_quasiIso F

end FunctorialResolution

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

-- Use the proved large-site Grothendieck certificate for the actual module category.
local instance : IsGrothendieckAbelian.{u} X.Modules := Modules.isGrothendieckAbelian X
local instance : HasFunctorialInjectives X.Modules :=
  IsGrothendieckAbelian.hasFunctorialInjectives

/-- A strict nonnegative injective-resolution functor for all module sheaves on `X`. -/
abbrev coefficientResolutionFunctor : X.Modules ⥤ CochainComplex X.Modules ℕ :=
  FunctorialResolution.functor

/-- The explicit injective resolution underlying the coefficient functor. -/
abbrev coefficientResolution (F : X.Modules) : CategoryTheory.InjectiveResolution F :=
  FunctorialResolution.resolution F

/-- Comparison with the resolution used by the existing Čech/sections owner. Mathlib builds
both comparison maps by injectivity and proves the homotopy inverse identities. -/
def coefficientResolutionHomotopyEquiv (F : X.Modules) :
    HomotopyEquiv (coefficientResolutionFunctor.obj F)
      (@injectiveResolution X.Modules _ _ F
        ((Modules.hasInjectiveResolutions X).out F)).cocomplex :=
  CategoryTheory.InjectiveResolution.homotopyEquiv (coefficientResolution F) _

/-- An actual Čech filtered-total functor on the entire coefficient category. No covering or
acyclicity hypothesis is needed to construct its objects or maps. -/
abbrev coefficientFilteredFunctor :
    X.Modules ⥤ FilteredComplex (ModuleCat (sectionsRingOnOpen X U)) :=
  coefficientResolutionFunctor ⋙ integerCechFilteredFunctor U cover

/-- Coefficient identity morphisms give identity filtered-complex maps. -/
@[simp]
theorem coefficientFilteredFunctor_map_id (F : X.Modules) :
    (coefficientFilteredFunctor U cover).map (𝟙 F) = 𝟙 _ :=
  (coefficientFilteredFunctor U cover).map_id F

/-- Coefficient composition gives composition of the actual total maps. -/
@[simp]
theorem coefficientFilteredFunctor_map_comp {F G H : X.Modules}
    (f : F ⟶ G) (g : G ⟶ H) :
    (coefficientFilteredFunctor U cover).map (f ≫ g) =
      (coefficientFilteredFunctor U cover).map f ≫
        (coefficientFilteredFunctor U cover).map g :=
  (coefficientFilteredFunctor U cover).map_comp f g

/-- After forgetting the filtration, the coefficient map is the actual total of the bicomplex
map induced by the strict nonnegative resolution map. -/
@[simp]
theorem coefficientFilteredFunctor_map_f_hom {F G : X.Modules}
    (f : F ⟶ G) (n : ℤ) :
    (((coefficientFilteredFunctor U cover).map f).f n).hom =
      (HomologicalComplex₂.total.map ((integerCechBicomplexFunctor U cover).map
        (coefficientResolutionFunctor.map f)) (up ℤ)).f n := rfl

/-- The forward resolution comparison respects the specified augmentation. -/
@[reassoc]
theorem coefficientResolutionHomotopyEquiv_hom_augmentation (F : X.Modules) :
    (coefficientResolution F).ι ≫ (coefficientResolutionHomotopyEquiv F).hom =
      (@injectiveResolution X.Modules _ _ F
        ((Modules.hasInjectiveResolutions X).out F)).ι :=
  CategoryTheory.InjectiveResolution.homotopyEquiv_hom_ι _ _

/-- The reverse resolution comparison also respects the specified augmentation. -/
@[reassoc]
theorem coefficientResolutionHomotopyEquiv_inv_augmentation (F : X.Modules) :
    (@injectiveResolution X.Modules _ _ F
        ((Modules.hasInjectiveResolutions X).out F)).ι ≫
      (coefficientResolutionHomotopyEquiv F).inv = (coefficientResolution F).ι :=
  CategoryTheory.InjectiveResolution.homotopyEquiv_inv_ι _ _

/-- Pointwise resolution comparisons commute with coefficient maps up to this explicit
injective-resolution homotopy. The old pointwise lifts need not form a strict functor. -/
def coefficientResolutionComparisonHomotopy {F G : X.Modules} (f : F ⟶ G) :
    Homotopy (coefficientResolutionFunctor.map f ≫ (coefficientResolutionHomotopyEquiv G).hom)
      ((coefficientResolutionHomotopyEquiv F).hom ≫
        CategoryTheory.InjectiveResolution.desc f
          (@injectiveResolution X.Modules _ _ G ((Modules.hasInjectiveResolutions X).out G))
          (@injectiveResolution X.Modules _ _ F ((Modules.hasInjectiveResolutions X).out F))) := by
  apply CategoryTheory.InjectiveResolution.descHomotopy f
    (I := coefficientResolution F)
    (J := @injectiveResolution X.Modules _ _ G ((Modules.hasInjectiveResolutions X).out G))
  · rw [← Category.assoc]
    change (FunctorialResolution.augmentation F ≫ coefficientResolutionFunctor.map f) ≫ _ = _
    rw [← FunctorialResolution.augmentation_naturality, Category.assoc]
    change (CochainComplex.single₀ X.Modules).map f ≫
      (coefficientResolution G).ι ≫ (coefficientResolutionHomotopyEquiv G).hom = _
    rw [coefficientResolutionHomotopyEquiv_hom_augmentation]
  · rw [← Category.assoc, coefficientResolutionHomotopyEquiv_hom_augmentation,
      CategoryTheory.InjectiveResolution.desc_commutes]

/-- The strict-resolution β, constructed directly from its degree-zero augmentation. -/
abbrev cechToCoefficientTotal (F : X.Modules) :=
  cechToResolutionTotal U cover (coefficientResolution F)

/-- The strict-resolution α, constructed from sections-to-Čech augmentations. -/
abbrev sectionsToCoefficientTotal (F : X.Modules) :=
  sectionsToResolutionTotal U cover (coefficientResolution F)

/-- The forward nonnegative total comparison commutes with the existing β. -/
@[reassoc]
theorem cechToCoefficientTotal_comparison (F : X.Modules) :
    cechToCoefficientTotal U cover F ≫ (resolutionCechTotalFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).hom = cechToTotal U cover F :=
  cechToResolutionTotal_naturality U cover _ _ _
    (coefficientResolutionHomotopyEquiv_hom_augmentation F)

/-- The reverse nonnegative total comparison commutes with β. -/
@[reassoc]
theorem cechToTotal_coefficientComparison (F : X.Modules) :
    cechToTotal U cover F ≫ (resolutionCechTotalFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).inv = cechToCoefficientTotal U cover F :=
  cechToResolutionTotal_naturality U cover _ _ _
    (coefficientResolutionHomotopyEquiv_inv_augmentation F)

/-- The forward total comparison commutes with the existing α and the sections comparison. -/
@[reassoc]
theorem sectionsToCoefficientTotal_comparison (F : X.Modules) :
    ((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (up ℕ)).map
        (coefficientResolutionHomotopyEquiv F).hom ≫ sectionsToTotal U cover F =
      sectionsToCoefficientTotal U cover F ≫ (resolutionCechTotalFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).hom :=
  sectionsToResolutionTotal_naturality U cover _ _ _

/-- The reverse total comparison commutes with α and the reverse sections comparison. -/
@[reassoc]
theorem sectionsToTotal_coefficientComparison (F : X.Modules) :
    ((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (up ℕ)).map
        (coefficientResolutionHomotopyEquiv F).inv ≫ sectionsToCoefficientTotal U cover F =
      sectionsToTotal U cover F ≫ (resolutionCechTotalFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).inv :=
  sectionsToResolutionTotal_naturality U cover _ _ _

/-- The strict coefficient total and the old pointwise Čech total are related by actual
filtered cochain maps and filtered homotopies. No equality of resolutions or filtrations is
asserted. In particular, this does not change the strict equality in the old `IsCech` API. -/
def coefficientFilteredComparison (F : X.Modules) :
    HomotopyEquiv ((coefficientFilteredFunctor U cover).obj F)
      (cechFilteredComplex U cover F) :=
  integerCechFilteredHomotopyEquiv U cover (coefficientResolutionHomotopyEquiv F)

/-- The same coefficient square commutes up to a Čech filtration-preserving total homotopy. -/
def coefficientFilteredComparisonNaturality {F G : X.Modules} (f : F ⟶ G) :
    Homotopy ((coefficientFilteredFunctor U cover).map f ≫
        (coefficientFilteredComparison U cover G).hom)
      ((coefficientFilteredComparison U cover F).hom ≫
        (integerCechFilteredFunctor U cover).map
          (CategoryTheory.InjectiveResolution.desc f
            (@injectiveResolution X.Modules _ _ G ((Modules.hasInjectiveResolutions X).out G))
            (@injectiveResolution X.Modules _ _ F ((Modules.hasInjectiveResolutions X).out F)))) :=
  (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_comp _ _).symm).trans
    ((integerCechFilteredHomotopy U cover (coefficientResolutionComparisonHomotopy f)).trans
      (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_comp _ _)))

/-- The forward/reverse composite satisfies the actual filtered homotopy formula. -/
theorem coefficientFilteredComparison_hom_inv_homotopy (F : X.Modules) (n : ℤ) :
    ((coefficientFilteredComparison U cover F).hom ≫
        (coefficientFilteredComparison U cover F).inv).f n =
      dNext n (coefficientFilteredComparison U cover F).homotopyHomInvId.hom +
        prevD n (coefficientFilteredComparison U cover F).homotopyHomInvId.hom +
          𝟙 (((coefficientFilteredFunctor U cover).obj F).X n) :=
  (coefficientFilteredComparison U cover F).homotopyHomInvId.comm n

/-- The reverse/forward composite satisfies the old-total filtered homotopy formula. -/
theorem coefficientFilteredComparison_inv_hom_homotopy (F : X.Modules) (n : ℤ) :
    ((coefficientFilteredComparison U cover F).inv ≫
        (coefficientFilteredComparison U cover F).hom).f n =
      dNext n (coefficientFilteredComparison U cover F).homotopyInvHomId.hom +
        prevD n (coefficientFilteredComparison U cover F).homotopyInvHomId.hom +
          𝟙 ((cechFilteredComplex U cover F).X n) :=
  (coefficientFilteredComparison U cover F).homotopyInvHomId.comm n

/-- The underlying total-complex comparison, retaining the same forward and reverse maps. -/
def coefficientTotalComparison (F : X.Modules) :
    HomotopyEquiv ((coefficientFilteredFunctor U cover).obj F).underlying
      (cechFilteredComplex U cover F).underlying :=
  DecreasingFilteredObject.forget.mapHomotopyEquiv (coefficientFilteredComparison U cover F)

/-- On every total degree the forward map is the total of the actual resolution comparison. -/
@[simp]
theorem coefficientFilteredComparison_hom_f_hom (F : X.Modules) (n : ℤ) :
    (((coefficientFilteredComparison U cover F).hom).f n).hom =
      (HomologicalComplex₂.total.map ((integerCechBicomplexFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).hom) (up ℤ)).f n := rfl

/-- The reverse map likewise comes from the actual reverse cochain comparison. -/
@[simp]
theorem coefficientFilteredComparison_inv_f_hom (F : X.Modules) (n : ℤ) :
    (((coefficientFilteredComparison U cover F).inv).f n).hom =
      (HomologicalComplex₂.total.map ((integerCechBicomplexFunctor U cover).map
        (coefficientResolutionHomotopyEquiv F).inv) (up ℤ)).f n := rfl

/-- Apply the same filtered Čech total functor to the strict resolution augmentation.
The source is the total of the resolution-degree-zero Čech complex; its `(0,p)` summand
formula is the β augmentation of `Comparison`, after the two extensions by zero. -/
abbrev coefficientFilteredAugmentation (F : X.Modules) :=
  (integerCechFilteredFunctor U cover).map (coefficientResolution F).ι

/-- The old augmentation, with exactly the same source filtered complex. -/
abbrev cechFilteredAugmentation (F : X.Modules) :=
  (integerCechFilteredFunctor U cover).map
    (@injectiveResolution X.Modules _ _ F
      ((Modules.hasInjectiveResolutions X).out F)).ι

/-- The forward filtered comparison commutes with β already before localization. -/
@[reassoc]
theorem coefficientFilteredComparison_hom_augmentation (F : X.Modules) :
    coefficientFilteredAugmentation U cover F ≫
        (coefficientFilteredComparison U cover F).hom =
      cechFilteredAugmentation U cover F := by
  change (integerCechFilteredFunctor U cover).map _ ≫
    (integerCechFilteredFunctor U cover).map _ = _
  rw [← Functor.map_comp, coefficientResolutionHomotopyEquiv_hom_augmentation]

/-- The reverse filtered comparison commutes with β as well. -/
@[reassoc]
theorem coefficientFilteredComparison_inv_augmentation (F : X.Modules) :
    cechFilteredAugmentation U cover F ≫
        (coefficientFilteredComparison U cover F).inv =
      coefficientFilteredAugmentation U cover F := by
  change (integerCechFilteredFunctor U cover).map _ ≫
    (integerCechFilteredFunctor U cover).map _ = _
  rw [← Functor.map_comp, coefficientResolutionHomotopyEquiv_inv_augmentation]

/-- The augmentation of strict coefficient totals is natural on the coefficient category. -/
@[reassoc]
theorem coefficientFilteredAugmentation_naturality {F G : X.Modules} (f : F ⟶ G) :
    (integerCechFilteredFunctor U cover).map ((CochainComplex.single₀ X.Modules).map f) ≫
        coefficientFilteredAugmentation U cover G =
      coefficientFilteredAugmentation U cover F ≫ (coefficientFilteredFunctor U cover).map f := by
  change (integerCechFilteredFunctor U cover).map _ ≫
    (integerCechFilteredFunctor U cover).map _ =
      (integerCechFilteredFunctor U cover).map _ ≫ (integerCechFilteredFunctor U cover).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((integerCechFilteredFunctor U cover).map)
    (FunctorialResolution.augmentation_naturality f)

/-- The bicomplex used by the coefficient functor vanishes whenever either degree is negative. -/
theorem coefficientBicomplex_isZero (F : X.Modules) (q p : ℤ)
    (h : q < 0 ∨ p < 0) :
    IsZero ((((integerCechBicomplexFunctor U cover).obj
      (coefficientResolutionFunctor.obj F)).X q).X p) := by
  let I := coefficientResolutionFunctor.obj F
  let K := (((complex U cover ⋙ embeddingUpNat.extendFunctor
    (ModuleCat (sectionsRingOnOpen X U))).mapHomologicalComplex (up ℕ)).obj I)
  change IsZero (((K.extend embeddingUpNat).X q).X p)
  rcases h with hq | hp
  · exact (HomologicalComplex.eval _ (up ℤ) p).map_isZero
      (K.isZero_extend_X embeddingUpNat q (by intro n hn; change (n : ℤ) = q at hn; omega))
  · by_cases hq : q < 0
    · exact (HomologicalComplex.eval _ (up ℤ) p).map_isZero
        (K.isZero_extend_X embeddingUpNat q (by intro n hn; change (n : ℤ) = q at hn; omega))
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
      exact (((complex U cover).obj (I.X n)).isZero_extend_X
        embeddingUpNat p (by intro m hm; change (m : ℤ) = p at hm; omega)).of_iso
          ((HomologicalComplex.eval _ (up ℤ) p).mapIso
            (K.extendXIso embeddingUpNat (i := n) rfl))

/-- The functorial coefficient bicomplex has finite support in each total degree. -/
theorem coefficientBicomplex_finiteSupport (F : X.Modules) :
    HomologicalComplex₂.AntidiagonalSupport.Finite
      ((integerCechBicomplexFunctor U cover).obj (coefficientResolutionFunctor.obj F)) := by
  intro n
  apply (Set.finite_Icc (0 : ℤ) n).subset
  intro q hq
  change ¬ IsZero ((((integerCechBicomplexFunctor U cover).obj
    (coefficientResolutionFunctor.obj F)).X q).X (n - q)) at hq
  by_contra h
  exact hq (coefficientBicomplex_isZero U cover F q (n - q) (by
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    omega))

/-- The actual functorial coefficient totals have finite term filtrations. -/
theorem coefficientFilteredFunctor_hasFiniteFiltrations (F : X.Modules) :
    ((coefficientFilteredFunctor U cover).obj F).HasFiniteFiltrations :=
  HomologicalComplex₂.AntidiagonalSupport.Finite.Second.hasFiniteFiltrations
    (coefficientBicomplex_finiteSupport U cover F)

/-- Every associated spectral sequence of the functorial coefficient total has first-quadrant
support. This is a consequence of the actual bicomplex, including on page zero. -/
theorem coefficientFilteredFunctor_firstQuadrant (F : X.Modules)
    (E : CohomologicalSpectralSequence (ModuleCat (sectionsRingOnOpen X U)) 0)
    (hE : FilteredComplex.IsAssociated ((coefficientFilteredFunctor U cover).obj F) E)
    (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero ((E.page r).X (p, q)) := by
  obtain ⟨A⟩ := hE
  apply CohomologicalSpectralSequence.Page.isZero_of_initial E (r := (r : ℤ)) _ (by omega)
  let K := (integerCechBicomplexFunctor U cover).obj (coefficientResolutionFunctor.obj F)
  let B := HomologicalComplex₂.Second.GradedPiece.comparisons K p
  exact (coefficientBicomplex_isZero U cover F q p (h.elim Or.inr Or.inl)).of_iso
    ((HomologicalComplex.eval _ (up ℤ) q).mapIso (A.toComparison.columnIso p) ≪≫
      HomologicalComplex₂.Second.GradedPiece.componentIsoOf K p q (B.h_zero q) (B.component q))

/-- Extension-by-zero identifications on the actual strict coefficient bicomplex. -/
def coefficientBicomplexXIso (F : X.Modules) (q p : ℕ) :
    ((((integerCechBicomplexFunctor U cover).obj
      (coefficientResolutionFunctor.obj F)).X (q : ℤ)).X (p : ℤ)) ≅
      ((complex U cover).obj ((coefficientResolution F).cocomplex.X q)).X p :=
  (HomologicalComplex.eval _ (up ℤ) (p : ℤ)).mapIso
    ((((complex U cover ⋙ embeddingUpNat.extendFunctor
      (ModuleCat (sectionsRingOnOpen X U))).mapHomologicalComplex (up ℕ)).obj
        (coefficientResolution F).cocomplex).extendXIso embeddingUpNat (i := q) rfl) ≪≫
    ((complex U cover).obj ((coefficientResolution F).cocomplex.X q)).extendXIso
      embeddingUpNat (i := p) rfl

end AlgebraicGeometry.RingedSpace.ModuleCech
