module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat.Homology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech-to-derived-sections comparisons

A comparison is a single natural transformation in the bounded-below derived category.  Its
ordinary maps in all nonnegative degrees are obtained by applying homology.  Normalization is a
separate proposition: this prevents an arbitrary derived morphism from being mistaken for the
comparison constructed from an injective resolution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

-- Use the proved large-site resolution certificate, rather than the fallback route through
-- functorial injective embeddings (whose naturality still has upstream proof debt).
local instance : HasInjectiveResolutions X.Modules :=
  Modules.hasInjectiveResolutions X

local instance : EnoughInjectives X.Modules :=
  SheafOfModules.LargeSite.enoughInjectives _ X.ringCatSheaf

local instance (F : X.Modules) : HasInjectiveResolution F :=
  (Modules.hasInjectiveResolutions X).out F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The standard Koszul signs for nonnegative cochain complexes. Mathlib supplies the
integer cochain and natural chain versions; the first-quadrant construction uses this version. -/
instance natCochainTensorSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun n : ℕ ↦ (-1 : ℤˣ) ^ n) (pow_add (-1 : ℤˣ))
  rel_add p q r (h : p + 1 = q) := by change p + r + 1 = q + r; omega
  add_rel p q r (h : p + 1 = q) := by change r + p + 1 = r + q; omega
  ε'_succ := by
    rintro p q (h : p + 1 = q)
    subst q
    change (-1 : ℤˣ) ^ (p + 1) = -(-1 : ℤˣ) ^ p
    rw [pow_add, pow_one, mul_neg, mul_one]

/-- The Čech bicomplex of the chosen injective resolution. The outer index is the resolution
degree `q`, the inner index is the Čech degree `p`; its term is `Čᵖ(U, Iᵠ)`. -/
noncomputable abbrev cechBicomplex (F : X.Modules) :
    HomologicalComplex₂ (ModuleCat (sectionsRingOnOpen X U))
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((complex U cover).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex

/-- The actual first-quadrant total complex, with Mathlib's total differential. -/
noncomputable abbrev cechTotal (F : X.Modules) :
    CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℕ :=
  (cechBicomplex U cover F).total (ComplexShape.up ℕ)

/-- The complex `Γ(U, I•)` for the same chosen injective resolution. -/
noncomputable abbrev resolutionSections (F : X.Modules) :
    CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℕ :=
  ((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex

/-- The degreewise map β is induced by `F → I⁰` and inclusion of the `(0,n)` summand. -/
noncomputable def cechToTotal_f (F : X.Modules) (n : ℕ) :
    ((complex U cover).obj F).X n ⟶ (cechTotal U cover F).X n :=
  ((complex U cover).map ((injectiveResolution F).ι.f 0)).f n ≫
    (cechBicomplex U cover F).ιTotal (ComplexShape.up ℕ) 0 n n (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differential compatibility for the specified map β. -/
theorem cechToTotal_f_comm (F : X.Modules) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel i j) :
    cechToTotal_f U cover F i ≫ (cechTotal U cover F).d i j =
      ((complex U cover).obj F).d i j ≫ cechToTotal_f U cover F j := by
  obtain rfl : j = i + 1 := h.symm
  have hz : ((complex U cover).map ((injectiveResolution F).ι.f 0)).f i ≫
      ((complex U cover).map ((injectiveResolution F).cocomplex.d 0 1)).f i = 0 := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp,
      (injectiveResolution F).ι_f_zero_comp_complex_d, Functor.map_zero]
    rfl
  dsimp only [cechToTotal_f, cechTotal]
  simp only [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.up ℕ).Rel 0 1) i (i + 1)
      (by simp [Nat.add_comm]),
    HomologicalComplex₂.d₂_eq _ _ 0 (by simp : (ComplexShape.up ℕ).Rel i (i + 1)) (i + 1)
      (by simp)]
  change _ ≫ ((1 : ℤˣ) • _) + _ ≫ ((1 : ℤˣ) • _) = _
  simp only [one_smul, ← Category.assoc]
  change (_ ≫ ((complex U cover).map ((injectiveResolution F).cocomplex.d 0 1)).f i) ≫ _ +
    (_ ≫ ((complex U cover).obj ((injectiveResolution F).cocomplex.X 0)).d i (i + 1)) ≫ _ = _
  rw [hz, zero_comp, zero_add, HomologicalComplex.Hom.comm]
  rfl

/-- The map β in the proof of Tag 01EQ, constructed from the resolution augmentation. -/
noncomputable def cechToTotal (F : X.Modules) :
    (complex U cover).obj F ⟶ cechTotal U cover F where
  f := cechToTotal_f U cover F
  comm' := cechToTotal_f_comm U cover F

/-- The degreewise map α is the sections-to-Čech augmentation into the `(n,0)` summand. -/
noncomputable def sectionsToTotal_f (F : X.Modules) (n : ℕ) :
    (resolutionSections U F).X n ⟶ (cechTotal U cover F).X n :=
  sectionsToCechZero U cover ((injectiveResolution F).cocomplex.X n) ≫
    (cechBicomplex U cover F).ιTotal (ComplexShape.up ℕ) n 0 n (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differential compatibility for the specified map α. -/
theorem sectionsToTotal_f_comm (F : X.Modules) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel i j) :
    sectionsToTotal_f U cover F i ≫ (cechTotal U cover F).d i j =
      (resolutionSections U F).d i j ≫ sectionsToTotal_f U cover F j := by
  obtain rfl : j = i + 1 := h.symm
  dsimp only [sectionsToTotal_f, cechTotal]
  simp only [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.up ℕ).Rel i (i + 1)) 0
      (i + 1) (by simp),
    HomologicalComplex₂.d₂_eq _ _ i (by simp : (ComplexShape.up ℕ).Rel 0 1)
      (i + 1) (by simp)]
  change _ ≫ ((1 : ℤˣ) • _) + _ ≫ (_ • _) = _
  simp only [one_smul, Linear.comp_units_smul, ← Category.assoc]
  change (_ ≫ ((complex U cover).map ((injectiveResolution F).cocomplex.d i (i + 1))).f 0) ≫ _ +
    _ • ((sectionsToCechZero U cover ((injectiveResolution F).cocomplex.X i) ≫
      ((complex U cover).obj ((injectiveResolution F).cocomplex.X i)).d 0 1) ≫ _) = _
  rw [sectionsToCechZero_comp_d, zero_comp, smul_zero, add_zero]
  exact congrArg (fun f ↦ f ≫ (cechBicomplex U cover F).ιTotal
    (ComplexShape.up ℕ) (i + 1) 0 (i + 1) (by simp))
    (sectionsToCechZero_naturality U cover ((injectiveResolution F).cocomplex.d i (i + 1))).symm

/-- The map α in the proof of Tag 01EQ. No inverse or comparison choice enters its construction. -/
noncomputable def sectionsToTotal (F : X.Modules) :
    resolutionSections U F ⟶ cechTotal U cover F where
  f := sectionsToTotal_f U cover F
  comm' := sectionsToTotal_f_comm U cover F

/-- Čech cochains of an arbitrary nonnegative coefficient complex. -/
abbrev resolutionCechBicomplex (I : CochainComplex X.Modules ℕ) :
    HomologicalComplex₂ (ModuleCat (sectionsRingOnOpen X U))
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((complex U cover).mapHomologicalComplex (ComplexShape.up ℕ)).obj I

/-- The nonnegative Čech total is functorial in actual coefficient-complex maps. -/
abbrev resolutionCechTotalFunctor :
    CochainComplex X.Modules ℕ ⥤ CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℕ :=
  (complex U cover).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex₂.totalFunctor _ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)

/-- The degreewise map β is induced by `F → I⁰` and inclusion of the `(0,n)` summand. -/
noncomputable def cechToResolutionTotal_f {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) (n : ℕ) :
    ((complex U cover).obj F).X n ⟶ ((resolutionCechTotalFunctor U cover).obj R.cocomplex).X n :=
  ((complex U cover).map (R.ι.f 0)).f n ≫
    (resolutionCechBicomplex U cover R.cocomplex).ιTotal (ComplexShape.up ℕ) 0 n n (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differential compatibility for the specified map β. -/
theorem cechToResolutionTotal_f_comm {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel i j) :
    cechToResolutionTotal_f U cover R i ≫ ((resolutionCechTotalFunctor U cover).obj R.cocomplex).d i j =
      ((complex U cover).obj F).d i j ≫ cechToResolutionTotal_f U cover R j := by
  obtain rfl : j = i + 1 := h.symm
  have hz : ((complex U cover).map (R.ι.f 0)).f i ≫
      ((complex U cover).map (R.cocomplex.d 0 1)).f i = 0 := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp,
      R.ι_f_zero_comp_complex_d, Functor.map_zero]
    rfl
  change _ ≫ ((resolutionCechBicomplex U cover R.cocomplex).total (ComplexShape.up ℕ)).d i (i + 1) = _
  dsimp only [cechToResolutionTotal_f]
  simp only [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.up ℕ).Rel 0 1) i (i + 1)
      (by simp [Nat.add_comm]),
    HomologicalComplex₂.d₂_eq _ _ 0 (by simp : (ComplexShape.up ℕ).Rel i (i + 1)) (i + 1)
      (by simp)]
  change _ ≫ ((1 : ℤˣ) • _) + _ ≫ ((1 : ℤˣ) • _) = _
  simp only [one_smul, ← Category.assoc]
  change (_ ≫ ((complex U cover).map (R.cocomplex.d 0 1)).f i) ≫ _ +
    (_ ≫ ((complex U cover).obj (R.cocomplex.X 0)).d i (i + 1)) ≫ _ = _
  rw [hz, zero_comp, zero_add, HomologicalComplex.Hom.comm]
  rfl

/-- The map β in the proof of Tag 01EQ, constructed from the resolution augmentation. -/
noncomputable def cechToResolutionTotal {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) :
    (complex U cover).obj F ⟶ (resolutionCechTotalFunctor U cover).obj R.cocomplex where
  f := cechToResolutionTotal_f U cover R
  comm' := cechToResolutionTotal_f_comm U cover R

/-- The degreewise map α is the sections-to-Čech augmentation into the `(n,0)` summand. -/
noncomputable def sectionsToResolutionTotal_f {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) (n : ℕ) :
    (((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).X n ⟶ ((resolutionCechTotalFunctor U cover).obj R.cocomplex).X n :=
  sectionsToCechZero U cover (R.cocomplex.X n) ≫
    (resolutionCechBicomplex U cover R.cocomplex).ιTotal (ComplexShape.up ℕ) n 0 n (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differential compatibility for the specified map α. -/
theorem sectionsToResolutionTotal_f_comm {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel i j) :
    sectionsToResolutionTotal_f U cover R i ≫ ((resolutionCechTotalFunctor U cover).obj R.cocomplex).d i j =
      (((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).d i j ≫ sectionsToResolutionTotal_f U cover R j := by
  obtain rfl : j = i + 1 := h.symm
  change _ ≫ ((resolutionCechBicomplex U cover R.cocomplex).total (ComplexShape.up ℕ)).d i (i + 1) = _
  dsimp only [sectionsToResolutionTotal_f]
  simp only [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.up ℕ).Rel i (i + 1)) 0
      (i + 1) (by simp),
    HomologicalComplex₂.d₂_eq _ _ i (by simp : (ComplexShape.up ℕ).Rel 0 1)
      (i + 1) (by simp)]
  change _ ≫ ((1 : ℤˣ) • _) + _ ≫ (_ • _) = _
  simp only [one_smul, Linear.comp_units_smul, ← Category.assoc]
  change (_ ≫ ((complex U cover).map (R.cocomplex.d i (i + 1))).f 0) ≫ _ +
    _ • ((sectionsToCechZero U cover (R.cocomplex.X i) ≫
      ((complex U cover).obj (R.cocomplex.X i)).d 0 1) ≫ _) = _
  rw [sectionsToCechZero_comp_d, zero_comp, smul_zero, add_zero]
  exact congrArg (fun f ↦ f ≫ (resolutionCechBicomplex U cover R.cocomplex).ιTotal
    (ComplexShape.up ℕ) (i + 1) 0 (i + 1) (by simp))
    (sectionsToCechZero_naturality U cover (R.cocomplex.d i (i + 1))).symm

/-- The map α in the proof of Tag 01EQ. No inverse or comparison choice enters its construction. -/
noncomputable def sectionsToResolutionTotal {F : X.Modules} (R : CategoryTheory.InjectiveResolution F) :
    ((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        R.cocomplex ⟶ (resolutionCechTotalFunctor U cover).obj R.cocomplex where
  f := sectionsToResolutionTotal_f U cover R
  comm' := sectionsToResolutionTotal_f_comm U cover R

set_option backward.isDefEq.respectTransparency false in
/-- β is compatible with an actual augmentation-preserving resolution map. -/
@[reassoc]
theorem cechToResolutionTotal_naturality {F : X.Modules}
    (R S : CategoryTheory.InjectiveResolution F) (f : R.cocomplex ⟶ S.cocomplex)
    (hf : R.ι ≫ f = S.ι) :
    cechToResolutionTotal U cover R ≫ (resolutionCechTotalFunctor U cover).map f =
      cechToResolutionTotal U cover S := by
  apply HomologicalComplex.Hom.ext
  funext n
  have hzero := congrArg (fun a ↦ a.f 0) hf
  simp only [HomologicalComplex.comp_f] at hzero
  simp only [HomologicalComplex.comp_f, cechToResolutionTotal, cechToResolutionTotal_f,
    Functor.comp_map, HomologicalComplex₂.totalFunctor, Category.assoc,
    HomologicalComplex₂.ιTotal_map]
  change ((complex U cover).map (R.ι.f 0)).f n ≫
      ((complex U cover).map (f.f 0)).f n ≫ _ =
    ((complex U cover).map (S.ι.f 0)).f n ≫ _
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, hzero]

set_option backward.isDefEq.respectTransparency false in
/-- α is compatible with an actual map of resolutions, with the sections map on its source. -/
@[reassoc]
theorem sectionsToResolutionTotal_naturality {F G : X.Modules}
    (R : CategoryTheory.InjectiveResolution F) (S : CategoryTheory.InjectiveResolution G)
    (f : R.cocomplex ⟶ S.cocomplex) :
    ((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).map f ≫
        sectionsToResolutionTotal U cover S =
      sectionsToResolutionTotal U cover R ≫ (resolutionCechTotalFunctor U cover).map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f, sectionsToResolutionTotal, sectionsToResolutionTotal_f,
    Functor.comp_map, HomologicalComplex₂.totalFunctor, Category.assoc,
    HomologicalComplex₂.ιTotal_map]
  change (moduleSectionsEvaluationFunctor X U).map (f.f n) ≫
      sectionsToCechZero U cover (S.cocomplex.X n) ≫ _ =
    sectionsToCechZero U cover (R.cocomplex.X n) ≫
      ((complex U cover).map (f.f n)).f 0 ≫ _
  rw [← Category.assoc, sectionsToCechZero_naturality, Category.assoc]

/-- The generalized β specializes to the map already used by `Comparison`. -/
@[simp]
theorem cechToResolutionTotal_chosen (F : X.Modules) :
    cechToResolutionTotal U cover (injectiveResolution F) = cechToTotal U cover F := rfl

/-- The generalized α specializes to the map already used by `Comparison`. -/
@[simp]
theorem sectionsToResolutionTotal_chosen (F : X.Modules) :
    sectionsToResolutionTotal U cover (injectiveResolution F) = sectionsToTotal U cover F := rfl

/-- Tag 01EP makes each augmented Čech row an injective-coefficient resolution, so α is a
quasi-isomorphism. The covering hypothesis is essential, including for the empty family. -/
@[stacks 01EP "injective Čech rows give the sections-to-total quasi-isomorphism"]
theorem sectionsToTotal_quasiIso
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) : QuasiIso (sectionsToTotal U cover F) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Applying sections to the augmentation of the chosen injective resolution. -/
noncomputable def resolutionSectionsAugmentation (F : X.Modules) :
    (CochainComplex.single₀ (ModuleCat (sectionsRingOnOpen X U))).obj
      ((moduleSectionsEvaluationFunctor X U).obj F) ⟶ resolutionSections U F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(moduleSectionsEvaluationFunctor X U).map ((injectiveResolution F).ι.f 0), by
      change (moduleSectionsEvaluationFunctor X U).map _ ≫
        (moduleSectionsEvaluationFunctor X U).map _ = 0
      rw [← Functor.map_comp, (injectiveResolution F).ι_f_zero_comp_complex_d,
        Functor.map_zero]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two augmentations agree already as maps of complexes from sections in degree zero. -/
theorem cechToTotal_augmentation (F : X.Modules) :
    sectionsToCech U cover F ≫ cechToTotal U cover F =
      resolutionSectionsAugmentation U F ≫ sectionsToTotal U cover F := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, sectionsToCech, resolutionSectionsAugmentation,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫
      (cechBicomplex U cover F).ιTotal (ComplexShape.up ℕ) 0 0 0 (by simp))
      (sectionsToCechZero_naturality U cover ((injectiveResolution F).ι.f 0)).symm).trans
        (Category.assoc _ _ _))

/-- The degree-zero compatibility of α and β, expressed on ordinary homology rather than as
mere invertibility of an unspecified comparison. -/
theorem cechToTotal_homology_zero (F : X.Modules) :
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) 0).map
        (sectionsToCech U cover F ≫ cechToTotal U cover F) =
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) 0).map
        (resolutionSectionsAugmentation U F ≫ sectionsToTotal U cover F) :=
  congrArg _ (cechToTotal_augmentation U cover F)

/-- Component of the explicit comparison between the two index conventions for Γ(U,I•). -/
noncomputable def resolutionSectionsXIso (F : X.Modules) (n : ℤ) :
    (((CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).obj
      (resolutionSections U F)).obj.X n) ≅
    (((moduleSectionsEvaluationFunctor X U).mapCochainComplexPlus.obj
      (Functor.RightDerived.Bounded.degree.resolutionPlus F).obj).obj.X n) :=
  match n with
  | .ofNat k =>
    (resolutionSections U F).extendXIso ComplexShape.embeddingUpNat rfl ≪≫
      ((moduleSectionsEvaluationFunctor X U).mapIso
        ((injectiveResolution F).cochainComplexXIso k k rfl)).symm
  | .negSucc k =>
    IsZero.iso
      (CochainComplex.isZero_of_isStrictlyGE
        ((resolutionSections U F).extend ComplexShape.embeddingUpNat) 0 _ (by omega))
      ((moduleSectionsEvaluationFunctor X U).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE
          (injectiveResolution F).cochainComplex 0 _ (by omega)))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit index comparison commutes with the differentials. -/
theorem resolutionSectionsXIso_comm (F : X.Modules) (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    (resolutionSectionsXIso U F i).hom ≫
        ((moduleSectionsEvaluationFunctor X U).mapCochainComplexPlus.obj
          (Functor.RightDerived.Bounded.degree.resolutionPlus F).obj).obj.d i j =
      (((CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).obj
          (resolutionSections U F)).obj.d i j) ≫ (resolutionSectionsXIso U F j).hom := by
  obtain rfl : j = i + 1 := h.symm
  cases i with
  | ofNat n =>
    change (resolutionSectionsXIso U F (n : ℤ)).hom ≫ _ = _ ≫ (resolutionSectionsXIso U F ((n + 1 : ℕ) : ℤ)).hom
    change ((resolutionSections U F).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom ≫
      (moduleSectionsEvaluationFunctor X U).map
        ((injectiveResolution F).cochainComplexXIso (n : ℤ) n rfl).inv ≫
      (moduleSectionsEvaluationFunctor X U).map
        ((injectiveResolution F).cochainComplex.d (n : ℤ) ((n + 1 : ℕ) : ℤ)) =
      ((resolutionSections U F).extend ComplexShape.embeddingUpNat).d
        (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
      ((resolutionSections U F).extendXIso ComplexShape.embeddingUpNat (i := n + 1) rfl).hom ≫
      (moduleSectionsEvaluationFunctor X U).map
        ((injectiveResolution F).cochainComplexXIso ((n + 1 : ℕ) : ℤ) (n + 1) rfl).inv
    rw [(resolutionSections U F).extend_d_eq ComplexShape.embeddingUpNat (i := n) (j := n + 1)
      (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) rfl rfl]
    rw [(injectiveResolution F).cochainComplex_d _ _ n (n + 1) rfl rfl]
    simp [Functor.map_comp, Category.assoc]
  | negSucc n =>
    exact (CochainComplex.isZero_of_isStrictlyGE
      ((resolutionSections U F).extend ComplexShape.embeddingUpNat) 0 _ (by omega)).eq_of_src _ _

/-- Extension by zero commutes with taking sections of the chosen injective resolution. -/
noncomputable def resolutionSectionsIso (F : X.Modules) :
    (CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).obj
      (resolutionSections U F) ≅
    (moduleSectionsEvaluationFunctor X U).mapCochainComplexPlus.obj
      (Functor.RightDerived.Bounded.degree.resolutionPlus F).obj :=
  (CochainComplex.plus (ModuleCat (sectionsRingOnOpen X U))).isoMk
    (HomologicalComplex.Hom.isoOfComponents (resolutionSectionsXIso U F)
      (resolutionSectionsXIso_comm U F))

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived unit at the chosen injective resolution is invertible. The pointwise
computation argument is kept in this proposition; data below invert only this specified map. -/
theorem resolutionDerivedUnit_isIso (F : X.Modules) :
    IsIso ((Functor.RightDerived.Bounded.unit (moduleSectionsEvaluationFunctor X U)).app
      ((HomotopyCategory.Plus.quotient X.Modules).obj
        (Functor.RightDerived.Bounded.degree.resolutionPlus F).obj)) := by
  let J := (HomotopyCategory.Plus.quotient X.Modules).obj
    (Functor.RightDerived.Bounded.degree.resolutionPlus F).obj
  letI (n : ℤ) : Injective (J.obj.as.X n) := by
    dsimp [J, Functor.RightDerived.Bounded.degree.resolutionPlus]
    infer_instance
  change IsIso ((Functor.RightDerived.Bounded.unit (moduleSectionsEvaluationFunctor X U)).app J)
  dsimp only [Functor.RightDerived.Bounded.unit, Functor.RightDerived.Bounded.functor]
  infer_instance

/-- The bounded-below derived section value is computed by the sections of the same chosen
injective resolution. This uses the canonical derived unit at a computing injective complex
and the localized resolution augmentation, not an isomorphism chosen from `IsIsomorphic`. -/
noncomputable def derivedTargetResolutionIso (F : X.Modules) :
    (derivedTarget U).obj F ≅
      DerivedCategory.Plus.Q.obj
        ((CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).obj
          (resolutionSections U F)) := by
  let G := moduleSectionsEvaluationFunctor X U
  let I := Functor.RightDerived.Bounded.degree.resolutionPlus F
  let Y := (HomotopyCategory.Plus.quotient X.Modules).obj I.obj
  let S := HomotopyCategory.Plus.quasiIso X.Modules
  let Q : HomotopyCategory.Plus X.Modules ⥤ DerivedCategory.Plus X.Modules :=
    DerivedCategory.Plus.Qh
  let R := Functor.RightDerived.Bounded.functor G
  let r : (HomotopyCategory.Plus.singleFunctor X.Modules 0).obj F ⟶ Y :=
    ObjectProperty.homMk ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
      (injectiveResolution F).ι')
  have hr : S r := by
    change HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
        (injectiveResolution F).ι')
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  let e := @asIso _ _ _ _ ((Functor.RightDerived.Bounded.unit G).app Y)
    (resolutionDerivedUnit_isIso U F)
  exact
    (R.mapIso ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso X.Modules 0).app F)).symm ≪≫
      R.mapIso (Localization.isoOfHom Q S r hr) ≪≫
      e.symm ≪≫
      (DerivedCategory.Plus.Qh.mapIso ((Functor.Homotopy.Plus.quotientIso G).app I.obj)).symm ≪≫
      (DerivedCategory.Plus.Q.mapIso (resolutionSectionsIso U F)).symm

/-- The resolution computation respects the canonical degree-zero derived unit. Together with
`cechToTotal_homology_zero`, this fixes the H⁰ compatibility with sections. -/
theorem derivedTargetResolutionIso_homology_zero (F : X.Modules) :
    (Functor.RightDerived.Bounded.zero (moduleSectionsEvaluationFunctor X U)).app F ≫
      (DerivedCategory.Plus.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) 0).map
        (derivedTargetResolutionIso U F).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
        ((moduleSectionsEvaluationFunctor X U).obj F)).inv ≫
        (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) 0).map
          (resolutionSectionsAugmentation U F) ≫
        (CochainComplex.Plus.extendNatDerivedHomologyIsoApp _
          (resolutionSections U F) 0).inv := sorry

/-- The specified map α after extension by zero and localization. No inverse is chosen. -/
noncomputable abbrev sectionsToTotalDerived (F : X.Modules) :=
  DerivedCategory.Plus.Q.map
    ((CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).map
      (sectionsToTotal U cover F))

/-- The specified map β after extension by zero and localization. -/
noncomputable abbrev cechToTotalDerived (F : X.Modules) :=
  DerivedCategory.Plus.Q.map
    ((CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U))).map
      (cechToTotal U cover F))

/-- In nonnegative degree, homology of the derived Cech source canonically recovers ordinary
module-valued Cech cohomology. -/
@[stacks 01EQ "homology of the derived module Cech source"]
noncomputable def derivedSourceHomologyIso (p : ℕ) :
    derivedSource U cover ⋙
        DerivedCategory.Plus.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X U)) (p : ℤ) ≅
      cohomologyFunctor U cover p :=
  Functor.isoWhiskerLeft (complex U cover)
    (CochainComplex.Plus.extendNatDerivedHomologyIso
      (ModuleCat (sectionsRingOnOpen X U)) p)

/-- A coefficient-natural morphism from the Cech complex to bounded-below derived sections. -/
@[stacks 01EQ "derived module Cech comparison datum"]
abbrev Comparison := derivedSource U cover ⟶ derivedTarget U

/-- A degree-`p` Cech-to-derived-cohomology comparison natural in the module sheaf. -/
@[stacks 01EQ "degreewise module Cech comparison datum"]
abbrev DegreeComparison (p : ℕ) :=
  cohomologyFunctor U cover p ⟶ derivedCohomologyFunctor U (p : ℤ)

namespace Comparison

/-- Applying degree-`p` homology to a derived comparison gives a natural transformation of
module-sheaf coefficient functors. -/
@[stacks 01EQ "homology of a derived Cech comparison"]
noncomputable def homology (comparison : Comparison U cover) (p : ℤ) :
    derivedSource U cover ⋙
        DerivedCategory.Plus.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X U)) p ⟶
      derivedTarget U ⋙
        DerivedCategory.Plus.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X U)) p :=
  Functor.whiskerRight comparison
    (DerivedCategory.Plus.homologyFunctor
      (ModuleCat (sectionsRingOnOpen X U)) p)

/-- The degree-`p` comparison obtained by applying homology to one fixed derived comparison. -/
@[stacks 01EQ "degreewise module Cech comparison"]
noncomputable def degree
    (comparison : Comparison U cover) (p : ℕ) : DegreeComparison U cover p :=
  (derivedSourceHomologyIso U cover p).inv ≫
    Comparison.homology U cover comparison (p : ℤ)

/-- The component of a fixed comparison at a module sheaf in degree `p`. -/
@[stacks 01EQ "degreewise Cech comparison component"]
abbrev app
    (comparison : Comparison U cover) (F : X.Modules) (p : ℕ) :
    cohomology U cover F p ⟶ (derivedCohomologyFunctor U (p : ℤ)).obj F :=
  (Comparison.degree U cover comparison p).app F

/-- A comparison is invertible at a coefficient sheaf when all its nonnegative-degree
projections at that sheaf are invertible. -/
@[stacks 01EQ "invertibility of a derived module Cech comparison"]
def IsIsoAt (comparison : Comparison U cover) (F : X.Modules) : Prop :=
  ∀ p : ℕ, IsIso (Comparison.app U cover comparison F p)

/-- The component isomorphism supplied by an objectwise invertibility certificate.  The
certificate is consumed explicitly, so downstream statements do not need a proof-local instance
in order to use the inverse. -/
@[stacks 01EQ "objectwise Cech comparison isomorphism"]
noncomputable def IsIsoAt.appIso
    {comparison : Comparison U cover} {F : X.Modules}
    (h : Comparison.IsIsoAt U cover comparison F) (p : ℕ) :
    cohomology U cover F p ≅ (derivedCohomologyFunctor U (p : ℤ)).obj F :=
  @asIso _ _ _ _ (Comparison.app U cover comparison F p) (h p)

/-- The ordinary cohomology target computed from the same native nonnegative injective
resolution. This factors through `derivedTargetResolutionIso`, so it does not use the separate
integer-resolution comparison (or its pointwise Kan-extension certificate). -/
noncomputable def ordinaryTargetIso (F : X.Modules) (p : ℕ) :
    (derivedCohomologyFunctor U (p : ℤ)).obj F ≅
      (moduleCohomologyAtOpenFunctor X U p).obj F :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat (sectionsRingOnOpen X U))
      (p : ℤ)).mapIso (derivedTargetResolutionIso U F) ≪≫
    CochainComplex.Plus.extendNatDerivedHomologyIsoApp
      (ModuleCat (sectionsRingOnOpen X U)) (resolutionSections U F) p ≪≫
    ((injectiveResolution F).isoRightDerivedObj (moduleSectionsEvaluationFunctor X U) p).symm

/-- The object-level `IsIsomorphic` view of an invertible Cech comparison component. -/
@[stacks 01EQ "objectwise Cech comparison isomorphic component"]
theorem IsIsoAt.isIsomorphic_app
    {comparison : Comparison U cover} {F : X.Modules}
    (h : Comparison.IsIsoAt U cover comparison F) (p : ℕ) :
    IsIsomorphic (cohomology U cover F p)
      ((derivedCohomologyFunctor U (p : ℤ)).obj F) := sorry

/-- An invertible Cech comparison component identifies Cech cohomology with the ordinary
right-derived cohomology of sections. -/
@[stacks 01EN "Cech comparison with ordinary right-derived cohomology"]
theorem IsIsoAt.isIsomorphic_rightDerived
    {comparison : Comparison U cover} {F : X.Modules}
    (h : Comparison.IsIsoAt U cover comparison F) (p : ℕ) :
    IsIsomorphic (cohomology U cover F p)
      ((moduleCohomologyAtOpenFunctor X U p).obj F) := by
  exact ⟨IsIsoAt.appIso U cover h p ≪≫ ordinaryTargetIso U F p⟩

/-- Normalization specifies the resolution roof of Tag 01EQ: after the canonical identification
of derived sections with `Γ(U,I•)`, composing the comparison with α gives β. Invertibility of
localized α makes this a characterization in every degree, excluding sign changes. The H⁰
invertibility clause retains the degree-zero computation API. This predicate supplies no chosen
inverse or comparison data from an unproved existence assertion. -/
@[stacks 01EQ "normalization of a derived module Cech comparison"]
def IsNormalized (comparison : Comparison U cover) : Prop :=
  ∀ F : X.Modules,
    IsIso (Comparison.app U cover comparison F 0) ∧
      IsIso (sectionsToTotalDerived U cover F) ∧
      CategoryTheory.NatTrans.app comparison F ≫ (derivedTargetResolutionIso U F).hom ≫
        sectionsToTotalDerived U cover F = cechToTotalDerived U cover F

/-- A normalized comparison is invertible in degree zero at every coefficient sheaf. -/
@[stacks 01EQ "normalized degree-zero Cech comparison invertibility"]
theorem IsNormalized.app_zero_isIso
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) : IsIso (Comparison.app U cover comparison F 0) := (h F).1

/-- The resolution-induced comparison is characterized by the specified α and β. -/
theorem IsNormalized.resolution
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) :
    CategoryTheory.NatTrans.app comparison F ≫ (derivedTargetResolutionIso U F).hom ≫
      sectionsToTotalDerived U cover F = cechToTotalDerived U cover F := (h F).2.2

/-- The roof denominator of a normalized comparison is invertible after localization. -/
theorem IsNormalized.sectionsToTotal_isIso
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) : IsIso (sectionsToTotalDerived U cover F) := (h F).2.1

/-- Resolution normalization determines the full coefficient-natural comparison uniquely. -/
theorem IsNormalized.eq
    {comparison₁ comparison₂ : Comparison U cover}
    (h₁ : Comparison.IsNormalized U cover comparison₁)
    (h₂ : Comparison.IsNormalized U cover comparison₂) : comparison₁ = comparison₂ := by
  apply NatTrans.ext
  funext F
  letI := (h₁ F).2.1
  apply (cancel_mono (derivedTargetResolutionIso U F).hom).1
  apply (cancel_mono (sectionsToTotalDerived U cover F)).1
  simpa only [Category.assoc] using ((h₁ F).2.2.trans (h₂ F).2.2.symm)

/-- The degree-zero isomorphism supplied by a normalized comparison.  The invertibility proof is
consumed explicitly, so callers need no proof-local `IsIso` instance. -/
@[stacks 01EQ "degree-zero normalized Cech comparison isomorphism"]
noncomputable def IsNormalized.zeroIso
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) :
    cohomology U cover F 0 ≅ (derivedCohomologyFunctor U 0).obj F :=
  @asIso _ _ _ _ (Comparison.app U cover comparison F 0) ((h F).1)

/-- The object-level `IsIsomorphic` view of a normalized degree-zero comparison. -/
@[stacks 01EQ "degree-zero normalized Cech comparison"]
theorem IsNormalized.zero_isIsomorphic
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) :
    IsIsomorphic (cohomology U cover F 0)
      ((derivedCohomologyFunctor U 0).obj F) := sorry

/-- A normalized degree-zero comparison identifies zeroth Cech cohomology with ordinary zeroth
right-derived cohomology of sections. -/
@[stacks 01EN "degree-zero Cech comparison with ordinary right-derived cohomology"]
theorem IsNormalized.zero_isIsomorphic_rightDerived
    {comparison : Comparison U cover} (h : Comparison.IsNormalized U cover comparison)
    (F : X.Modules) :
    IsIsomorphic (cohomology U cover F 0)
      ((moduleCohomologyAtOpenFunctor X U 0).obj F) := by
  exact ⟨IsNormalized.zeroIso U cover h F ≪≫ ordinaryTargetIso U F 0⟩

/-- A covering family admits the resolution-induced coefficient-natural comparison of 01EQ.
Its defining roof uses the specified augmentation maps α and β above; `IsNormalized.eq` proves
that this existential specification determines a unique comparison. The explicit `canonical`
below uses the resolution formula instead of selecting this comparison witness. -/
@[stacks 01EQ "derived module Cech comparison"]
theorem exists_normalized
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover) :
    ∃ comparison : Comparison U cover,
      Comparison.IsNormalized U cover comparison := sorry

/-- An indexed open family with supremum `U` supplies the slice-cover hypothesis automatically. -/
@[stacks 01EQ "normalized Cech comparison for an indexed open cover"]
theorem exists_normalized_of_iSup_eq
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U) :
    ∃ comparison : Comparison U (Opens.Cover.overFamily U 𝒰 h𝒰),
      Comparison.IsNormalized U (Opens.Cover.overFamily U 𝒰 h𝒰) comparison := sorry

/-- The specified localized augmentation α is invertible for an open cover. This is a
proposition about a fixed map, independent of any choice of comparison. -/
theorem sectionsToTotalDerived_isIso
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) : IsIso (sectionsToTotalDerived U cover F) := by
  letI : QuasiIso (sectionsToTotal U cover F) :=
    sectionsToTotal_quasiIso U cover hcover F
  haveI : IsIso (DerivedCategory.Plus.ι.map (sectionsToTotalDerived U cover F)) := by
    change IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (sectionsToTotal U cover F) ComplexShape.embeddingUpNat))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

/-- The canonical component of the Čech comparison: β followed by the inverse of the specified
α, then the canonical identification with derived sections. No comparison is chosen from an
existence theorem. -/
noncomputable def canonicalApp
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) : (derivedSource U cover).obj F ⟶ (derivedTarget U).obj F := by
  letI := sectionsToTotalDerived_isIso U cover hcover F
  exact cechToTotalDerived U cover F ≫ inv (sectionsToTotalDerived U cover F) ≫
    (derivedTargetResolutionIso U F).inv

/-- The explicit component agrees with every resolution-normalized comparison. -/
theorem canonicalApp_eq_of_normalized
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    {comparison : Comparison U cover} (h : IsNormalized U cover comparison)
    (F : X.Modules) : canonicalApp U cover hcover F = NatTrans.app comparison F := by
  letI := sectionsToTotalDerived_isIso U cover hcover F
  apply (cancel_mono (derivedTargetResolutionIso U F).hom).1
  apply (cancel_mono (sectionsToTotalDerived U cover F)).1
  simp only [Category.assoc]
  rw [(h F).2.2]
  simp [canonicalApp, Category.assoc]

/-- The canonical coefficient-natural Čech-to-derived-sections comparison of Tag 01EQ, with
components given by the specified resolution formula β followed by α⁻¹. -/
@[stacks 01EQ "canonical resolution-induced module Cech comparison"]
noncomputable def canonical
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover) :
    Comparison U cover where
  app := canonicalApp U cover hcover
  naturality {F G} f := by
    obtain ⟨comparison, h⟩ := exists_normalized U cover hcover
    rw [canonicalApp_eq_of_normalized U cover hcover h F,
      canonicalApp_eq_of_normalized U cover hcover h G]
    exact comparison.naturality f

/-- The explicit comparison satisfies the injective-resolution characterization and computes H⁰. -/
theorem canonical_isNormalized
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover) :
    IsNormalized U cover (canonical U cover hcover) := by
  obtain ⟨comparison, h⟩ := exists_normalized U cover hcover
  have he : canonical U cover hcover = comparison := by
    apply NatTrans.ext
    funext F
    exact canonicalApp_eq_of_normalized U cover hcover h F
  simpa only [he] using h

/-- If the specified localized augmentation β is invertible, the canonical comparison induces
isomorphisms in every nonnegative degree. In particular this applies when β is a
quasi-isomorphism, as on a finite-intersection acyclic cover (Tag 01ET). -/
theorem canonical_isIsoAt
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    {F : X.Modules} (hβ : IsIso (cechToTotalDerived U cover F)) :
    IsIsoAt U cover (canonical U cover hcover) F := by
  letI := sectionsToTotalDerived_isIso U cover hcover F
  letI := hβ
  haveI : IsIso (NatTrans.app (canonical U cover hcover) F) := by
    change IsIso (canonicalApp U cover hcover F)
    dsimp only [canonicalApp]
    exact IsIso.comp_isIso' hβ
      (IsIso.comp_isIso' (by infer_instance) (by infer_instance))
  intro p
  let H := DerivedCategory.Plus.homologyFunctor
    (ModuleCat (sectionsRingOnOpen X U)) (p : ℤ)
  have hH : IsIso (H.map (NatTrans.app (canonical U cover hcover) F)) := by
    infer_instance
  have hS : IsIso ((derivedSourceHomologyIso U cover p).inv.app F) := by
    infer_instance
  change IsIso ((derivedSourceHomologyIso U cover p).inv.app F ≫
    H.map (NatTrans.app (canonical U cover hcover) F))
  exact IsIso.comp_isIso' hS hH

/-- The canonical Čech comparison with ordinary module-sheaf cohomology. The source map is
homology of β α⁻¹, and the target identification uses the very same injective resolution. -/
noncomputable def canonicalToOrdinary
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) (p : ℕ) :
    cohomology U cover F p ⟶ (moduleCohomologyAtOpenFunctor X U p).obj F :=
  Comparison.app U cover (canonical U cover hcover) F p ≫ (ordinaryTargetIso U F p).hom

/-- The explicit canonical comparison has exactly the roof specified in Tag 01EQ. -/
theorem canonical_resolution
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) :
    NatTrans.app (canonical U cover hcover) F ≫ (derivedTargetResolutionIso U F).hom ≫
      sectionsToTotalDerived U cover F = cechToTotalDerived U cover F :=
  IsNormalized.resolution U cover (canonical_isNormalized U cover hcover) F

end Comparison

/-- Homology of bounded-below derived sections in a nonnegative degree is isomorphic to the
ordinary injective-resolution cohomology functor. -/
@[stacks 01EQ "bounded derived sections compute module cohomology"]
theorem derivedTarget_homology_isIsomorphic (p : ℕ) :
    IsIsomorphic
      (derivedTarget U ⋙
        DerivedCategory.Plus.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X U)) (p : ℤ))
      (moduleCohomologyAtOpenFunctor X U p) := sorry

/-- Canonical bounded-derived cohomology agrees, in a nonnegative degree, with the ordinary
injective-resolution right-derived functor. -/
@[stacks 01EN "bounded and ordinary module right-derived cohomology"]
theorem derivedCohomologyFunctor_isIsomorphic_rightDerived (p : ℕ) :
    IsIsomorphic (derivedCohomologyFunctor U (p : ℤ))
      (moduleCohomologyAtOpenFunctor X U p) := sorry

end AlgebraicGeometry.RingedSpace.ModuleCech

