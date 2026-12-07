module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Abelian.RightDerived.AcyclicResolution

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ActualAcyclicAugmented
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {M : C} (K : CochainComplex C ℕ) (ι : M ⟶ K.X 0)
variable (hzero : ι ≫ K.d 0 1 = 0) [hmono : Mono ι]
variable (hexact0 : (ShortComplex.mk ι (K.d 0 1) hzero).Exact)
variable (hexact : ∀ n : ℕ,
    (ShortComplex.mk (K.d n (n + 1)) (K.d (n + 1) (n + 2))
      (K.d_comp_d n (n + 1) (n + 2))).Exact)
variable (J : InjectiveResolution M)

/-- Extend the actual target augmentation along the augmented complex's monomorphism. -/
def zero : K.X 0 ⟶ J.cocomplex.X 0 :=
  @Injective.factorThru _ _ _ _ _ _ (J.ι.f 0) ι hmono

/-- Lift the next differential using exactness and target injectivity. -/
def one : K.X 1 ⟶ J.cocomplex.X 1 :=
  hexact0.descToInjective (zero K ι J ≫ J.cocomplex.d 0 1) (by
    rw [← Category.assoc]
    dsimp [zero]
    rw [Injective.comp_factorThru]
    exact J.ι_f_zero_comp_complex_d)

theorem zero_one : K.d 0 1 ≫ one K ι hzero hexact0 J =
    zero K ι J ≫ J.cocomplex.d 0 1 :=
  hexact0.comp_descToInjective _ _

/-- Successive comparison components use the specified exact complex. -/
def succ (n : ℕ) (g : K.X n ⟶ J.cocomplex.X n)
    (g' : K.X (n + 1) ⟶ J.cocomplex.X (n + 1))
    (w : K.d n (n + 1) ≫ g' = g ≫ J.cocomplex.d n (n + 1)) :
    Σ' g'' : K.X (n + 2) ⟶ J.cocomplex.X (n + 2),
      K.d (n + 1) (n + 2) ≫ g'' = g' ≫ J.cocomplex.d (n + 1) (n + 2) :=
  ⟨(hexact n).descToInjective (g' ≫ J.cocomplex.d (n + 1) (n + 2)) (by
    rw [← Category.assoc, w, Category.assoc]
    simp), (hexact n).comp_descToInjective _ _⟩

/-- Actual recursive comparison from an exact augmented complex to an injective resolution. -/
def map : K ⟶ J.cocomplex :=
  CochainComplex.mkHom _ _ (zero K ι J) (one K ι hzero hexact0 J)
    (zero_one K ι hzero hexact0 J).symm
    (fun n ⟨g, g', w⟩ ↦ ⟨(succ K hexact J n g g' w.symm).1,
      (succ K hexact J n g g' w.symm).2.symm⟩)

theorem augmentation : ι ≫ (map K ι hzero hexact0 hexact J).f 0 = J.ι.f 0 := by
  change ι ≫ zero K ι J = J.ι.f 0
  exact Injective.comp_factorThru _ _

variable [HasInjectiveResolutions C]
variable (S : C ⥤ D) [S.Additive] [PreservesFiniteLimits S]

/-- Apply sections termwise to the specified comparison, then take homology. -/
def homologyMap (n : ℕ) :
    (((S.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n) ⟶
      (S.rightDerived n).obj M :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
    ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (map K ι hzero hexact0 hexact J)) ≫ (J.isoRightDerivedObj S n).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, left exactness alone suffices for the specified comparison;
no higher-acyclicity hypothesis is needed. -/
theorem homologyMap_zero_isIso :
    IsIso (homologyMap K ι hzero hexact0 hexact J S 0) := by
  haveI : Mono (J.ι.f 0) := mono_of_isLimit_fork J.isLimitKernelFork
  haveI := S.isIso_homologyMap_zero_of_exact_augmentations
    ι (J.ι.f 0) hzero J.ι_f_zero_comp_complex_d hexact0 J.exact₀
    (map K ι hzero hexact0 hexact J) (augmentation K ι hzero hexact0 hexact J)
  dsimp only [homologyMap]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The constructed map is invertible for an exact augmented complex of
sections-acyclic objects. This is a property of the explicit map. -/
theorem homologyMap_isIso
    (hacyclic : ∀ q n : ℕ, IsZero ((S.rightDerived (n + 1)).obj (K.X q))) (n : ℕ) :
    IsIso (homologyMap K ι hzero hexact0 hexact J S n) := by
  haveI : Mono (J.ι.f 0) := mono_of_isLimit_fork J.isLimitKernelFork
  have h₀ := (𝟭 C).isIso_homologyMap_zero_of_exact_augmentations
    ι (J.ι.f 0) hzero J.ι_f_zero_comp_complex_d hexact0 J.exact₀
    (map K ι hzero hexact0 hexact J) (augmentation K ι hzero hexact0 hexact J)
  haveI : QuasiIso (map K ι hzero hexact0 hexact J) := by
    apply CategoryTheory.Functor.quasiIso_of_exactAt_succ_of_isIso_homologyMap_zero
    · intro q
      exact (HomologicalComplex.exactAt_iff' K q (q + 1) (q + 2)
        (by simp) (by simp)).2 (hexact q)
    · exact J.cocomplex_exactAt_succ
    · exact h₀
  haveI := S.quasiIso_map_of_termwise_acyclic
    (map K ι hzero hexact0 hexact J) hacyclic
    (fun q m => S.isZero_rightDerived_obj_injective_succ m (J.cocomplex.X q))
  haveI : IsIso (HomologicalComplex.homologyMap
      ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (map K ι hzero hexact0 hexact J)) n) := inferInstance
  dsimp only [homologyMap]
  change IsIso (HomologicalComplex.homologyMap
    ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (map K ι hzero hexact0 hexact J)) n ≫ (J.isoRightDerivedObj S n).inv)
  infer_instance

/-- Compute derived sections using the specified acyclic resolution. -/
def homologyIso
    (hacyclic : ∀ q n : ℕ, IsZero ((S.rightDerived (n + 1)).obj (K.X q))) (n : ℕ) :=
  @asIso _ _ _ _ (homologyMap K ι hzero hexact0 hexact J S n)
    (homologyMap_isIso K ι hzero hexact0 hexact J S hacyclic n)

end ActualAcyclicAugmented
