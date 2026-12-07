module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Exterior forms on a Laurent algebra

The ambient modules below are actual exterior powers of Kähler differentials.
Weights refer to the total Laurent exponent, including the coefficient.
Degree zero is kept separate: the shifted summand is zero, not degree `0 - 1`.

The inverse maps use only inverses of the specified assembly morphisms. Their
isomorphism assertions are named proof obligations; no arbitrary splitting is
an input. This is the unique-inverse convention D1, not an explicit inverse
construction. The degree-one owner is `Laurent.OneForms`; the all-degree
exterior-power consequence remains a separate proof obligation.
-/

@[expose] public section
noncomputable section
open scoped LaurentPolynomial TensorProduct BigOperators
open LaurentPolynomial CategoryTheory

namespace KaehlerDifferential.DeRham.Laurent.ExteriorForms

private theorem iso_left_apply {B : Type*} [CommRing B] {X Y : ModuleCat B}
    (e : X ≅ Y) (x : X) : e.inv.hom (e.hom.hom x) = x :=
  congrArg (fun f : X ⟶ X => f.hom x) e.hom_inv_id

private theorem iso_right_apply {B : Type*} [CommRing B] {X Y : ModuleCat B}
    (e : X ≅ Y) (y : Y) : e.hom.hom (e.inv.hom y) = y :=
  congrArg (fun f : Y ⟶ Y => f.hom y) e.inv_hom_id

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- Ordinary relative forms, with their genuine exterior-power representation. -/
abbrev Ordinary (n : ℕ) := ⋀[A]^n Ω[A⁄R]
/-- Relative forms on the Laurent algebra. -/
abbrev Form (n : ℕ) := ⋀[A[T;T⁻¹]]^n Ω[A[T;T⁻¹]⁄R]

/-- The coefficient-ring action is restriction along the Laurent constants map. -/
instance formModule (n : ℕ) : Module A (Form R A n) :=
  Module.compHom (Form R A n) (algebraMap A A[T;T⁻¹])

instance formScalarTower (n : ℕ) : IsScalarTower A A[T;T⁻¹] (Form R A n) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The actual logarithmic one-form, with the positive residue convention. -/
def dlog : Ω[A[T;T⁻¹]⁄R] :=
  (T (-1) : A[T;T⁻¹]) • D R A[T;T⁻¹] (T 1)

/-- Restriction of scalars for an alternating map, without changing its values. -/
def restrictAlternating {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A[T;T⁻¹] M] [Module A[T;T⁻¹] N]
    [Module A M] [Module A N] [IsScalarTower A A[T;T⁻¹] M]
    [IsScalarTower A A[T;T⁻¹] N] {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[A[T;T⁻¹]] N) : M [⋀^Fin n]→ₗ[A] N where
  toFun := f
  map_update_add' := f.map_update_add'
  map_update_smul' := by
    intro _ w i a x
    simpa only [algebraMap_smul] using f.map_update_smul w i (algebraMap A A[T;T⁻¹] a) x
  map_eq_zero_of_eq' := f.map_eq_zero_of_eq'

/-- The ordinary inclusion, induced by the actual map on Kähler differentials. -/
def ordinaryInclusion (n : ℕ) : Ordinary R A n →ₗ[A] Form R A n :=
  exteriorPower.alternatingMapLinearEquiv
    ((restrictAlternating A (exteriorPower.ιMulti A[T;T⁻¹] n)).compLinearMap
      (KaehlerDifferential.map R R A A[T;T⁻¹]))

/-- Left wedge multiplication by the actual `T⁻¹ dT`. -/
def dlogWedge (n : ℕ) : Form R A n →ₗ[A[T;T⁻¹]] Form R A (n + 1) :=
  exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti A[T;T⁻¹] (n + 1)).curryLeft (dlog R A))

@[simp] theorem ordinaryInclusion_generator (n : ℕ) (w : Fin n → Ω[A⁄R]) :
    ordinaryInclusion R A n (exteriorPower.ιMulti A n w) =
      exteriorPower.ιMulti A[T;T⁻¹] n (fun i => KaehlerDifferential.map R R A A[T;T⁻¹] (w i)) := by
  simp [ordinaryInclusion, restrictAlternating]

@[simp] theorem dlogWedge_generator (n : ℕ) (w : Fin n → Ω[A[T;T⁻¹]⁄R]) :
    dlogWedge R A n (exteriorPower.ιMulti A[T;T⁻¹] n w) =
      exteriorPower.ιMulti A[T;T⁻¹] (n + 1) (Matrix.vecCons (dlog R A) w) := by
  simp [dlogWedge, AlternatingMap.curryLeft_apply_apply]

/-- Extension of an ordinary coefficient-linear map to Laurent coefficients. -/
def extend {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module A[T;T⁻¹] N]
    [IsScalarTower A A[T;T⁻¹] N] (f : M →ₗ[A] N) :
    A[T;T⁻¹] ⊗[A] M →ₗ[A[T;T⁻¹]] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b => b • f
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [smul_smul] }

/-- The specified all-coefficient assembly map in positive degrees. -/
def assemble (n : ℕ) :
    ((A[T;T⁻¹] ⊗[A] Ordinary R A (n + 1)) ×
      (A[T;T⁻¹] ⊗[A] Ordinary R A n)) →ₗ[A[T;T⁻¹]] Form R A (n + 1) :=
  (extend A (ordinaryInclusion R A (n + 1))).coprod
    ((dlogWedge R A n).comp (extend A (ordinaryInclusion R A n)))

/-- Exterior-power consequence of the Laurent one-form splitting.
This obligation requires no flatness, smoothness or characteristic restriction. -/
theorem assemble_isIso (n : ℕ) :
    IsIso (ModuleCat.ofHom (assemble R A n)) := by
  sorry

/-- All degrees greater than zero, with a uniquely specified inverse (D1). -/
def decomposition (n : ℕ) :
    ModuleCat.of A[T;T⁻¹] ((A[T;T⁻¹] ⊗[A] Ordinary R A (n + 1)) ×
      (A[T;T⁻¹] ⊗[A] Ordinary R A n)) ≅ ModuleCat.of A[T;T⁻¹] (Form R A (n + 1)) := by
  letI := assemble_isIso R A n
  exact asIso (ModuleCat.ofHom (assemble R A n))

/-- Recovery of Laurent coefficient components. -/
theorem decomposition_left_inv (n : ℕ)
    (x : (A[T;T⁻¹] ⊗[A] Ordinary R A (n + 1)) ×
      (A[T;T⁻¹] ⊗[A] Ordinary R A n)) :
    (decomposition R A n).inv (assemble R A n x) = x := by
  exact iso_left_apply (decomposition R A n) x

/-- Recovery of the ambient Laurent form. -/
theorem decomposition_right_inv (n : ℕ) (ω : Form R A (n + 1)) :
    assemble R A n ((decomposition R A n).inv ω) = ω := by
  exact iso_right_apply (decomposition R A n) ω

/-- The degree-zero identification has no second summand. -/
def degreeZero : Form R A 0 ≃ₗ[A[T;T⁻¹]] A[T;T⁻¹] :=
  exteriorPower.zeroEquiv A[T;T⁻¹] Ω[A[T;T⁻¹]⁄R]

/-- The shifted ordinary module vanishes in degree zero. -/
abbrev Shifted (n : ℕ) := match n with
  | 0 => PUnit
  | k + 1 => Ordinary R A k

/-- The homogeneous submodule of any integral weight, in the actual ambient forms.
The coefficient exponent participates in the total weight. -/
def weight (n : ℕ) (k : ℤ) : Submodule A (Form R A n) :=
  Submodule.span A {ω | ∃ (m : ℤ) (e : Fin n → ℤ) (a : A) (b : Fin n → A),
    m + ∑ i, e i = k ∧ ω = (C a * T m : A[T;T⁻¹]) •
      exteriorPower.ιMulti A[T;T⁻¹] n (fun i => D R A[T;T⁻¹] (C (b i) * T (e i)))}

abbrev WeightZero (n : ℕ) := weight R A n 0

/-- Ordinary forms are homogeneous of total weight zero. -/
theorem ordinaryInclusion_mem_weightZero (n : ℕ) (ω : Ordinary R A n) :
    ordinaryInclusion R A n ω ∈ WeightZero R A n := by
  have hspan := exteriorPower.ιMulti_span_of_span A n Ω[A⁄R]
    (span_range_derivation (R := R) (S := A))
  have hle : (⊤ : Submodule A (Ordinary R A n)) ≤
      (WeightZero R A n).comap (ordinaryInclusion R A n) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hw
    change ordinaryInclusion R A n (exteriorPower.ιMulti A n _) ∈ WeightZero R A n
    rw [ordinaryInclusion_generator]
    apply Submodule.subset_span
    refine ⟨0, fun _ => 0, 1, b, by simp, ?_⟩
    simp [Function.comp_def, map_D]
  exact hle (Submodule.mem_top)

/-- Left logarithmic wedge of an ordinary form has total weight zero. -/
theorem dlogWedge_ordinary_mem_weightZero (n : ℕ) (ω : Ordinary R A n) :
    dlogWedge R A n (ordinaryInclusion R A n ω) ∈ WeightZero R A (n + 1) := by
  have hspan := exteriorPower.ιMulti_span_of_span A n Ω[A⁄R]
    (span_range_derivation (R := R) (S := A))
  let f := ((dlogWedge R A n).restrictScalars A).comp (ordinaryInclusion R A n)
  have hle : (⊤ : Submodule A (Ordinary R A n)) ≤
      (WeightZero R A (n + 1)).comap f := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hw
    change dlogWedge R A n (ordinaryInclusion R A n (exteriorPower.ιMulti A n _)) ∈
      WeightZero R A (n + 1)
    rw [ordinaryInclusion_generator, dlogWedge_generator]
    apply Submodule.subset_span
    refine ⟨-1, Matrix.vecCons 1 (fun _ => 0), 1, Matrix.vecCons 1 b, by simp [Fin.sum_univ_succ], ?_⟩
    simp only [dlog,
      AlternatingMap.map_vecCons_smul, map_one, one_mul]
    congr 1
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Function.comp_def, map_D]
  exact hle (Submodule.mem_top)

/-- Assembly with constant Laurent coefficients and `dlog` on the left. -/
def zeroAssembly (n : ℕ) :
    (Ordinary R A (n + 1) × Ordinary R A n) →ₗ[A] Form R A (n + 1) :=
  (ordinaryInclusion R A (n + 1)).coprod
    (((dlogWedge R A n).restrictScalars A).comp (ordinaryInclusion R A n))

/-- Constant-coefficient assembly lands in the homogeneous, not merely an
unspecified image, submodule. -/
theorem zeroAssembly_mem (n : ℕ) (x : Ordinary R A (n + 1) × Ordinary R A n) :
    zeroAssembly R A n x ∈ WeightZero R A (n + 1) := by
  exact (WeightZero R A (n + 1)).add_mem
    (ordinaryInclusion_mem_weightZero R A (n + 1) x.1)
    (dlogWedge_ordinary_mem_weightZero R A n x.2)

/-- The specified homogeneous assembly morphism. -/
def homogeneousAssembly (n : ℕ) :
    (Ordinary R A (n + 1) × Ordinary R A n) →ₗ[A] WeightZero R A (n + 1) :=
  (zeroAssembly R A n).codRestrict _ (zeroAssembly_mem R A n)

/-- Taking weight zero in the exterior-power decomposition. -/
theorem homogeneousAssembly_isIso (n : ℕ) :
    IsIso (ModuleCat.ofHom (homogeneousAssembly R A n)) := by
  sorry

/-- Weight-zero decomposition with the inverse of the specified assembly. -/
def weightZeroDecomposition (n : ℕ) :
    ModuleCat.of A (Ordinary R A (n + 1) × Ordinary R A n) ≅
      ModuleCat.of A (WeightZero R A (n + 1)) := by
  letI := homogeneousAssembly_isIso R A n
  exact asIso (ModuleCat.ofHom (homogeneousAssembly R A n))

/-- Horizontal projection on homogeneous forms. -/
def horizontal (n : ℕ) : WeightZero R A (n + 1) →ₗ[A] Ordinary R A (n + 1) :=
  (LinearMap.fst A _ _).comp (weightZeroDecomposition R A n).inv.hom

/-- Positive residue, with the logarithmic generator on the left. -/
def residue (n : ℕ) : WeightZero R A (n + 1) →ₗ[A] Ordinary R A n :=
  (LinearMap.snd A _ _).comp (weightZeroDecomposition R A n).inv.hom

/-- Recovery of both components, including the positive residue sign. -/
theorem components_assembly (n : ℕ) (x : Ordinary R A (n + 1) × Ordinary R A n) :
    (horizontal R A n (homogeneousAssembly R A n x),
      residue R A n (homogeneousAssembly R A n x)) = x := by
  exact iso_left_apply (weightZeroDecomposition R A n) x

/-- Recovery inside the actual exterior power. -/
theorem assembly_components (n : ℕ) (ω : WeightZero R A (n + 1)) :
    ordinaryInclusion R A (n + 1) (horizontal R A n ω) +
      dlogWedge R A n (ordinaryInclusion R A n (residue R A n ω)) = ω.val := by
  have h := iso_right_apply (weightZeroDecomposition R A n) ω
  exact congrArg Subtype.val h

/-- The residue of `dlog(T) ∧ ω` has positive sign. -/
@[simp] theorem residue_dlog (n : ℕ) (ω : Ordinary R A n) :
    residue R A n (homogeneousAssembly R A n (0, ω)) = ω :=
  congrArg Prod.snd (components_assembly R A n (0, ω))

/-- The ordinary summand has zero residue. -/
@[simp] theorem residue_ordinary (n : ℕ) (ω : Ordinary R A (n + 1)) :
    residue R A n (homogeneousAssembly R A n (ω, 0)) = 0 :=
  congrArg Prod.snd (components_assembly R A n (ω, 0))

/-- The zero-degree homogeneous part is precisely the ordinary constants. -/
theorem weightZero_degreeZero :
    WeightZero R A 0 = LinearMap.range (ordinaryInclusion R A 0) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, e, a, b, hm, rfl⟩
    simp only [Fin.sum_univ_zero, add_zero] at hm
    subst m
    refine ⟨a • exteriorPower.ιMulti A 0 (fun i => Fin.elim0 i), ?_⟩
    rw [map_smul, ordinaryInclusion_generator]
    simp only [T_zero, mul_one]
    rw [show (C a : A[T;T⁻¹]) = algebraMap A A[T;T⁻¹] a from rfl, algebraMap_smul]
    congr 1
  · rintro _ ⟨ω, rfl⟩
    exact ordinaryInclusion_mem_weightZero R A 0 ω

end KaehlerDifferential.DeRham.Laurent.ExteriorForms
