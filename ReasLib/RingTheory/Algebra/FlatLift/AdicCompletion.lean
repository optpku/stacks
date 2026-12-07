module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.AdicCompletion.Map
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import ReasLib.Algebra.Homology.DerivedCategory.NilpotentLift
public import ReasLib.RingTheory.Algebra.FlatLift.Basic
public import ReasLib.RingTheory.RingHom.Syntomic.Complement
public import ReasLib.RingTheory.Algebra.FlatLift.SyntomicLocalLift
public import ReasLib.Algebra.Category.ModuleCat.FlatLift.ObstructionBaseChange
public import ReasLib.RingTheory.AdicCompletion.Noetherian

/-!
# Flat algebra lifts versus adic completion
-/

@[expose] public section

universe u

namespace Algebra.NilpotentLift

section PresentationCompletion

variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]

/-- A surjective presentation identifies the two power filtrations on `B`.
No Noetherian assumption is needed for this identification. -/
theorem presentationFiltration_eq (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) (n : ℕ) :
    ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B) =
      (b ^ n).restrictScalars P := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow,
    Ideal.map_comap_of_surjective _ hsurj]

/-- The identity on representatives identifies the presentation module quotient
with the prescribed ring quotient. -/
noncomputable def presentationQuotientEquiv (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) (n : ℕ) :
    (B ⧸ ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B)) ≃ₗ[P]
      B ⧸ b ^ n :=
  (Submodule.quotEquivOfEq _ _ (presentationFiltration_eq b hsurj n)).trans
    (Submodule.Quotient.restrictScalarsEquiv P (b ^ n))

@[simp]
theorem presentationQuotientEquiv_mk (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) (n : ℕ) (x : B) :
    presentationQuotientEquiv b hsurj n (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (b ^ n) x := by
  rfl

/-- The level identifications commute with all transition maps, including level zero. -/
theorem presentationQuotientEquiv_transition (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) {m n : ℕ} (h : m ≤ n)
    (x : B ⧸ ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B)) :
    presentationQuotientEquiv b hsurj m
        (AdicCompletion.transitionMap (b.comap (algebraMap P B)) B h x) =
      Ideal.Quotient.factorPow b h (presentationQuotientEquiv b hsurj n x) := by
  induction x using Quotient.inductionOn' with
  | h x =>
    change presentationQuotientEquiv b hsurj m (Submodule.Quotient.mk x) =
      Ideal.Quotient.factorPow b h
        (presentationQuotientEquiv b hsurj n (Submodule.Quotient.mk x))
    simp only [presentationQuotientEquiv_mk]
    rfl

/-- The level identification in the quotient convention used internally by
`AdicCompletion`. It is still the identity on representatives. -/
noncomputable def presentationCompletionLevelEquiv (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) (n : ℕ) :
    (B ⧸ ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B)) ≃ₗ[P]
      B ⧸ (b ^ n • ⊤ : Ideal B) :=
  (Submodule.quotEquivOfEq _ _ (show
      ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B) =
        (b ^ n • ⊤ : Ideal B).restrictScalars P by
      simpa using presentationFiltration_eq b hsurj n)).trans
    (Submodule.Quotient.restrictScalarsEquiv P (b ^ n • ⊤ : Ideal B))

theorem presentationCompletionLevelEquiv_transition (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) {m n : ℕ} (h : m ≤ n)
    (x : B ⧸ ((b.comap (algebraMap P B)) ^ n • ⊤ : Submodule P B)) :
    presentationCompletionLevelEquiv b hsurj m
        (AdicCompletion.transitionMap (b.comap (algebraMap P B)) B h x) =
      AdicCompletion.transitionMap b B h
        (presentationCompletionLevelEquiv b hsurj n x) := by
  induction x using Quotient.inductionOn' with
  | h x => rfl

/-- Changing from the presentation ideal to the specified ideal on `B`.
Both directions are defined componentwise by the identity on representatives;
no inverse is selected from a bijectivity assertion. -/
noncomputable def presentationCompletionEquiv (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) :
    AdicCompletion (b.comap (algebraMap P B)) B ≃ₗ[P] AdicCompletion b B where
  toFun x := ⟨fun n => presentationCompletionLevelEquiv b hsurj n (x.val n), by
    intro m n h
    rw [← presentationCompletionLevelEquiv_transition b hsurj h, x.property h]⟩
  invFun y := ⟨fun n => (presentationCompletionLevelEquiv b hsurj n).symm (y.val n), by
    intro m n h
    apply (presentationCompletionLevelEquiv b hsurj m).injective
    rw [presentationCompletionLevelEquiv_transition]
    simp only [LinearEquiv.apply_symm_apply]
    exact y.property h⟩
  left_inv x := by
    apply AdicCompletion.ext
    intro n
    exact (presentationCompletionLevelEquiv b hsurj n).symm_apply_apply _
  right_inv y := by
    apply AdicCompletion.ext
    intro n
    exact (presentationCompletionLevelEquiv b hsurj n).apply_symm_apply _
  map_add' x y := by
    apply AdicCompletion.ext
    intro n
    exact map_add (presentationCompletionLevelEquiv b hsurj n) _ _
  map_smul' r x := by
    apply AdicCompletion.ext
    intro n
    exact map_smul (presentationCompletionLevelEquiv b hsurj n) r _

@[simp]
theorem presentationCompletionEquiv_eval (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B))
    (x : AdicCompletion (b.comap (algebraMap P B)) B) (n : ℕ) :
    (presentationCompletionEquiv b hsurj x).val n =
      presentationCompletionLevelEquiv b hsurj n (x.val n) := rfl

@[simp]
theorem presentationCompletionEquiv_of (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) (x : B) :
    presentationCompletionEquiv b hsurj
      (AdicCompletion.of (b.comap (algebraMap P B)) B x) =
        AdicCompletion.of b B x := by
  apply AdicCompletion.ext
  intro n
  rfl

/-- The presentation map is adically continuous for the inverse image ideal. -/
theorem presentation_adicContinuous (b : Ideal B) :
    (algebraMap P B).AdicContinuous (b.comap (algebraMap P B)) b :=
  RingHom.AdicContinuous.of_map_le Ideal.map_comap_le

/-- The finite component of the canonical map to the prescribed completion. -/
noncomputable def completionQuotientMap (b : Ideal B) (n : ℕ) :
    AdicCompletion (b.comap (algebraMap P B)) P →+* B ⧸ b ^ n :=
  (presentation_adicContinuous (P := P) b).quotientMap n

@[simp]
theorem completionQuotientMap_algebraMap (b : Ideal B) (n : ℕ) (r : P) :
    completionQuotientMap (P := P) b n (algebraMap P _ r) =
      Ideal.Quotient.mk (b ^ n) (algebraMap P B r) :=
  RingHom.congr_fun ((presentation_adicContinuous (P := P) b).quotientMap_comp n) r

/-- The canonical algebra map from the completed presentation ring to the
specified `b`-adic completion of `B`. -/
noncomputable def completionMap (b : Ideal B) :
    AdicCompletion (b.comap (algebraMap P B)) P →ₐ[P] AdicCompletion b B :=
  RingHom.AdicContinuous.completionAlgHom _ _ (Algebra.ofId P B)
    (presentation_adicContinuous b)

@[simp]
theorem completionMap_eval (b : Ideal B) (n : ℕ)
    (x : AdicCompletion (b.comap (algebraMap P B)) P) :
    AdicCompletion.evalₐ b n (completionMap b x) = completionQuotientMap b n x :=
  RingHom.congr_fun ((presentation_adicContinuous (P := P) b).eval_completionMap n) x

@[simp]
theorem completionMap_algebraMap (b : Ideal B) (r : P) :
    completionMap (P := P) b (algebraMap P _ r) = algebraMap P (AdicCompletion b B) r :=
  (completionMap b).commutes r

/-- The canonical tensor comparison with the specified ring completion as target. -/
noncomputable def completionTensorMap (b : Ideal B) :
    TensorProduct P (AdicCompletion (b.comap (algebraMap P B)) P) B →ₐ[P]
      AdicCompletion b B :=
  Algebra.TensorProduct.lift (completionMap b)
    (IsScalarTower.toAlgHom P B (AdicCompletion b B)) (fun _ _ => Commute.all _ _)

@[simp]
theorem completionTensorMap_tmul (b : Ideal B)
    (x : AdicCompletion (b.comap (algebraMap P B)) P) (y : B) :
    completionTensorMap b (TensorProduct.tmul P x y) =
      completionMap b x * algebraMap B (AdicCompletion b B) y := rfl

/-- The canonical algebra map equals the finite-module tensor comparison
followed by the explicit change of filtration. -/
theorem completionTensorMap_eq_moduleComparison (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B))
    (x : TensorProduct P (AdicCompletion (b.comap (algebraMap P B)) P) B) :
    completionTensorMap b x = presentationCompletionEquiv b hsurj
      (AdicCompletion.ofTensorProduct (b.comap (algebraMap P B)) B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul r y =>
    induction r using AdicCompletion.induction_on with
    | _ a =>
      apply AdicCompletion.ext_evalₐ
      intro n
      have hp : (b.comap (algebraMap P B)) ^ n ≤ (b ^ n).comap (algebraMap P B) := by
        apply Ideal.map_le_iff_le_comap.mp
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono Ideal.map_comap_le n
      rw [completionTensorMap_tmul, map_mul]
      have he := (presentation_adicContinuous (P := P) b).quotientMap_eq_of_pow_le n n hp
      rw [completionMap_eval, completionQuotientMap, he]
      change Ideal.Quotient.mk (b ^ n) (algebraMap P B (a.val n)) *
          Ideal.Quotient.mk (b ^ n) y =
        Ideal.Quotient.mk (b ^ n) ((a.val n) • y)
      rw [Algebra.smul_def, map_mul]

/-- Bijectivity is inherited from the finite-module completion theorem. -/
theorem completionTensorMap_bijective [IsNoetherianRing P] (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) :
    Function.Bijective (completionTensorMap (P := P) b) := by
  letI : Module.Finite P B := Module.Finite.of_surjective
    (Algebra.linearMap P B) hsurj
  have h := (presentationCompletionEquiv b hsurj).bijective.comp
    (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian
      (b.comap (algebraMap P B)) B)
  simpa only [Function.comp_def, ← completionTensorMap_eq_moduleComparison b hsurj] using h

/-- The unique inverse of the specified canonical map, using its proved
bijectivity. No arbitrary algebra isomorphism is selected. -/
noncomputable def completionTensorEquiv [IsNoetherianRing P] (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) :
    TensorProduct P (AdicCompletion (b.comap (algebraMap P B)) P) B ≃ₐ[P]
      AdicCompletion b B :=
  AlgEquiv.ofBijective (completionTensorMap b) (completionTensorMap_bijective b hsurj)

@[simp]
theorem completionTensorEquiv_toAlgHom [IsNoetherianRing P] (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B)) :
    (completionTensorEquiv b hsurj).toAlgHom = completionTensorMap b := rfl

@[simp]
theorem completionTensorEquiv_tmul [IsNoetherianRing P] (b : Ideal B)
    (hsurj : Function.Surjective (algebraMap P B))
    (x : AdicCompletion (b.comap (algebraMap P B)) P) (y : B) :
    completionTensorEquiv b hsurj (TensorProduct.tmul P x y) =
      completionMap b x * algebraMap B (AdicCompletion b B) y := rfl

end PresentationCompletion

section CyclicReduction

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]

/-- Nilpotent Nakayama for arbitrary modules: no finite generation is needed. -/
theorem eq_top_of_sup_nilpotent_smul (I : Ideal R) (hI : IsNilpotent I)
    (N : Submodule R M) (hN : N ⊔ I • ⊤ = ⊤) : N = ⊤ := by
  obtain ⟨n, hn⟩ := hI
  have hpow : ∀ k : ℕ, N ⊔ I ^ k • ⊤ = ⊤ := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      calc
        N ⊔ I ^ (k + 1) • ⊤ = N ⊔ I • (I ^ k • ⊤) := by
          rw [pow_succ', Submodule.mul_smul]
        _ = N ⊔ (I • N ⊔ I • (I ^ k • ⊤)) := by
          rw [← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : I • N ≤ N)]
        _ = N ⊔ I • (N ⊔ I ^ k • ⊤) := by rw [Submodule.smul_sup]
        _ = ⊤ := by rw [hk, hN]
  simpa [hn] using hpow n

/-- A lift of the unit generates as soon as the reduction is cyclic and its
kernel is a nilpotent ideal times the module. -/
theorem cyclic_surjective_of_reduction (I : Ideal R) (hI : IsNilpotent I)
    (q : M →ₗ[R] S) (hqker : LinearMap.ker q = I • ⊤)
    (hS : Function.Surjective (algebraMap R S))
    (m : M) (hm : q m = 1) :
    Function.Surjective (LinearMap.toSpanSingleton R M m) := by
  rw [← LinearMap.range_eq_top]
  apply eq_top_of_sup_nilpotent_smul I hI
  apply top_unique
  intro x _
  obtain ⟨r, hr⟩ := hS (q x)
  have hx : x - r • m ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hm, Algebra.smul_def, mul_one, hr,
      sub_self]
  rw [hqker] at hx
  have hy : r • m ∈ LinearMap.range (LinearMap.toSpanSingleton R M m) :=
    ⟨r, rfl⟩
  have hz := (LinearMap.range (LinearMap.toSpanSingleton R M m) ⊔ I • ⊤).add_mem
    ((show I • (⊤ : Submodule R M) ≤
      LinearMap.range (LinearMap.toSpanSingleton R M m) ⊔ I • ⊤ from le_sup_right) hx)
    ((show LinearMap.range (LinearMap.toSpanSingleton R M m) ≤
      LinearMap.range (LinearMap.toSpanSingleton R M m) ⊔ I • ⊤ from le_sup_left) hy)
  simpa using hz

/-- Surjectivity of reduction really supplies a lift of `1`; the generator
existence does not depend on a proof debt or a chosen isomorphism. -/
theorem exists_cyclic_generator_of_reduction (I : Ideal R) (hI : IsNilpotent I)
    (q : M →ₗ[R] S) (hq : Function.Surjective q)
    (hqker : LinearMap.ker q = I • ⊤)
    (hS : Function.Surjective (algebraMap R S)) :
    ∃ m : M, q m = 1 ∧
      Function.Surjective (LinearMap.toSpanSingleton R M m) := by
  obtain ⟨m, hm⟩ := hq 1
  exact ⟨m, hm, cyclic_surjective_of_reduction I hI q hqker hS m hm⟩

/-- Quotient-form module lift data directly supplies a cyclic generator.
The reduction map and its kernel are derived from the supplied equivalence. -/
theorem exists_cyclic_generator_of_quotient_equiv
    (I : Ideal R) (hI : IsNilpotent I)
    (e : (M ⧸ (I • ⊤ : Submodule R M)) ≃ₗ[R] S)
    (hS : Function.Surjective (algebraMap R S)) :
    ∃ m : M, e ((I • (⊤ : Submodule R M)).mkQ m) = 1 ∧
      Function.Surjective (LinearMap.toSpanSingleton R M m) := by
  let q := e.toLinearMap.comp (I • (⊤ : Submodule R M)).mkQ
  have hq : Function.Surjective q :=
    e.surjective.comp (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker q = I • ⊤ := by
    ext x
    change e ((I • (⊤ : Submodule R M)).mkQ x) = 0 ↔ x ∈ I • ⊤
    rw [← e.map_zero, e.injective.eq_iff]
    change x ∈ LinearMap.ker (I • (⊤ : Submodule R M)).mkQ ↔ _
    rw [Submodule.ker_mkQ]
  exact exists_cyclic_generator_of_reduction I hI q hq hker hS

/-- The ideal defining the algebra associated to a cyclic module. This is an
actual kernel, not an ideal selected from an existence assertion. -/
def cyclicModuleIdeal (m : M) : Ideal R :=
  LinearMap.ker (LinearMap.toSpanSingleton R M m)

/-- The quotient algebra has the original module as its underlying module. -/
noncomputable def cyclicModuleQuotientEquiv (m : M)
    (hm : Function.Surjective (LinearMap.toSpanSingleton R M m)) :
    (R ⧸ cyclicModuleIdeal m) ≃ₗ[R] M :=
  (LinearMap.toSpanSingleton R M m).quotKerEquivOfSurjective hm

@[simp]
theorem cyclicModuleQuotientEquiv_mk (m : M)
    (hm : Function.Surjective (LinearMap.toSpanSingleton R M m)) (r : R) :
    cyclicModuleQuotientEquiv m hm (Ideal.Quotient.mk (cyclicModuleIdeal m) r) =
      r • m := rfl

/-- The quotient algebra reduces to the prescribed algebra by the presentation
map. The unit lift condition is what makes the module reduction compatible
with this algebra map. -/
def cyclicModuleReductionHom (q : M →ₗ[R] S) (m : M) (hm : q m = 1) :
    (R ⧸ cyclicModuleIdeal m) →ₐ[R] S :=
  Ideal.Quotient.liftₐ (cyclicModuleIdeal m) (Algebra.ofId R S) (by
    intro r hr
    have hz : r • m = 0 := hr
    have he := congrArg q hz
    change algebraMap R S r = 0
    simpa only [map_smul, hm, Algebra.smul_def, mul_one, map_zero] using he)

@[simp]
theorem cyclicModuleReductionHom_mk (q : M →ₗ[R] S) (m : M) (hm : q m = 1)
    (r : R) :
    cyclicModuleReductionHom q m hm (Ideal.Quotient.mk (cyclicModuleIdeal m) r) =
      algebraMap R S r := rfl

/-- The algebra reduction and the original module reduction agree. In
particular the map on the quotient is fixed by the input module data. -/
theorem cyclicModuleReductionHom_eq (q : M →ₗ[R] S) (m : M) (hm : q m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton R M m))
    (x : R ⧸ cyclicModuleIdeal m) :
    cyclicModuleReductionHom q m hm x = q (cyclicModuleQuotientEquiv m hgen x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [map_smul, hm, Algebra.smul_def]

/-- Relative flatness passes through the cyclic quotient, without imposing
flatness over the presentation ring. -/
theorem cyclicModuleQuotient_flat {A' : Type u} [CommRing A'] [Algebra A' R]
    [Module A' M] [IsScalarTower A' R M] [Module.Flat A' M]
    (m : M) (hm : Function.Surjective (LinearMap.toSpanSingleton R M m)) :
    Module.Flat A' (R ⧸ cyclicModuleIdeal m) :=
  Module.Flat.of_linearEquiv ((cyclicModuleQuotientEquiv m hm).restrictScalars A')

/-- Starting with reduction data, one obtains an explicit kernel quotient
flat over the original base. The witness is proved here, not required as input. -/
theorem exists_flat_cyclic_quotient_of_reduction
    {A' : Type u} [CommRing A'] [Algebra A' R]
    [Module A' M] [IsScalarTower A' R M] [Module.Flat A' M]
    (I : Ideal R) (hI : IsNilpotent I)
    (q : M →ₗ[R] S) (hq : Function.Surjective q)
    (hqker : LinearMap.ker q = I • ⊤)
    (hS : Function.Surjective (algebraMap R S)) :
    ∃ m : M, q m = 1 ∧
      ∃ hm : Function.Surjective (LinearMap.toSpanSingleton R M m),
        Module.Flat A' (R ⧸ cyclicModuleIdeal m) := by
  obtain ⟨m, hm, hgen⟩ := exists_cyclic_generator_of_reduction I hI q hq hqker hS
  exact ⟨m, hm, hgen, cyclicModuleQuotient_flat m hgen⟩

/-! ### From a module lift to an algebra lift

The maps in this subsection are attached to the supplied reduction map and
base-change equivalence.  In particular, the quotient ideal is the kernel of
the displayed cyclic map; it is not chosen from an existence assertion.
-/

section CyclicAlgebraLift

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra Algebra.toModule

variable {Ap A Pp S Mp : Type u}
  [CommRing Ap] [CommRing A] [CommRing Pp] [CommRing S]
  [Algebra Ap A] [Algebra Ap Pp] [Algebra Ap S]
  [Algebra Pp S] [Algebra A S]
  [AddCommGroup Mp] [Module Pp Mp] [Module Ap Mp]
  [IsScalarTower Ap Pp Mp] [IsScalarTower Ap Pp S]
  [IsScalarTower Ap A S]

/-- The canonical algebra map associated to a cyclic module and its reduction.
The commutation equivalence only changes the order of the tensor factors. -/
noncomputable def cyclicBaseChangeAlgHom
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1) :
    TensorProduct Ap A (Pp ⧸ cyclicModuleIdeal m) →ₐ[A] S := by
  let f : TensorProduct Ap A (Pp ⧸ cyclicModuleIdeal m) →ₐ[A] S :=
    Algebra.TensorProduct.lift (Algebra.ofId A S)
      ((cyclicModuleReductionHom q m hm).restrictScalars Ap)
      (fun _ _ => Commute.all _ _)
  exact f

@[simp]
theorem cyclicBaseChangeAlgHom_tmul
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1) (r : Pp) (a : A) :
    cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (Pp := Pp) (S := S) (Mp := Mp) q m hm
        (TensorProduct.tmul Ap a (Ideal.Quotient.mk (cyclicModuleIdeal m) r)) =
      algebraMap Pp S r * algebraMap A S a := by
  simp [cyclicBaseChangeAlgHom]
  rw [mul_comm]

/-- Bijectivity of the fixed canonical map.  The named proposition is the
only proof input used by the algebra equivalence below; no arbitrary
equivalence is selected. -/
theorem cyclicBaseChangeAlgHom_bijective
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1)
    (hsurjP : Function.Surjective (algebraMap Pp S))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e : (TensorProduct Ap Mp A) ≃ₗ[Ap] S)
    (hcompat : ∀ x : Mp, e (TensorProduct.tmul Ap x (1 : A)) = q x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m)) :
    Function.Bijective (cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (Pp := Pp) (S := S) (Mp := Mp) q m hm) := by
  have he (x : Mp) (a : A) : e (TensorProduct.tmul Ap x a) =
      q x * algebraMap A S a := by
    obtain ⟨s, rfl⟩ := hsurjA a
    calc
      e (TensorProduct.tmul Ap x (algebraMap Ap A s)) =
          e (s • TensorProduct.tmul Ap x (1 : A)) := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      _ = s • q x := by rw [map_smul, hcompat]
      _ = q x * algebraMap A S (algebraMap Ap A s) := by
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply Ap A S]
        exact mul_comm _ _
  let E : TensorProduct Ap A (Pp ⧸ cyclicModuleIdeal m) ≃ₗ[Ap] S :=
    ((_root_.TensorProduct.congr (LinearEquiv.refl Ap A)
      ((cyclicModuleQuotientEquiv m hgen).restrictScalars Ap)).trans
        (_root_.TensorProduct.comm Ap A Mp)).trans e
  have hEq : ∀ z, cyclicBaseChangeAlgHom (Ap := Ap) (A := A) q m hm z = E z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
    | tmul a d =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
      change cyclicBaseChangeAlgHom (Ap := Ap) (A := A) q m hm
        (TensorProduct.tmul Ap a (Ideal.Quotient.mk (cyclicModuleIdeal m) r)) =
        e (TensorProduct.tmul Ap (r • m) a)
      rw [cyclicBaseChangeAlgHom_tmul, he, map_smul, hm, Algebra.smul_def, mul_one]
  have hf : (cyclicBaseChangeAlgHom (Ap := Ap) (A := A) q m hm : _ → S) =
      (E : _ → S) := funext hEq
  rw [hf]
  exact E.bijective

/- The inverse is obtained from the specified canonical map and its named
bijectivity theorem. -/
noncomputable def cyclicBaseChangeAlgEquiv
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1)
    (hsurjP : Function.Surjective (algebraMap Pp S))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e : (TensorProduct Ap Mp A) ≃ₗ[Ap] S)
    (hcompat : ∀ x : Mp, e (TensorProduct.tmul Ap x (1 : A)) = q x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m)) :
    TensorProduct Ap A (Pp ⧸ cyclicModuleIdeal m) ≃ₐ[A] S :=
  AlgEquiv.ofBijective (R := A) (cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (Pp := Pp) (S := S) (Mp := Mp) q m hm)
    (cyclicBaseChangeAlgHom_bijective q m hm hsurjP hsurjA e hcompat hgen)

@[simp]
theorem cyclicBaseChangeAlgEquiv_toAlgHom
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1)
    (hsurjP : Function.Surjective (algebraMap Pp S))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e : (TensorProduct Ap Mp A) ≃ₗ[Ap] S)
    (hcompat : ∀ x : Mp, e (TensorProduct.tmul Ap x (1 : A)) = q x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m)) :
    (cyclicBaseChangeAlgEquiv q m hm hsurjP hsurjA e hcompat hgen).toAlgHom =
      cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (Pp := Pp) (S := S) (Mp := Mp) q m hm := rfl

@[simp]
theorem cyclicBaseChangeAlgEquiv_tmul
    (q : Mp →ₗ[Pp] S) (m : Mp) (hm : q m = 1)
    (hsurjP : Function.Surjective (algebraMap Pp S))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e : (TensorProduct Ap Mp A) ≃ₗ[Ap] S)
    (hcompat : ∀ x : Mp, e (TensorProduct.tmul Ap x (1 : A)) = q x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m))
    (r : Pp) (a : A) :
    cyclicBaseChangeAlgEquiv q m hm hsurjP hsurjA e hcompat hgen
        (TensorProduct.tmul Ap a (Ideal.Quotient.mk (cyclicModuleIdeal m) r)) =
      algebraMap Pp S r * algebraMap A S a := by
  simp [cyclicBaseChangeAlgEquiv]

/-/ Starting with an actual module lift, this packages the quotient algebra,
its relative flatness, and the canonical algebra base-change equivalence. -/
theorem exists_flat_cyclic_algebra_lift_of_baseChange
    [Module.Flat Ap Mp]
    (I : Ideal Pp) (hI : IsNilpotent I)
    (q : Mp →ₗ[Pp] S) (hq : Function.Surjective q)
    (hqker : LinearMap.ker q = I • ⊤)
    (hsurjP : Function.Surjective (algebraMap Pp S))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e : (TensorProduct Ap Mp A) ≃ₗ[Ap] S)
    (hcompat : ∀ x : Mp, e (TensorProduct.tmul Ap x (1 : A)) = q x) :
    ∃ (m : Mp), q m = 1 ∧
      ∃ hm : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m),
        Module.Flat Ap (Pp ⧸ cyclicModuleIdeal m) ∧
          Nonempty (TensorProduct Ap A (Pp ⧸ cyclicModuleIdeal m) ≃ₐ[A] S) := by
  obtain ⟨m, hm, hgen⟩ := exists_cyclic_generator_of_reduction I hI q hq hqker hsurjP
  refine ⟨m, hm, hgen, cyclicModuleQuotient_flat m hgen, ?_⟩
  exact ⟨cyclicBaseChangeAlgEquiv q m hm hsurjP hsurjA e hcompat hgen⟩

end CyclicAlgebraLift

end CyclicReduction

/-! ### Cyclic algebra lifts over a completed presentation

This is the completion-specialized facade for the preceding cyclic quotient
construction.  The completion comparison is the canonical one supplied by
`completionTensorEquiv`; no comparison equivalence is taken as input.
-/

section CompletionAlgebraLift

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra Algebra.toModule

variable {Ap A P B Qp Mp : Type u}
  [CommRing Ap] [CommRing A] [CommRing P] [CommRing B] [CommRing Qp]
  [AddCommGroup Mp]
  [Algebra Ap A] [Algebra Ap Qp] [Algebra Ap P] [Algebra A P]
  [Algebra P B] [Algebra A B]
  [Module Qp Mp] [Module Ap Mp]
  [IsScalarTower Ap Qp Mp]

abbrev completionPresentation (P B : Type u) [CommRing P] [CommRing B]
    [Algebra P B] (b : Ideal B) : Type u :=
  TensorProduct P (AdicCompletion (b.comap (algebraMap P B)) P) B

variable (b : Ideal B) (hsurj : Function.Surjective (algebraMap P B))
  [IsNoetherianRing P]
  [Algebra Qp (completionPresentation P B b)]
  [IsScalarTower Ap Qp (completionPresentation P B b)]
  [IsScalarTower Ap A (completionPresentation P B b)]
  [IsScalarTower A P (completionPresentation P B b)]
  [IsScalarTower A P (AdicCompletion b B)]

noncomputable def completionCyclicBaseChangeAlgEquiv
    (q₀ : Mp →ₗ[Qp] completionPresentation P B b) (m : Mp) (hm : q₀ m = 1)
    (hsurjQ : Function.Surjective (algebraMap Qp (completionPresentation P B b)))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e₀ : TensorProduct Ap Mp A ≃ₗ[Ap] completionPresentation P B b)
    (hcompat₀ : ∀ x : Mp, e₀ (TensorProduct.tmul Ap x (1 : A)) = q₀ x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Qp Mp m)) :
    TensorProduct Ap A (Qp ⧸ cyclicModuleIdeal m) ≃ₐ[A] AdicCompletion b B :=
  (cyclicBaseChangeAlgEquiv q₀ m hm hsurjQ hsurjA e₀ hcompat₀ hgen).trans
    ((completionTensorEquiv (P := P) b hsurj).restrictScalars A)

@[simp]
theorem completionCyclicBaseChangeAlgEquiv_tmul
    (q₀ : Mp →ₗ[Qp] completionPresentation P B b) (m : Mp) (hm : q₀ m = 1)
    (hsurjQ : Function.Surjective (algebraMap Qp (completionPresentation P B b)))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e₀ : TensorProduct Ap Mp A ≃ₗ[Ap] completionPresentation P B b)
    (hcompat₀ : ∀ x : Mp, e₀ (TensorProduct.tmul Ap x (1 : A)) = q₀ x)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Qp Mp m))
    (r : Qp) (a : A) :
    completionCyclicBaseChangeAlgEquiv b hsurj q₀ m hm hsurjQ hsurjA e₀ hcompat₀ hgen
        (TensorProduct.tmul Ap a (Ideal.Quotient.mk (cyclicModuleIdeal m) r)) =
      completionTensorMap (P := P) b
        (algebraMap Qp (completionPresentation P B b) r * algebraMap A (completionPresentation P B b) a) := by
  unfold completionCyclicBaseChangeAlgEquiv
  rw [AlgEquiv.trans_apply, cyclicBaseChangeAlgEquiv_tmul]
  rfl

theorem exists_flat_cyclic_algebra_lift_of_completion
    [Module.Flat Ap Mp]
    (I : Ideal Qp) (hI : IsNilpotent I)
    (q₀ : Mp →ₗ[Qp] completionPresentation P B b) (hq : Function.Surjective q₀)
    (hqker : LinearMap.ker q₀ = I • ⊤)
    (hsurjQ : Function.Surjective (algebraMap Qp (completionPresentation P B b)))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (e₀ : TensorProduct Ap Mp A ≃ₗ[Ap] completionPresentation P B b)
    (hcompat₀ : ∀ x : Mp, e₀ (TensorProduct.tmul Ap x (1 : A)) = q₀ x) :
    ∃ m : Mp, ∃ hm : q₀ m = 1,
      ∃ hgen : Function.Surjective (LinearMap.toSpanSingleton Qp Mp m),
        Module.Flat Ap (Qp ⧸ cyclicModuleIdeal m) ∧
          ∀ (r : Qp) (a : A),
            completionCyclicBaseChangeAlgEquiv b hsurj q₀ m hm hsurjQ hsurjA e₀ hcompat₀ hgen
                (TensorProduct.tmul Ap a (Ideal.Quotient.mk (cyclicModuleIdeal m) r)) =
              completionTensorMap (P := P) b
                (algebraMap Qp (completionPresentation P B b) r *
                  algebraMap A (completionPresentation P B b) a) := by
  obtain ⟨m, hm, hgen⟩ :=
    exists_cyclic_generator_of_reduction I hI q₀ hq hqker hsurjQ
  refine ⟨m, hm, hgen, cyclicModuleQuotient_flat m hgen, ?_⟩
  intro r a
  exact completionCyclicBaseChangeAlgEquiv_tmul b hsurj q₀ m hm hsurjQ hsurjA e₀ hcompat₀ hgen r a

end CompletionAlgebraLift

/-! ### Reduction extracted from a module lift -/

section ModuleLiftApplication

open scoped TensorProduct Algebra.TensorProduct.Right

variable {Ap A Pp P B Mp : Type u}
  [CommRing Ap] [CommRing A] [CommRing Pp] [CommRing P] [CommRing B]
  [Algebra Ap A] [Algebra Ap Pp] [Algebra Ap P] [Algebra A P] [Algebra Pp P]
  [IsScalarTower Ap A P] [IsScalarTower Ap Pp P]
  [Algebra P B] [Algebra A B] [Algebra Ap B] [Algebra Pp B]
  [IsScalarTower A P B] [IsScalarTower Ap A B] [IsScalarTower Ap Pp B]
  [IsScalarTower Pp P B] [IsScalarTower Ap P B]
  [AddCommGroup Mp] [Module Pp Mp] [Module Ap Mp] [IsScalarTower Ap Pp Mp]

/-- The reduction ideal is fixed by the base ring quotient. -/
def moduleLiftReductionIdeal : Ideal Pp :=
  (RingHom.ker (algebraMap Ap A)).map (algebraMap Ap Pp)

/-- Reduction sends `x` to the image of `1 ⊗ x` under the actual module
identification. Its linearity uses the presentation action, not extra data. -/
noncomputable def moduleLiftReduction
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) : Mp →ₗ[Pp] B where
  toFun x := e (TensorProduct.tmul Pp (1 : P) x)
  map_add' x y := by simp [TensorProduct.tmul_add]
  map_smul' r x := by
    rw [RingHom.id_apply, TensorProduct.tmul_smul]
    exact (e.restrictScalars Pp).map_smul r _

@[simp]
theorem moduleLiftReduction_apply
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) (x : Mp) :
    moduleLiftReduction e x = e (TensorProduct.tmul Pp (1 : P) x) := rfl

/-- Base change by a surjective ring map is a quotient on every module. -/
theorem moduleLiftReduction_surjective
    (hsurjP : Function.Surjective (algebraMap Pp P))
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) :
    Function.Surjective (moduleLiftReduction e) := by
  exact e.surjective.comp (_root_.TensorProduct.mk_surjective (R := Pp) (S := P) (M := Mp) hsurjP)

/-- The kernel formula for the actual reduction. The hypothesis identifies
the presentation kernel with the extension of the base kernel. -/
theorem moduleLiftReduction_ker
    (hsurjP : Function.Surjective (algebraMap Pp P))
    (hkerP : RingHom.ker (algebraMap Pp P) = moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := Pp))
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) :
    LinearMap.ker (moduleLiftReduction e) =
      moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := Pp) • (⊤ : Submodule Pp Mp) := by
  let c := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Pp P) hsurjP).toLinearEquiv
  let t := _root_.TensorProduct.congr c (LinearEquiv.refl Pp Mp)
  have ht (x : Mp) : t (TensorProduct.tmul Pp (1 : Pp ⧸ RingHom.ker
      (algebraMap Pp P)) x) = TensorProduct.tmul Pp (1 : P) x := by
    have hc : c 1 = 1 := (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId Pp P) hsurjP).map_one
    change TensorProduct.tmul Pp (c 1) x = TensorProduct.tmul Pp (1 : P) x
    rw [hc]
  rw [← hkerP]
  ext x
  change e (TensorProduct.tmul Pp (1 : P) x) = 0 ↔ _
  rw [← e.map_zero, e.injective.eq_iff, ← ht x, ← t.map_zero, t.injective.eq_iff]
  exact SetLike.ext_iff.mp (LinearMap.ker_tensorProductMk
    (Q := Mp) (I := RingHom.ker (algebraMap Pp P))) x

/-- Nilpotence of the fixed reduction ideal needs no finiteness hypothesis. -/
theorem moduleLiftReductionIdeal_nilpotent
    (hker : IsNilpotent (RingHom.ker (algebraMap Ap A))) :
    IsNilpotent (moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := Pp)) := by
  obtain ⟨n, hn⟩ := hker
  refine ⟨n, ?_⟩
  simp [moduleLiftReductionIdeal, ← Ideal.map_pow, hn]

variable [Algebra.IsPushout Ap A Pp P]

theorem presentationReduction_surjective
    (hsurjA : Function.Surjective (algebraMap Ap A)) :
    Function.Surjective (algebraMap Pp P) := by
  have h := (Algebra.IsPushout.equiv Ap A Pp P).surjective.comp
    (Algebra.TensorProduct.includeRight_surjective Pp hsurjA)
  simpa only [Function.comp_def, Algebra.TensorProduct.includeRight_apply,
    Algebra.IsPushout.equiv_tmul, map_one, one_mul] using h

theorem presentationReduction_ker
    (hsurjA : Function.Surjective (algebraMap Ap A)) :
    RingHom.ker (algebraMap Pp P) =
      moduleLiftReductionIdeal (Ap := Ap) (A := A) := by
  let c := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Ap A) hsurjA).toLinearEquiv
  let t := _root_.TensorProduct.congr c (LinearEquiv.refl Ap Pp)
  let v := (Algebra.IsPushout.equiv Ap A Pp P).toLinearEquiv.restrictScalars Ap
  have ht (x : Pp) : v (t (TensorProduct.tmul Ap
      (1 : Ap ⧸ RingHom.ker (algebraMap Ap A)) x)) = algebraMap Pp P x := by
    have hc : c 1 = 1 := (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId Ap A) hsurjA).map_one
    change Algebra.IsPushout.equiv Ap A Pp P (TensorProduct.tmul Ap (c 1) x) = _
    rw [hc, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  ext x
  change algebraMap Pp P x = 0 ↔
    x ∈ ((RingHom.ker (algebraMap Ap A)).map (algebraMap Ap Pp)).restrictScalars Ap
  rw [← Ideal.smul_top_eq_map, ← ht x, ← v.map_zero, v.injective.eq_iff,
    ← t.map_zero, t.injective.eq_iff]
  exact SetLike.ext_iff.mp (LinearMap.ker_tensorProductMk
    (Q := Pp) (I := RingHom.ker (algebraMap Ap A))) x

/-- The standard tensor cancellation converts the original presentation
module reduction into reduction along the base ring itself. -/
noncomputable def moduleLiftBaseChangeEquiv
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) : TensorProduct Ap Mp A ≃ₗ[Ap] B :=
  (_root_.TensorProduct.comm Ap Mp A).trans
    (((Algebra.IsPushout.cancelBaseChange Ap A Pp P Mp).symm.restrictScalars Ap).trans
      (e.restrictScalars Ap))

@[simp]
theorem moduleLiftBaseChangeEquiv_tmul
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) (x : Mp) (a : A) :
    moduleLiftBaseChangeEquiv e (TensorProduct.tmul Ap x a) =
      e (TensorProduct.tmul Pp (algebraMap A P a) x) := by
  simp [moduleLiftBaseChangeEquiv]

/-- The factor order and the `A`-algebra action required by `existsFlatLift`.
Its forward map is exactly the cyclic reduction after tensor commutation. -/
noncomputable def moduleLiftCyclicAlgEquiv
    (e : TensorProduct Pp P Mp ≃ₗ[P] B)
    (hsurjP : Function.Surjective (algebraMap Pp B))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m)) :
    TensorProduct Ap (Pp ⧸ cyclicModuleIdeal m) A ≃ₐ[A] B :=
  (Algebra.TensorProduct.commRight Ap A (Pp ⧸ cyclicModuleIdeal m)).symm.trans
    (cyclicBaseChangeAlgEquiv (moduleLiftReduction e) m hm hsurjP hsurjA
      (moduleLiftBaseChangeEquiv e) (by intro x; simp) hgen)

@[simp]
theorem moduleLiftCyclicAlgEquiv_toAlgHom
    (e : TensorProduct Pp P Mp ≃ₗ[P] B)
    (hsurjP : Function.Surjective (algebraMap Pp B))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m)) :
    (moduleLiftCyclicAlgEquiv e hsurjP hsurjA m hm hgen).toAlgHom =
      (cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (moduleLiftReduction e) m hm).comp
        (Algebra.TensorProduct.commRight Ap A (Pp ⧸ cyclicModuleIdeal m)).symm.toAlgHom := rfl

@[simp]
theorem moduleLiftCyclicAlgEquiv_tmul
    (e : TensorProduct Pp P Mp ≃ₗ[P] B)
    (hsurjP : Function.Surjective (algebraMap Pp B))
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton Pp Mp m))
    (d : Pp ⧸ cyclicModuleIdeal m) (a : A) :
    moduleLiftCyclicAlgEquiv e hsurjP hsurjA m hm hgen
      (TensorProduct.tmul Ap d a) =
        cyclicModuleReductionHom (moduleLiftReduction e) m hm d * algebraMap A B a := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
  simp [moduleLiftCyclicAlgEquiv]

/-- The full conversion: the unit lift and cyclic generation are obtained
inside the proof; the output algebra is the actual kernel quotient. -/
theorem existsFlatLift_of_presentationModuleReduction [Module.Flat Ap Mp]
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hsurjP : Function.Surjective (algebraMap Pp P))
    (hkerP : RingHom.ker (algebraMap Pp P) = moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := Pp))
    (hsurjB : Function.Surjective (algebraMap P B))
    (e : TensorProduct Pp P Mp ≃ₗ[P] B) : existsFlatLift Ap A B := by
  have hPB : Function.Surjective (algebraMap Pp B) := by
    rw [IsScalarTower.algebraMap_eq Pp P B]
    exact hsurjB.comp hsurjP
  obtain ⟨m, hm, hgen⟩ := exists_cyclic_generator_of_reduction
    (moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := Pp))
    (moduleLiftReductionIdeal_nilpotent hkerA)
    (moduleLiftReduction e) (moduleLiftReduction_surjective hsurjP e)
    (moduleLiftReduction_ker hsurjP hkerP e) hPB
  exact ⟨Pp ⧸ cyclicModuleIdeal m, inferInstance, inferInstance,
    cyclicModuleQuotient_flat m hgen,
    ⟨moduleLiftCyclicAlgEquiv e hPB hsurjA m hm hgen⟩⟩

/-- Identity on tensor factors, accounting for `ModuleCat.extendScalars`'s
explicit restriction-of-scalars wrapper on the left factor. -/
noncomputable def moduleLiftExtendScalarsEquiv (N : ModuleCat.{u} Pp) :
    TensorProduct Pp P N ≃ₗ[P] (ModuleCat.extendScalars (algebraMap Pp P)).obj N := by
  let T := (ModuleCat.restrictScalars (algebraMap Pp P)).obj (ModuleCat.of P P)
  letI : IsScalarTower Pp P T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : P ≃ₗ[P] T := LinearEquiv.refl P P
  exact _root_.TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl Pp N)

/-- Application to the library's original module-lift predicate. We unpack
its actual module, relative flatness, and extension-of-scalars isomorphism. -/
theorem existsFlatLift_of_presentationModuleLift
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hsurjB : Function.Surjective (algebraMap P B))
    (h : CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap Pp
      (ModuleCat.of P B)) : existsFlatLift Ap A B := by
  obtain ⟨M', hflat, ⟨i⟩⟩ := h
  letI : Module Ap M' := Module.compHom M' (algebraMap Ap Pp)
  letI : IsScalarTower Ap Pp M' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module.Flat Ap M' := hflat
  exact existsFlatLift_of_presentationModuleReduction (Mp := M') (Pp := Pp) hsurjA hkerA
    (presentationReduction_surjective hsurjA) (presentationReduction_ker hsurjA) hsurjB ((moduleLiftExtendScalarsEquiv M').trans i.toLinearEquiv)

end ModuleLiftApplication

section PolynomialModuleLift

open scoped TensorProduct Algebra.TensorProduct.Right
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
  [Algebra Ap A] [Algebra A B]

/-- Actual finite polynomial presentation. The `P' → P` map is coefficient
reduction, and its base-change identification is mathlib's polynomial tensor
comparison. No reduction map or quotient-algebra equivalence is requested. -/
theorem existsFlatLift_of_polynomialModuleLift (n : ℕ)
    (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (h : letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
        (MvPolynomial (Fin n) Ap) (ModuleCat.of (MvPolynomial (Fin n) A) B)) :
    existsFlatLift Ap A B := by
  letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
  letI : IsScalarTower A (MvPolynomial (Fin n) A) B := IsScalarTower.of_algHom f
  letI : Algebra Ap B := ((algebraMap A B).comp (algebraMap Ap A)).toAlgebra
  letI : IsScalarTower Ap A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (MvPolynomial (Fin n) Ap) B :=
    ((algebraMap (MvPolynomial (Fin n) A) B).comp
      (algebraMap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A))).toAlgebra
  letI : IsScalarTower (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower Ap (MvPolynomial (Fin n) A) B :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply Ap A (MvPolynomial (Fin n) A),
        ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) B]
      rfl
  letI : IsScalarTower Ap (MvPolynomial (Fin n) Ap) B :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) Ap)
        (MvPolynomial (Fin n) A) B,
        ← IsScalarTower.algebraMap_apply Ap (MvPolynomial (Fin n) Ap)
          (MvPolynomial (Fin n) A),
        ← IsScalarTower.algebraMap_apply Ap (MvPolynomial (Fin n) A) B]
  exact existsFlatLift_of_presentationModuleLift hsurjA hkerA hf h

/-- A flat algebra lift induces a lift of the polynomial presentation module.

The polynomial variables are lifted through the nilpotent reduction of the
flat algebra lift; the resulting action is the one whose extension of scalars
is the given presentation map.  The construction uses the finite polynomial
presentation and the nilpotent Nakayama argument, so the reduction data are
part of the proposition rather than hidden in a chosen object. -/
theorem exists_finite_polynomialModuleLift_of_existsFlatLift
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hB : existsFlatLift Ap A B) :
    letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
    ∃ M' : ModuleCat.{u} (MvPolynomial (Fin n) Ap),
      Module.Finite (MvPolynomial (Fin n) Ap) M' ∧
      Module.Flat Ap ((ModuleCat.restrictScalars
        (algebraMap Ap (MvPolynomial (Fin n) Ap))).obj M') ∧
      CategoryTheory.IsIsomorphic
        ((ModuleCat.extendScalars (algebraMap (MvPolynomial (Fin n) Ap)
          (MvPolynomial (Fin n) A))).obj M')
        (ModuleCat.of (MvPolynomial (Fin n) A) B) := by
  classical
  obtain ⟨Bp, hring, halg, hflat, ⟨e⟩⟩ := hB
  letI := hring
  letI := halg
  letI := hflat
  letI : Algebra Ap B := ((algebraMap A B).comp (algebraMap Ap A)).toAlgebra
  letI : IsScalarTower Ap A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q : Bp →ₐ[Ap] B :=
    (e.toAlgHom.restrictScalars Ap).comp
      (Algebra.TensorProduct.includeLeft : Bp →ₐ[Ap] TensorProduct Ap Bp A)
  have hq : Function.Surjective q :=
    e.surjective.comp (Algebra.TensorProduct.includeLeft_surjective Ap Bp hsurjA)
  choose x hx using fun i : Fin n => hq (f (MvPolynomial.X i))
  let g : MvPolynomial (Fin n) Ap →ₐ[Ap] Bp := MvPolynomial.aeval x
  have hcomm (r : MvPolynomial (Fin n) Ap) :
      q (g r) = f (algebraMap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) r) := by
    have heq : q.comp g = (f.restrictScalars Ap).comp
        (IsScalarTower.toAlgHom Ap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A)) := by
      ext i
      simpa [g] using hx i
    exact DFunLike.congr_fun heq r
  letI : Algebra (MvPolynomial (Fin n) Ap) Bp := g.toRingHom.toAlgebra
  letI : IsScalarTower Ap (MvPolynomial (Fin n) Ap) Bp := IsScalarTower.of_algHom g
  letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
  letI : IsScalarTower A (MvPolynomial (Fin n) A) B := IsScalarTower.of_algHom f
  let hred := presentationReduction_surjective
    (Pp := MvPolynomial (Fin n) Ap) (P := MvPolynomial (Fin n) A) hsurjA
  let c := (Algebra.IsPushout.cancelBaseChange Ap A
    (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) Bp).restrictScalars Ap |>.trans
      ((_root_.TensorProduct.comm Ap A Bp).trans (e.toLinearEquiv.restrictScalars Ap))
  have hc (y : Bp) : c (TensorProduct.tmul (MvPolynomial (Fin n) Ap)
      (1 : MvPolynomial (Fin n) A) y) = q y := by
    simp [c, q, Algebra.TensorProduct.includeLeft_apply]
  let d : TensorProduct (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) Bp
      ≃ₗ[MvPolynomial (Fin n) A] B :=
    { c.toAddEquiv with
      map_smul' := by
        intro r z
        obtain ⟨s, rfl⟩ := hred r
        obtain ⟨y, rfl⟩ := _root_.TensorProduct.mk_surjective _ _ _ hred z
        change c ((algebraMap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) s) •
          TensorProduct.tmul (MvPolynomial (Fin n) Ap) (1 : MvPolynomial (Fin n) A) y) = _
        rw [IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) A) s,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul, hc]
        change q (s • y) =
          (algebraMap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) s) •
            c (TensorProduct.tmul (MvPolynomial (Fin n) Ap) (1 : MvPolynomial (Fin n) A) y)
        rw [hc]
        change q (g s * y) = f (algebraMap (MvPolynomial (Fin n) Ap)
          (MvPolynomial (Fin n) A) s) * q y
        rw [map_mul, hcomm] }
  letI : Algebra (MvPolynomial (Fin n) Ap) B :=
    ((algebraMap (MvPolynomial (Fin n) A) B).comp
      (algebraMap (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A))).toAlgebra
  letI : IsScalarTower (MvPolynomial (Fin n) Ap) (MvPolynomial (Fin n) A) B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower Ap (MvPolynomial (Fin n) A) B :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply Ap A (MvPolynomial (Fin n) A),
        ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) B]
      rfl
  letI : IsScalarTower Ap (MvPolynomial (Fin n) Ap) B :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) Ap)
        (MvPolynomial (Fin n) A) B,
        ← IsScalarTower.algebraMap_apply Ap (MvPolynomial (Fin n) Ap)
          (MvPolynomial (Fin n) A),
        ← IsScalarTower.algebraMap_apply Ap (MvPolynomial (Fin n) A) B]
  have hgen := cyclic_surjective_of_reduction
    (moduleLiftReductionIdeal (Ap := Ap) (A := A) (Pp := MvPolynomial (Fin n) Ap))
    (moduleLiftReductionIdeal_nilpotent hkerA) (moduleLiftReduction d)
    (moduleLiftReduction_ker hred (presentationReduction_ker hsurjA) d)
    (hf.comp hred) (1 : Bp) (by
      change c (TensorProduct.tmul (MvPolynomial (Fin n) Ap)
        (1 : MvPolynomial (Fin n) A) (1 : Bp)) = 1
      rw [hc, map_one])
  have hg : Function.Surjective (algebraMap (MvPolynomial (Fin n) Ap) Bp) := by
    intro y
    obtain ⟨r, hr⟩ := hgen y
    exact ⟨r, by simpa only [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] using hr⟩
  have hfinite : Module.Finite (MvPolynomial (Fin n) Ap) Bp :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial (Fin n) Ap) Bp) hg
  refine ⟨ModuleCat.of (MvPolynomial (Fin n) Ap) Bp, hfinite, ?_, ⟨?_⟩⟩
  · let t : ((ModuleCat.restrictScalars
        (algebraMap Ap (MvPolynomial (Fin n) Ap))).obj
        (ModuleCat.of (MvPolynomial (Fin n) Ap) Bp)) ≃ₗ[Ap] Bp :=
      { AddEquiv.refl Bp with
        map_smul' := fun r y => by
          change algebraMap Ap (MvPolynomial (Fin n) Ap) r • (show Bp from y) =
            r • (show Bp from y)
          exact IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) Ap) r (show Bp from y) }
    exact Module.Flat.of_linearEquiv t
  · exact ((moduleLiftExtendScalarsEquiv
      (P := MvPolynomial (Fin n) A) (ModuleCat.of (MvPolynomial (Fin n) Ap) Bp)).symm.trans d).toModuleIso

/-- Forgetting finite generation gives the original module-lift predicate. -/
theorem polynomialModuleLift_of_existsFlatLift
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hB : existsFlatLift Ap A B) :
    letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
      (MvPolynomial (Fin n) Ap) (ModuleCat.of (MvPolynomial (Fin n) A) B) := by
  obtain ⟨M', _, hflat, he⟩ :=
    exists_finite_polynomialModuleLift_of_existsFlatLift n f hf hsurjA hkerA hB
  exact ⟨M', hflat, he⟩

/-- The polynomial presentation and algebra lift formulations are equivalent. -/
theorem existsFlatLift_iff_polynomialModuleLift
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A))) :
    existsFlatLift Ap A B ↔
      (letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
       CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
         (MvPolynomial (Fin n) Ap) (ModuleCat.of (MvPolynomial (Fin n) A) B)) := by
  constructor
  · intro hB
    exact polynomialModuleLift_of_existsFlatLift n f hf hsurjA hkerA hB
  · intro h
    exact existsFlatLift_of_polynomialModuleLift n f hf hsurjA hkerA h

end PolynomialModuleLift

section CompletedModuleLiftApplication

open scoped TensorProduct Algebra.TensorProduct.Right

variable {Ap A Pp P B : Type u}
  [CommRing Ap] [CommRing A] [CommRing Pp] [CommRing P] [CommRing B]
  [Algebra Ap A] [Algebra Ap Pp] [Algebra Ap P] [Algebra A P] [Algebra Pp P]
  [IsScalarTower Ap A P] [IsScalarTower Ap Pp P]
  [Algebra P B] [Algebra A B] [IsScalarTower A P B]
  [Algebra.IsPushout Ap A Pp P] [IsNoetherianRing Pp] [IsNoetherianRing P]

/-- The actual completed presentation source, with the inverse-image ideal. -/
abbrev completedLiftSource (p : Ideal P) :=
  AdicCompletion (p.comap (algebraMap Pp P)) Pp

/-- The specified coefficient reduction on completed presentation rings. -/
noncomputable def completedLiftReduction (p : Ideal P) :
    completedLiftSource (Pp := Pp) p →ₐ[Pp] AdicCompletion p P :=
  completionMap (P := Pp) p

variable (p : Ideal P)

noncomputable local instance : Algebra (completedLiftSource (Pp := Pp) p) (AdicCompletion p P) :=
  (completedLiftReduction p).toRingHom.toAlgebra

local instance : IsScalarTower Pp (completedLiftSource (Pp := Pp) p) (AdicCompletion p P) :=
  IsScalarTower.of_algHom (completedLiftReduction p)

local instance : IsScalarTower Ap (completedLiftSource (Pp := Pp) p) (AdicCompletion p P) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply Ap Pp (completedLiftSource (Pp := Pp) p),
      ← IsScalarTower.algebraMap_apply Pp (completedLiftSource (Pp := Pp) p)
        (AdicCompletion p P),
      ← IsScalarTower.algebraMap_apply Ap Pp (AdicCompletion p P)]

/-- Completion commutes with the specified surjective base change. This is a
property of the fixed completion map, rather than a chosen comparison object. -/
theorem completedLiftReduction_isPushout
    (hsurjA : Function.Surjective (algebraMap Ap A)) :
    Algebra.IsPushout Ap A (completedLiftSource (Pp := Pp) p) (AdicCompletion p P) := by
  let Qp := completedLiftSource (Pp := Pp) p
  have hsurjP : Function.Surjective (algebraMap Pp P) :=
    presentationReduction_surjective (Ap := Ap) (A := A) hsurjA
  let E : TensorProduct Ap A Qp ≃ₗ[Ap] AdicCompletion p P :=
    ((Algebra.IsPushout.cancelBaseChange Ap A Pp P Qp).symm.restrictScalars Ap).trans
      (((_root_.TensorProduct.comm Pp P Qp).restrictScalars Ap).trans
        ((completionTensorEquiv (P := Pp) p hsurjP).toLinearEquiv.restrictScalars Ap))
  constructor
  apply IsTensorProduct.of_equiv E
  intro a q
  change completionTensorEquiv (P := Pp) p hsurjP
    (_root_.TensorProduct.comm Pp P Qp
      ((Algebra.IsPushout.cancelBaseChange Ap A Pp P Qp).symm
        (TensorProduct.tmul Ap a q))) = a • completedLiftReduction p q
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, _root_.TensorProduct.comm_tmul,
    completionTensorEquiv_tmul]
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A P (AdicCompletion p P)]
  exact mul_comm _ _

variable (b : Ideal B)

/-- The completed tensor presentation is a quotient of the completed
presentation ring whenever the original presentation is surjective. -/
theorem completedTensorPresentation_surjective
    (hsurjB : Function.Surjective (algebraMap P B)) :
    Function.Surjective (algebraMap (AdicCompletion (b.comap (algebraMap P B)) P)
      (completionPresentation P B b)) :=
  Algebra.TensorProduct.includeLeft_surjective (R := P) (T := B)
    (AdicCompletion (b.comap (algebraMap P B)) P)
    (AdicCompletion (b.comap (algebraMap P B)) P) hsurjB

/-- The specified completion comparison transports a constructed lift. -/
theorem existsFlatLift_completion_of_tensorPresentation
    (hsurjB : Function.Surjective (algebraMap P B))
    (h : existsFlatLift Ap A (completionPresentation P B b)) :
    existsFlatLift Ap A (AdicCompletion b B) := by
  obtain ⟨D, hD, aD, hflat, ⟨e⟩⟩ := h
  exact ⟨D, hD, aD, hflat,
    ⟨e.trans ((completionTensorEquiv b hsurjB).restrictScalars A)⟩⟩

section ExplicitCompletedQuotient

variable {Mp : Type u} [AddCommGroup Mp]
  [Module (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) Mp]
  [Module Ap Mp]
  [IsScalarTower Ap (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) Mp]

/-- The actual kernel quotient's reduction to the prescribed completion.
Its forward map is the cyclic reduction, followed by `completionTensorMap`. -/
noncomputable def completedModuleLiftCyclicAlgEquiv
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hsurjB : Function.Surjective (algebraMap P B))
    (e : TensorProduct (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) Mp ≃ₗ[
        AdicCompletion (b.comap (algebraMap P B)) P] completionPresentation P B b)
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) Mp m)) :
    TensorProduct Ap
      ((completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) ⧸ cyclicModuleIdeal m)
      A ≃ₐ[A] AdicCompletion b B := by
  letI := completedLiftReduction_isPushout (Ap := Ap) (A := A) (Pp := Pp) (P := P)
    (b.comap (algebraMap P B)) hsurjA
  have hsurj := (completedTensorPresentation_surjective b hsurjB).comp
    (presentationReduction_surjective (Pp := completedLiftSource (Pp := Pp)
      (b.comap (algebraMap P B)))
      (P := AdicCompletion (b.comap (algebraMap P B)) P) hsurjA)
  have hsurj' : Function.Surjective (algebraMap
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (completionPresentation P B b)) := by
    rw [IsScalarTower.algebraMap_eq
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) (completionPresentation P B b)]
    exact hsurj
  exact (moduleLiftCyclicAlgEquiv e hsurj' hsurjA m hm hgen).trans
    ((completionTensorEquiv b hsurjB).restrictScalars A)

@[simp]
theorem completedModuleLiftCyclicAlgEquiv_toAlgHom
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hsurjB : Function.Surjective (algebraMap P B))
    (e : TensorProduct (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) Mp ≃ₗ[
        AdicCompletion (b.comap (algebraMap P B)) P] completionPresentation P B b)
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) Mp m)) :
    (completedModuleLiftCyclicAlgEquiv b hsurjA hsurjB e m hm hgen).toAlgHom =
      ((completionTensorEquiv b hsurjB).restrictScalars A).toAlgHom.comp
        ((cyclicBaseChangeAlgHom (Ap := Ap) (A := A) (moduleLiftReduction e) m hm).comp
          (Algebra.TensorProduct.commRight Ap A
            ((completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) ⧸
              cyclicModuleIdeal m)).symm.toAlgHom) := rfl

@[simp]
theorem completedModuleLiftCyclicAlgEquiv_tmul
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hsurjB : Function.Surjective (algebraMap P B))
    (e : TensorProduct (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) Mp ≃ₗ[
        AdicCompletion (b.comap (algebraMap P B)) P] completionPresentation P B b)
    (m : Mp) (hm : moduleLiftReduction e m = 1)
    (hgen : Function.Surjective (LinearMap.toSpanSingleton
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) Mp m))
    (d : (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) ⧸ cyclicModuleIdeal m)
    (a : A) :
    completedModuleLiftCyclicAlgEquiv b hsurjA hsurjB e m hm hgen
      (TensorProduct.tmul Ap d a) =
        completionTensorMap b (cyclicModuleReductionHom (moduleLiftReduction e) m hm d *
          algebraMap A (completionPresentation P B b) a) := by
  letI := completedLiftReduction_isPushout (Ap := Ap) (A := A) (Pp := Pp) (P := P)
    (b.comap (algebraMap P B)) hsurjA
  unfold completedModuleLiftCyclicAlgEquiv
  rw [AlgEquiv.trans_apply, moduleLiftCyclicAlgEquiv_tmul]
  rfl

end ExplicitCompletedQuotient

/-- Actual completed-presentation module lift to the prescribed completed
algebra. The original module-lift predicate is unpacked by the common
conversion; its reduction ideal and all kernel conditions are derived. -/
theorem existsFlatLift_of_completedPresentationModuleLift
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hsurjB : Function.Surjective (algebraMap P B))
    (h : CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (ModuleCat.of (AdicCompletion (b.comap (algebraMap P B)) P)
        (completionPresentation P B b))) :
    existsFlatLift Ap A (AdicCompletion b B) := by
  letI := completedLiftReduction_isPushout (Ap := Ap) (A := A) (Pp := Pp) (P := P)
    (b.comap (algebraMap P B)) hsurjA
  obtain ⟨M', hflat, ⟨i⟩⟩ := h
  letI : Module Ap M' := Module.compHom M' (algebraMap Ap
    (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))))
  letI : IsScalarTower Ap
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) M' :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module.Flat Ap M' := hflat
  let e : TensorProduct (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) M' ≃ₗ[
        AdicCompletion (b.comap (algebraMap P B)) P] completionPresentation P B b :=
    (moduleLiftExtendScalarsEquiv M').trans i.toLinearEquiv
  have hsurjQ := presentationReduction_surjective
    (Pp := completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
    (P := AdicCompletion (b.comap (algebraMap P B)) P) hsurjA
  have hsurjS : Function.Surjective (algebraMap
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (completionPresentation P B b)) := by
    rw [IsScalarTower.algebraMap_eq
      (completedLiftSource (Pp := Pp) (b.comap (algebraMap P B)))
      (AdicCompletion (b.comap (algebraMap P B)) P) (completionPresentation P B b)]
    exact (completedTensorPresentation_surjective b hsurjB).comp hsurjQ
  obtain ⟨m, hm, hgen⟩ := exists_cyclic_generator_of_reduction
    (moduleLiftReductionIdeal (Ap := Ap) (A := A))
    (moduleLiftReductionIdeal_nilpotent hkerA)
    (moduleLiftReduction e) (moduleLiftReduction_surjective hsurjQ e)
    (moduleLiftReduction_ker hsurjQ (presentationReduction_ker hsurjA) e) hsurjS
  exact ⟨(completedLiftSource (Pp := Pp) (b.comap (algebraMap P B))) ⧸ cyclicModuleIdeal m,
    inferInstance, inferInstance, cyclicModuleQuotient_flat m hgen,
    ⟨completedModuleLiftCyclicAlgEquiv b hsurjA hsurjB e m hm hgen⟩⟩

end CompletedModuleLiftApplication

section CompletedPolynomialModuleLift

open scoped TensorProduct Algebra.TensorProduct.Right
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Tag 0DZ3's actual completed finite polynomial presentation. The input is
an actual module lift over the completion of `Ap[x₁,…,xₙ]`; the reduction
module is the completed tensor presentation, and the output is a lift of
the specified `b`-adic completion. -/
theorem existsFlatLift_of_completedPolynomialModuleLift
    {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
    [Algebra Ap A] [Algebra A B] [IsNoetherianRing Ap] [IsNoetherianRing A]
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (b : Ideal B)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (h : letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
      let p := b.comap f.toRingHom
      letI : Algebra (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
          (AdicCompletion p (MvPolynomial (Fin n) A)) :=
        (completedLiftReduction (Pp := MvPolynomial (Fin n) Ap) p).toRingHom.toAlgebra
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
        (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
        (ModuleCat.of (AdicCompletion p (MvPolynomial (Fin n) A))
          (completionPresentation (MvPolynomial (Fin n) A) B b))) :
    existsFlatLift Ap A (AdicCompletion b B) := by
  letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
  letI : IsScalarTower A (MvPolynomial (Fin n) A) B := IsScalarTower.of_algHom f
  exact existsFlatLift_of_completedPresentationModuleLift
    (Pp := MvPolynomial (Fin n) Ap) b hsurjA hkerA hf h

/-- A flat lift of the completed algebra induces a lift over the completed
polynomial presentation source.  The completion is retained in the target
module, and the reduction is the canonical completed presentation map. -/
theorem completedPolynomialModuleLift_of_existsFlatLift
    {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
    [Algebra Ap A] [Algebra A B] [IsNoetherianRing Ap] [IsNoetherianRing A]
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (b : Ideal B)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hB : existsFlatLift Ap A (AdicCompletion b B)) :
    letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
    let p := b.comap f.toRingHom
    letI : Algebra (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
        (AdicCompletion p (MvPolynomial (Fin n) A)) :=
      (completedLiftReduction (Pp := MvPolynomial (Fin n) Ap) p).toRingHom.toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
      (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
      (ModuleCat.of (AdicCompletion p (MvPolynomial (Fin n) A))
        (completionPresentation (MvPolynomial (Fin n) A) B b)) := by
  sorry

/-- The completed polynomial presentation and completed algebra lift
formulations are equivalent. -/
theorem existsFlatLift_iff_completedPolynomialModuleLift
    {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
    [Algebra Ap A] [Algebra A B] [IsNoetherianRing Ap] [IsNoetherianRing A]
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (b : Ideal B)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A))) :
    existsFlatLift Ap A (AdicCompletion b B) ↔
      (letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
       let p := b.comap f.toRingHom
       letI : Algebra (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
           (AdicCompletion p (MvPolynomial (Fin n) A)) :=
         (completedLiftReduction (Pp := MvPolynomial (Fin n) Ap) p).toRingHom.toAlgebra
       CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
         (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
         (ModuleCat.of (AdicCompletion p (MvPolynomial (Fin n) A))
           (completionPresentation (MvPolynomial (Fin n) A) B b))) := by
  constructor
  · intro hB
    exact completedPolynomialModuleLift_of_existsFlatLift n f hf b hsurjA hkerA hB
  · intro h
    exact existsFlatLift_of_completedPolynomialModuleLift n f hf b hsurjA hkerA h

end CompletedPolynomialModuleLift

/-- The canonical map to completion induces an isomorphism modulo the defining ideal. -/
theorem completion_quotientByIdeal_bijective
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    Function.Bijective ((algebraMap R (AdicCompletion I R)).quotientByIdeal I) := by
  let e := AdicCompletion.quotientExtensionEquiv I (IsNoetherian.noetherian I)
  have he (x : R ⧸ I) : e ((algebraMap R (AdicCompletion I R)).quotientByIdeal I x) = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change e (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion I R) x)) = Ideal.Quotient.mk I x
    simp [e, AdicCompletion.quotientExtensionEquiv_mk]
  constructor
  · intro x y h
    simpa only [he] using congrArg e h
  · intro y
    exact ⟨e y, e.injective (he (e y))⟩

section PolynomialCompletionComparison

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Apply the finite-module obstruction comparison to the actual polynomial
presentation and its completion. Finite generation follows from the presentation
surjection; the local lifts use the syntomic complement. -/
theorem polynomialModuleLift_iff_completedPolynomialModuleLift
    {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
    [Algebra Ap A] [Algebra A B] [IsNoetherianRing Ap] [IsNoetherianRing A]
    [Module.Flat A B]
    (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (b : Ideal B) (hsyn : (algebraMap A B).SyntomicOnComplement b)
    (hsurjA : Function.Surjective (algebraMap Ap A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap Ap A))) :
    (letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
     CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
       (MvPolynomial (Fin n) Ap) (ModuleCat.of (MvPolynomial (Fin n) A) B)) ↔
    (letI : Algebra (MvPolynomial (Fin n) A) B := f.toRingHom.toAlgebra
     let p := b.comap f.toRingHom
     letI : Algebra (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
         (AdicCompletion p (MvPolynomial (Fin n) A)) :=
       (completedLiftReduction (Pp := MvPolynomial (Fin n) Ap) p).toRingHom.toAlgebra
     CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift Ap
       (completedLiftSource (Pp := MvPolynomial (Fin n) Ap) p)
       (ModuleCat.of (AdicCompletion p (MvPolynomial (Fin n) A))
         (completionPresentation (MvPolynomial (Fin n) A) B b))) := by
  let Pp := MvPolynomial (Fin n) Ap
  let P := MvPolynomial (Fin n) A
  letI : Algebra P B := f.toRingHom.toAlgebra
  letI : IsScalarTower A P B := IsScalarTower.of_algHom f
  let p := b.comap f.toRingHom
  let Jp := p.comap (algebraMap Pp P)
  let Qp := completedLiftSource (Pp := Pp) p
  let Q := AdicCompletion p P
  letI : Algebra Qp Q := (completedLiftReduction (Pp := Pp) p).toRingHom.toAlgebra
  letI : IsScalarTower Pp Qp Q := IsScalarTower.of_algHom (completedLiftReduction p)
  have hsurjP : Function.Surjective (algebraMap Pp P) :=
    presentationReduction_surjective (Ap := Ap) (A := A) hsurjA
  have hpushPQ : Algebra.IsPushout Pp Qp P Q := by
    constructor
    apply IsTensorProduct.of_equiv (completionTensorEquiv (P := Pp) p hsurjP).toLinearEquiv
    intro x y
    exact completionTensorEquiv_tmul p hsurjP x y
  letI := hpushPQ
  letI : Algebra.IsPushout Pp P Qp Q := hpushPQ.symm
  letI : Module.Finite P B := Module.Finite.of_surjective (Algebra.linearMap P B) hf
  have hflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P)).obj
      (ModuleCat.of P B)) := by
    let e : ((ModuleCat.restrictScalars (algebraMap A P)).obj (ModuleCat.of P B)) ≃ₗ[A] B :=
      { AddEquiv.refl B with map_smul' := fun a x =>
          IsScalarTower.algebraMap_smul P a (show B from x) }
    exact Module.Flat.of_linearEquiv e
  have hloc : ∀ g ∈ Jp,
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away Ap Pp g (ModuleCat.of P B) := by
    intro g hg
    exact SyntomicLocalLift.existsFlatLift_away_on_complement n f g hf hsurjA hkerA b hsyn hg
  have h := ModuleCat.SquareZeroExtension.existsFlatLift_iff_pushout_of_nilpotent_of_finite
    (A' := Ap) (A := A) (P' := Pp) (P := P) (Q' := Qp) (Q := Q)
    (Algebra.IsPushout.symm inferInstance) hpushPQ hsurjA hkerA hsurjP
    (presentationReduction_surjective (Ap := Pp) (A := P) (Pp := Qp) (P := Q) hsurjP)
    Jp (completion_quotientByIdeal_bijective Jp) (ModuleCat.of P B) hflat hloc
  let e : (ModuleCat.extendScalars (algebraMap P Q)).obj (ModuleCat.of P B) ≅
      ModuleCat.of Q (completionPresentation P B b) :=
    (moduleLiftExtendScalarsEquiv (P := Q) (ModuleCat.of P B)).symm.toModuleIso
  exact h.trans (CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_iso_iff e)

end PolynomialCompletionComparison

/-- For a surjection of Noetherian rings with nilpotent kernel, a finite-type
flat algebra, and an ideal on whose complement the algebra map is syntomic, a
flat lift exists if and only if the adic completion admits a flat lift. -/
theorem existsFlatLift_iff_existsFlatLift_adicCompletion
    {A' A B : Type u} [CommRing A'] [CommRing A] [CommRing B]
    [Algebra A' A] [Algebra A B] [IsNoetherianRing A'] [IsNoetherianRing A]
    [Algebra.FiniteType A B] [Module.Flat A B]
    (hsurj : Function.Surjective (algebraMap A' A))
    (hker : IsNilpotent (RingHom.ker (algebraMap A' A)))
    (b : Ideal B) (hsyn : (algebraMap A B).SyntomicOnComplement b) :
    existsFlatLift A' A B ↔ existsFlatLift A' A (AdicCompletion b B) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  exact (existsFlatLift_iff_polynomialModuleLift n f hf hsurj hker).trans
    ((polynomialModuleLift_iff_completedPolynomialModuleLift n f hf b hsyn hsurj hker).trans
      (existsFlatLift_iff_completedPolynomialModuleLift n f hf b hsurj hker).symm)

end Algebra.NilpotentLift

end
