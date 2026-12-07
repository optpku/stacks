module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.RestrictScalars.Map
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Change
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Tensor
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import ReasLib.RingTheory.Ideal.Quotient.Map
public import ReasLib.RingTheory.Ideal.Quotient.Pow
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent

/-!
# Inverse systems of completed and stagewise naive cotangent complexes

The ordinary reductions of a completed Jacobian complex and the Jacobian
complexes of the quotient presentations form inverse systems. Their canonical
comparison is induced by coefficient and relation reduction.
-/

@[expose] public section

open CategoryTheory HomologicalComplex.ModIdeal MvPolynomial Opposite
open scoped ChangeOfRings

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Adic

open scoped ModuleCat.Algebra

variable {A B ι : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (I : Ideal A)
variable (P : Presentation A B I ι)

/-- The extended power `I^{n+1} B` used as the stage-`n` adic ideal. -/
abbrev stageIdeal (n : ℕ) : Ideal B :=
  (I ^ (n + 1)).map (algebraMap A B)

/-- Unfolding of the stage ideal as an extended power. -/
theorem stageIdeal_eq (n : ℕ) :
    stageIdeal I n = (I ^ (n + 1)).map (algebraMap A B) :=
  rfl

/-- Membership in the stage-`n` adic ideal is membership in `I^{n+1} B`. -/
theorem mem_stageIdeal (n : ℕ) {x : B} :
    x ∈ stageIdeal I n ↔ x ∈ (I ^ (n + 1)).map (algebraMap A B) :=
  Iff.rfl

/-- Successive stage ideals are nested as the exponent increases. -/
theorem stageIdeal_succ_le (n : ℕ) :
    (stageIdeal I (n + 1) : Ideal B) ≤ stageIdeal I n :=
  Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

/-- The positive adic quotient ring `A ⧸ I^{n+1}`. -/
abbrev stageBase (n : ℕ) : Type u :=
  A ⧸ (I ^ (n + 1))

/-- Unfolding of the stage base ring. -/
theorem stageBase_eq (n : ℕ) :
    stageBase I n = (A ⧸ (I ^ (n + 1))) :=
  rfl

/-- The positive adic quotient ring `B ⧸ I^{n+1} B`. -/
abbrev stageRing (n : ℕ) : Type u :=
  B ⧸ stageIdeal I n

/-- The canonical algebra structure `A_{n+1} → B_{n+1}`. -/
instance stageAlgebra (n : ℕ) : Algebra (stageBase I n) ((B ⧸ stageIdeal I n)) :=
  Ideal.Quotient.mapAlgebra (algebraMap A B) (I ^ (n + 1))

/-- The scalar tower `A → A_{n+1} → B_{n+1}`. -/
instance stageIsScalarTower (n : ℕ) :
    IsScalarTower A (stageBase I n) ((B ⧸ stageIdeal I n)) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

/-- Images of the completed presentation variables in `B_{n+1}`. -/
def stageVal (n : ℕ) : ι → (B ⧸ stageIdeal I n) :=
  fun i ↦
    Ideal.Quotient.mk (stageIdeal I n)
      (P.toAlgHom
        (AdicCompletion.of (polynomialIdeal A I ι) (MvPolynomial ι A) (MvPolynomial.X i)))

/-- Evaluating a completed variable at stage `n` recovers `stageVal`. -/
theorem stageVal_eq (n : ℕ) (i : ι) :
    stageVal I P n i =
      Ideal.Quotient.mk (stageIdeal I n)
        (P.toAlgHom
          (AdicCompletion.of (polynomialIdeal A I ι) (MvPolynomial ι A) (MvPolynomial.X i))) :=
  rfl

/-- The induced polynomial presentation map `(A_{n+1})[x_ι] → B_{n+1}`. -/
def stageAlgHom (n : ℕ) :
    MvPolynomial ι (stageBase I n) →ₐ[stageBase I n] (B ⧸ stageIdeal I n) :=
  aeval (stageVal I P n)

/-- The stage presentation map evaluates variables to `stageVal`. -/
theorem stageAlgHom_X (n : ℕ) (i : ι) :
    stageAlgHom I P n (X i) = stageVal I P n i := by
  simp [stageAlgHom]

/-- Reduction of an ordinary polynomial evaluates as the reduction of its
image in the completed presentation. -/
theorem stageAlgHom_map (n : ℕ) (f : MvPolynomial ι A) :
    stageAlgHom I P n (MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f) =
      Ideal.Quotient.mk (stageIdeal I n)
        (P.toAlgHom (AdicCompletion.of (polynomialIdeal A I ι) _ f)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, stageAlgHom, aeval_C]
    change Ideal.Quotient.mk (stageIdeal I n) (algebraMap A B a) = _
    congr 1
    change algebraMap A B a = P.toAlgHom (algebraMap A (polynomialCompletion A I ι) a)
    exact (P.toAlgHom.commutes a).symm
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.map_X, stageAlgHom_X, hf, stageVal]
    change _ = Ideal.Quotient.mk (stageIdeal I n)
      (P.toAlgHom (algebraMap (MvPolynomial ι A) (polynomialCompletion A I ι) (f * X i)))
    simp only [map_mul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated defining ideal suffices for surjectivity of every
ordinary stage presentation, without a finiteness assumption on the variables. -/
theorem stageAlgHom_surjective_of_fg (hI : I.FG) (n : ℕ) :
    Function.Surjective (stageAlgHom I P n) := by
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨x, rfl⟩ := P.surjective b
  let K := polynomialIdeal A I ι
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective
    (K ^ (n + 1) • ⊤ : Submodule (MvPolynomial ι A) (MvPolynomial ι A))
      (AdicCompletion.eval K _ (n + 1) x)
  have hx : x - AdicCompletion.of K _ f ∈
      (K ^ (n + 1) • ⊤ : Submodule (MvPolynomial ι A) (polynomialCompletion A I ι)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := K)
      (M := MvPolynomial ι A) (show K.FG from Ideal.FG.map hI (algebraMap A (MvPolynomial ι A)))]
    change AdicCompletion.eval K _ (n + 1) (x - AdicCompletion.of K _ f) = 0
    rw [map_sub, AdicCompletion.eval_of, ← hf]
    exact sub_self _
  letI : IsScalarTower A (MvPolynomial ι A) (polynomialCompletion A I ι) :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ rfl)
  have hx' : x - AdicCompletion.of K _ f ∈
      (I ^ (n + 1) • ⊤ : Submodule A (polynomialCompletion A I ι)) := by
    change x - AdicCompletion.of K _ f ∈
      (K ^ (n + 1) • ⊤ : Submodule (MvPolynomial ι A) (polynomialCompletion A I ι)).restrictScalars A at hx
    have hpow : K ^ (n + 1) = (I ^ (n + 1)).map (algebraMap A (MvPolynomial ι A)) := by
      dsimp [K, polynomialIdeal_eq_map]
      rw [Ideal.map_pow]
    have hp := congrArg
      (fun L : Ideal (MvPolynomial ι A) ↦
        (L • (⊤ : Submodule (MvPolynomial ι A) (polynomialCompletion A I ι))).restrictScalars A)
      hpow
    rw [hp, Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top] at hx
    exact hx
  have hm : ∀ z ∈ (I ^ (n + 1) • ⊤ : Submodule A (polynomialCompletion A I ι)),
      P.toAlgHom z ∈ stageIdeal I n := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha y _
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    · intro y z hy hz
      simpa only [map_add] using Ideal.add_mem (stageIdeal I n) hy hz
  refine ⟨MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f, ?_⟩
  rw [stageAlgHom_map]
  symm
  apply (sub_eq_zero).mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [map_sub] using hm _ hx')

/-- Over a Noetherian base, reduction of a completed presentation is surjective. -/
theorem stageAlgHom_surjective [IsNoetherianRing A] (n : ℕ) :
    Function.Surjective (stageAlgHom I P n) :=
  stageAlgHom_surjective_of_fg I P (IsNoetherian.noetherian I) n

/-- The kernel of polynomial evaluation at an adic stage. -/
abbrev stageKernel (n : ℕ) : Ideal (MvPolynomial ι (stageBase I n)) :=
  RingHom.ker (stageAlgHom I P n)

/-- The conormal module of stage evaluation, extended to the target quotient ring. -/
def stageConormal (n : ℕ) : ModuleCat (B ⧸ stageIdeal I n) :=
  (ModuleCat.extendScalars (stageAlgHom I P n).toRingHom).obj
    (ModuleCat.of _ (stageKernel I P n).Cotangent)

/-- Polynomials in the extended power `(I · A[x_ι])^{n+1}` vanish after reducing
coefficients modulo `I^{n+1}`. -/
theorem toStagePolynomial_ker (n : ℕ) (g : MvPolynomial ι A)
    (hg : g ∈ polynomialIdeal A I ι ^ (n + 1)) :
    mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1))) g = 0 :=
  by
    let f : MvPolynomial ι A →ₐ[A] MvPolynomial ι (A ⧸ (I ^ (n + 1))) :=
      mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1)))
    have hpow : polynomialIdeal A I ι ^ (n + 1) ≤ RingHom.ker f.toRingHom := by
      rw [polynomialIdeal_eq_map, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro a ha
      change MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) (MvPolynomial.C a) = 0
      simp [Ideal.Quotient.eq_zero_iff_mem, ha]
    exact RingHom.mem_ker.mp (hpow hg)

/-- Evaluation of a completed polynomial in `A[x_ι]^∧` at the stage polynomial ring
`(A_{n+1})[x_ι]`. -/
def toStagePolynomial (n : ℕ) :
    polynomialCompletion A I ι →ₐ[A] MvPolynomial ι (stageBase I n) :=
  (Ideal.Quotient.liftₐ (polynomialIdeal A I ι ^ (n + 1))
      (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1))))
      (toStagePolynomial_ker (ι := ι) I n)).comp
    ((AdicCompletion.evalₐ (polynomialIdeal A I ι) (n + 1)).restrictScalars A)

/-- The stage polynomial of an ordinary polynomial is coefficient reduction. -/
theorem toStagePolynomial_of (n : ℕ) (f : MvPolynomial ι A) :
    toStagePolynomial I n (AdicCompletion.of (polynomialIdeal A I ι) _ f) =
      MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f := by
  change Ideal.Quotient.liftₐ (polynomialIdeal A I ι ^ (n + 1))
    (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1)))) (toStagePolynomial_ker I n)
      (AdicCompletion.evalₐ (polynomialIdeal A I ι) (n + 1) (AdicCompletion.of _ _ f)) = _
  rw [AdicCompletion.evalₐ_of]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a reduced completed polynomial is reduction of its image. -/
theorem stageAlgHom_toStagePolynomial [IsNoetherianRing A] (n : ℕ)
    (g : polynomialCompletion A I ι) :
    stageAlgHom I P n (toStagePolynomial I n g) =
      Ideal.Quotient.mk (stageIdeal I n) (P.toAlgHom g) := by
  let K := polynomialIdeal A I ι
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K (n + 1) g)
  have he : AdicCompletion.evalₐ K (n + 1) (g - AdicCompletion.of K _ f) = 0 := by
    rw [map_sub, AdicCompletion.evalₐ_of, ← hf, sub_self]
  have hx : g - AdicCompletion.of K _ f ∈
      (K ^ (n + 1) • ⊤ : Submodule (MvPolynomial ι A) (polynomialCompletion A I ι)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := K) (M := MvPolynomial ι A)
      (Ideal.FG.map (IsNoetherian.noetherian I) (algebraMap A (MvPolynomial ι A)))]
    change AdicCompletion.eval K _ (n + 1) _ = 0
    rw [← AdicCompletion.factor_evalₐ_eq_eval K _ (by simp), he, map_zero]
  letI : IsScalarTower A (MvPolynomial ι A) (polynomialCompletion A I ι) :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ rfl)
  have hx' : g - AdicCompletion.of K _ f ∈
      (I ^ (n + 1) • ⊤ : Submodule A (polynomialCompletion A I ι)) := by
    change g - AdicCompletion.of K _ f ∈
      (K ^ (n + 1) • ⊤ : Submodule (MvPolynomial ι A) (polynomialCompletion A I ι)).restrictScalars A at hx
    simpa only [K, polynomialIdeal_eq_map, ← Ideal.map_pow,
      Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top] using hx
  have hm : ∀ z ∈ (I ^ (n + 1) • ⊤ : Submodule A (polynomialCompletion A I ι)),
      P.toAlgHom z ∈ stageIdeal I n := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha y _
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    · intro y z hy hz
      simpa only [map_add] using Ideal.add_mem (stageIdeal I n) hy hz
  have hv : toStagePolynomial I n g =
      MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f := by
    change Ideal.Quotient.liftₐ (K ^ (n + 1))
      (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1)))) (toStagePolynomial_ker I n)
        (AdicCompletion.evalₐ K (n + 1) g) = _
    rw [← hf]
    rfl
  rw [hv, stageAlgHom_map]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [map_sub, neg_sub] using (stageIdeal I n : Ideal B).neg_mem (hm _ hx')

/-- Coefficient reduction commutes with completed partial differentiation. -/
theorem toStagePolynomial_pderiv (n : ℕ) (i : ι) (g : polynomialCompletion A I ι) :
    toStagePolynomial I n (pderiv I i g) =
      MvPolynomial.pderiv i (toStagePolynomial I n g) := by
  let K := polynomialIdeal A I ι
  have h : (K ^ (n + 1) • ⊤ : Ideal (MvPolynomial ι A)) ≤ K ^ (n + 1) := by simp
  let f := Ideal.Quotient.liftₐ (K ^ (n + 1))
    (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1)))) (toStagePolynomial_ker (ι := ι) I n)
  change f (AdicCompletion.evalₐ K (n + 1) (pderiv I i g)) =
    MvPolynomial.pderiv i (f (AdicCompletion.evalₐ K (n + 1) g))
  rw [← AdicCompletion.factor_eval_eq_evalₐ K (pderiv I i g) h, eval_pderiv,
    ← AdicCompletion.factor_eval_eq_evalₐ K g h]
  generalize AdicCompletion.eval K (MvPolynomial ι A) (n + 1) g = q
  induction q using Quotient.inductionOn' with
  | h f =>
    change MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) (MvPolynomial.pderiv i f) =
      MvPolynomial.pderiv i (MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f)
    exact MvPolynomial.pderiv_map.symm

/-- Completed polynomials in the presentation kernel remain in the stage kernel. -/
theorem toStagePolynomial_mem_ker [IsNoetherianRing A] (n : ℕ) {g : polynomialCompletion A I ι}
    (hg : g ∈ P.ker) :
    toStagePolynomial I n g ∈ stageKernel I P n := by
  change stageAlgHom I P n (toStagePolynomial I n g) = 0
  rw [stageAlgHom_toStagePolynomial, show P.toAlgHom g = 0 from hg, map_zero]

private def stageJacobianOnKerValue (n : ℕ) (g : stageKernel I P n) :
    (ModuleCat.restrictScalars (stageAlgHom I P n).toRingHom).obj
      (ModuleCat.of _ (ι → (B ⧸ stageIdeal I n))) :=
  fun i ↦ stageAlgHom I P n (MvPolynomial.pderiv i g.val)

/-- Ordinary partial derivatives on the evaluation kernel preserve addition. -/
private theorem stageJacobianOnKer_add (n : ℕ) (g h : stageKernel I P n) :
    stageJacobianOnKerValue I P n (g + h) =
      stageJacobianOnKerValue I P n g + stageJacobianOnKerValue I P n h := by
  funext i
  change stageAlgHom I P n (MvPolynomial.pderiv i
      ((g : MvPolynomial ι (stageBase I n)) + h)) =
    stageAlgHom I P n (MvPolynomial.pderiv i g) +
      stageAlgHom I P n (MvPolynomial.pderiv i h)
  rw [map_add, map_add]

/-- The kernel Jacobian is linear for polynomial scalars acting by evaluation. -/
private theorem stageJacobianOnKer_smul (n : ℕ)
    (r : MvPolynomial ι (stageBase I n)) (g : stageKernel I P n) :
    stageJacobianOnKerValue I P n (r • g) = r • stageJacobianOnKerValue I P n g := by
  funext i
  change stageAlgHom I P n (MvPolynomial.pderiv i (r * (g : MvPolynomial ι (stageBase I n)))) =
    stageAlgHom I P n r * stageAlgHom I P n (MvPolynomial.pderiv i g)
  rw [MvPolynomial.pderiv_mul, map_add, map_mul]
  have hg : stageAlgHom I P n (g : MvPolynomial ι (stageBase I n)) = 0 := g.property
  simp [hg]

/-- The ordinary Jacobian on the evaluation kernel, with polynomial scalar action. -/
@[no_expose] def stageJacobianOnKer (n : ℕ) :
    stageKernel I P n →ₗ[MvPolynomial ι (stageBase I n)]
      (ModuleCat.restrictScalars (stageAlgHom I P n).toRingHom).obj
        (ModuleCat.of _ (ι → (B ⧸ stageIdeal I n))) where
  toFun := stageJacobianOnKerValue I P n
  map_add' := stageJacobianOnKer_add I P n
  map_smul' := stageJacobianOnKer_smul I P n

/-- The ordinary Jacobian vanishes on the square of the evaluation kernel. -/
theorem stageJacobianOnKer_square (n : ℕ) :
    (stageKernel I P n • ⊤ :
      Submodule (MvPolynomial ι (stageBase I n)) (stageKernel I P n)) ≤
        LinearMap.ker (stageJacobianOnKer I P n) := by
  intro x hx
  change x ∈ (stageKernel I P n • ⊤ :
    Submodule (MvPolynomial ι (stageBase I n)) (stageKernel I P n)) at hx
  change stageJacobianOnKer I P n x = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro g hg h _
    funext i
    change stageAlgHom I P n
      (MvPolynomial.pderiv i (g * (h : MvPolynomial ι (stageBase I n)))) = 0
    have hg' : stageAlgHom I P n g = 0 := hg
    have hh' : stageAlgHom I P n (h : MvPolynomial ι (stageBase I n)) = 0 := h.property
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hg', hh', mul_zero, zero_mul,
      add_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

private def stageJacobianValue (n : ℕ) :
    stageConormal I P n →ₗ[B ⧸ stageIdeal I n] (ι → (B ⧸ stageIdeal I n)) :=
  (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (stageAlgHom I P n).toRingHom
    (X := ModuleCat.of _ (stageKernel I P n).Cotangent)
    (Y := ModuleCat.of _ (ι → (B ⧸ stageIdeal I n)))
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (stageAlgHom I P n).toRingHom).obj
        (ModuleCat.of _ (ι → (B ⧸ stageIdeal I n))))
      (Submodule.liftQ _ (stageJacobianOnKer I P n)
        (stageJacobianOnKer_square I P n)))).hom

/-- The scalar-extended conormal Jacobian preserves addition. -/
private theorem stageJacobian_add (n : ℕ) (x y : stageConormal I P n) :
    stageJacobianValue I P n (x + y) =
      stageJacobianValue I P n x + stageJacobianValue I P n y := by
  exact map_add (stageJacobianValue I P n) x y

/-- The scalar-extended conormal Jacobian is linear over the quotient ring. -/
private theorem stageJacobian_smul (n : ℕ) (r : B ⧸ stageIdeal I n)
    (x : stageConormal I P n) :
    stageJacobianValue I P n (r • x) = r • stageJacobianValue I P n x := by
  exact map_smul (stageJacobianValue I P n) r x

/-- The quotient-ring-linear Jacobian on the scalar-extended conormal module. -/
@[no_expose] def stageJacobian (n : ℕ) :
    stageConormal I P n →ₗ[B ⧸ stageIdeal I n] (ι → (B ⧸ stageIdeal I n)) where
  toFun := stageJacobianValue I P n
  map_add' := stageJacobian_add I P n
  map_smul' := stageJacobian_smul I P n

/-- The stage Jacobian sends a relation class tensored with one to its ordinary
partial derivatives, evaluated in the stage ring. -/
theorem stageJacobian_one_tmul (n : ℕ) (g : stageKernel I P n) (i : ι) :
    stageJacobian I P n
      ((1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n),
        (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g) i =
      stageAlgHom I P n (MvPolynomial.pderiv i g.val) := by
  change ((1 : B ⧸ stageIdeal I n) • stageJacobianOnKerValue I P n g) i = _
  rw [one_smul]
  rfl

/-- The two-term polynomial Jacobian complex of stage evaluation, with free
degree-zero term and scalar-extended conormal module in degree one. -/
def stageComplex [Fintype ι] (n : ℕ) : ChainComplex (ModuleCat ((B ⧸ stageIdeal I n))) ℕ :=
  ChainComplex.mk'
    (ModuleCat.of ((B ⧸ stageIdeal I n)) (ι → (B ⧸ stageIdeal I n)))
    (stageConormal I P n)
    (ModuleCat.ofHom (stageJacobian I P n))
    (fun {_ _} _ ↦
      ⟨ModuleCat.of ((B ⧸ stageIdeal I n)) PUnit, 0, CategoryTheory.Limits.zero_comp⟩)

/-- The differential of the stage complex in degrees `1 → 0` is the stage Jacobian. -/
theorem stageComplex_d_one_zero [Fintype ι] (n : ℕ) :
    (stageComplex I P n).d 1 0 = ModuleCat.ofHom (stageJacobian I P n) :=
  ChainComplex.mk'_d_1_0 ..

/-- The degree-zero component of the stage complex is the free module on the variables. -/
def stageComplex_componentZeroIso [Fintype ι] (n : ℕ) :
    (stageComplex I P n).X 0 ≅ ModuleCat.of ((B ⧸ stageIdeal I n)) (ι → (B ⧸ stageIdeal I n)) :=
  Iso.refl _

/-- The degree-one component of the stage complex is the stage conormal module. -/
def stageComplex_componentOneIso [Fintype ι] (n : ℕ) :
    (stageComplex I P n).X 1 ≅
      stageConormal I P n :=
  Iso.refl _

/-- All higher differentials of the stage complex vanish. -/
theorem stageComplex_d_succ_succ [Fintype ι] (n k : ℕ) :
    (stageComplex I P n).d (k + 2) (k + 1) = 0 := by
  simp only [stageComplex, ChainComplex.mk'_d, CategoryTheory.Limits.comp_zero]
  rfl

/-- Higher terms of the stage complex are canonically zero modules. -/
def stageComplex_componentSuccSuccIsoUnit [Fintype ι] (n k : ℕ) :
    (stageComplex I P n).X (k + 2) ≅ ModuleCat.of (B ⧸ stageIdeal I n) PUnit :=
  ChainComplex.mk'XIso
    (ModuleCat.of (B ⧸ stageIdeal I n) (ι → B ⧸ stageIdeal I n))
    (stageConormal I P n) (ModuleCat.ofHom (stageJacobian I P n))
    (fun {_ _} _ ↦ ⟨ModuleCat.of (B ⧸ stageIdeal I n) PUnit, 0,
      CategoryTheory.Limits.zero_comp⟩) k

section OrdinaryComparison

variable (n : ℕ) (h : Function.Surjective (stageAlgHom I P n))

/-- The ordinary generators defined by the original stage evaluation map.
The supplied surjectivity proof only selects the presentation's section. -/
def stageGeneratorsOfSurjective : Generators (stageBase I n) (B ⧸ stageIdeal I n) ι :=
  Generators.ofSurjective (stageVal I P n) h

/-- This presentation is the usual `ofAlgHom` presentation of stage evaluation. -/
theorem stageGeneratorsOfSurjective_eq_ofAlgHom :
    stageGeneratorsOfSurjective I P n h = Generators.ofAlgHom (stageAlgHom I P n) h := by
  unfold stageGeneratorsOfSurjective Generators.ofAlgHom
  congr 1
  funext i
  exact (stageAlgHom_X I P n i).symm

/-- The conormal type synonym identifies its underlying polynomial module
with the restriction of the ordinary target-ring module. -/
def stageConormalKerIso : ModuleCat.of _ (stageKernel I P n).Cotangent ≅
    (ModuleCat.restrictScalars (stageAlgHom I P n).toRingHom).obj
      (ModuleCat.of _ (stageGeneratorsOfSurjective I P n h).toExtension.Cotangent) :=
  ((stageGeneratorsOfSurjective I P n h).toExtension.cotangentEquivCotangentKer.symm).toModuleIso

/-- The tensor-conormal module is the ordinary conormal module. The counit
is invertible because restriction along the supplied surjection is fully faithful. -/
def stageConormalOrdinaryIso : stageConormal I P n ≅
    ModuleCat.of _ (stageGeneratorsOfSurjective I P n h).toExtension.Cotangent := by
  letI : (ModuleCat.restrictScalars.{u, u, u} (stageAlgHom I P n).toRingHom).Full :=
    (ModuleCat.RestrictScalars.Surjective.fullyFaithful
      (stageAlgHom I P n).toRingHom h).full
  letI : IsIso (ModuleCat.extendRestrictScalarsAdj (stageAlgHom I P n).toRingHom).counit :=
    Adjunction.counit_isIso_of_R_fully_faithful _
  exact (ModuleCat.extendScalars (stageAlgHom I P n).toRingHom).mapIso
      (stageConormalKerIso I P n h) ≪≫
    (asIso ((ModuleCat.extendRestrictScalarsAdj (stageAlgHom I P n).toRingHom).counit)).app
      (ModuleCat.of _ (stageGeneratorsOfSurjective I P n h).toExtension.Cotangent)

/-- The conormal comparison is multiplication on pure tensors. -/
theorem stageConormalOrdinaryIso_tmul (r : B ⧸ stageIdeal I n)
    (x : (stageKernel I P n).Cotangent) :
    (stageConormalOrdinaryIso I P n h).hom.hom
      (r ⊗ₜ[MvPolynomial ι (stageBase I n), (stageAlgHom I P n).toRingHom] x) =
      r • Extension.Cotangent.of (P := (stageGeneratorsOfSurjective I P n h).toExtension) x :=
  rfl

/-- Coordinates in the variable basis of the ordinary cotangent space. -/
def stageCotangentSpaceEquiv [Fintype ι] :
    (stageGeneratorsOfSurjective I P n h).toExtension.CotangentSpace ≃ₗ[B ⧸ stageIdeal I n]
      (ι → B ⧸ stageIdeal I n) :=
  (stageGeneratorsOfSurjective I P n h).cotangentSpaceBasis.equivFun

/-- The ordinary cotangent differential in variable coordinates is the Jacobian. -/
theorem stageCotangentSpaceEquiv_cotangentComplex_mk [Fintype ι]
    (g : stageKernel I P n) (i : ι) :
    stageCotangentSpaceEquiv I P n h
      ((stageGeneratorsOfSurjective I P n h).toExtension.cotangentComplex
        (Extension.Cotangent.mk g)) i =
      stageAlgHom I P n (MvPolynomial.pderiv i g.val) := by
  change (stageGeneratorsOfSurjective I P n h).cotangentSpaceBasis.equivFun
    ((stageGeneratorsOfSurjective I P n h).toExtension.cotangentComplex
      (Extension.Cotangent.mk g)) i = _
  rw [Module.Basis.equivFun_apply, Extension.cotangentComplex_mk,
    Generators.cotangentSpaceBasis_repr_one_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two termwise comparisons identify the original stage differential
with the ordinary cotangent differential. -/
theorem stageJacobian_eq_ordinary [Fintype ι] (x : stageConormal I P n) :
    stageJacobian I P n x =
      stageCotangentSpaceEquiv I P n h
        ((stageGeneratorsOfSurjective I P n h).toExtension.cotangentComplex
          ((stageConormalOrdinaryIso I P n h).hom.hom x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r q =>
    change B ⧸ stageIdeal I n at r
    change (stageKernel I P n).Cotangent at q
    obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective (stageKernel I P n) q
    have ht :
        r ⊗ₜ[MvPolynomial ι (stageBase I n), (stageAlgHom I P n).toRingHom]
          (stageKernel I P n).toCotangent g =
        r • ((1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n),
          (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g) := by
      change _ = (r * 1) ⊗ₜ[MvPolynomial ι (stageBase I n),
        (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g
      rw [mul_one]
    rw [ht, map_smul, map_smul, map_smul, map_smul]
    congr 1
    ext i
    rw [stageJacobian_one_tmul, stageConormalOrdinaryIso_tmul]
    simp only [one_smul]
    erw [← Extension.Cotangent.val_mk
      (P := (stageGeneratorsOfSurjective I P n h).toExtension) g,
      Extension.Cotangent.of_val]
    exact (stageCotangentSpaceEquiv_cotangentComplex_mk I P n h g i).symm

/-- The coordinate stage complex is canonically the ordinary naive cotangent
complex of the same polynomial presentation. Both maps come from the variable
basis and the conormal scalar-extension counit. -/
def stageComplexIsoOrdinary [Fintype ι] :
    stageComplex I P n ≅
      Extension.NaiveCotangent.complex (stageGeneratorsOfSurjective I P n h).toExtension := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦ match k with
    | 0 => (stageCotangentSpaceEquiv I P n h).symm.toModuleIso
    | 1 => stageConormalOrdinaryIso I P n h ≪≫
        (Extension.NaiveCotangent.liftEquiv
          (stageGeneratorsOfSurjective I P n h).toExtension).symm.toModuleIso
    | k + 2 => stageComplex_componentSuccSuccIsoUnit I P n k ≪≫
        (Extension.NaiveCotangent.componentSuccSuccIsoUnit
          (stageGeneratorsOfSurjective I P n h).toExtension k).symm) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  cases j with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (stageCotangentSpaceEquiv I P n h).injective
    change stageCotangentSpaceEquiv I P n h
      ((stageGeneratorsOfSurjective I P n h).toExtension.cotangentComplex
        ((stageConormalOrdinaryIso I P n h).hom.hom x)) =
      stageCotangentSpaceEquiv I P n h
        ((stageCotangentSpaceEquiv I P n h).symm (stageJacobian I P n x))
    rw [LinearEquiv.apply_symm_apply]
    exact (stageJacobian_eq_ordinary I P n h x).symm
  | succ k =>
    have hd :
        (Extension.NaiveCotangent.complex
          (stageGeneratorsOfSurjective I P n h).toExtension).d (k + 2) (k + 1) = 0 := by
      simp only [Extension.NaiveCotangent.complex, ChainComplex.mk'_d,
        CategoryTheory.Limits.comp_zero]
      rfl
    rw [stageComplex_d_succ_succ, hd]
    simp

/-- In degree zero the comparison reconstructs a differential from its
coefficients in the variable basis. -/
theorem stageComplexIsoOrdinary_hom_f_zero [Fintype ι]
    (x : ι → B ⧸ stageIdeal I n) :
    (stageComplexIsoOrdinary I P n h).hom.f 0 x =
      (stageCotangentSpaceEquiv I P n h).symm x :=
  rfl

/-- In degree one the comparison is the conormal comparison, with the
universe lift used by the shared ordinary model. -/
theorem stageComplexIsoOrdinary_hom_f_one [Fintype ι] (x : stageConormal I P n) :
    Extension.NaiveCotangent.liftEquiv (stageGeneratorsOfSurjective I P n h).toExtension
      ((stageComplexIsoOrdinary I P n h).hom.f 1 x) =
      (stageConormalOrdinaryIso I P n h).hom.hom x :=
  rfl

/-- The stage complex compares with the ordinary `ofAlgHom` model over a
Noetherian base. The isomorphism is constructed by `stageComplexIsoOrdinary`;
no choice of an unproved isomorphism is used. -/
theorem stageComplex_iso_ordinary [IsNoetherianRing A] [Fintype ι] :
    Nonempty
      (stageComplex I P n ≅
        Extension.NaiveCotangent.complex
          (Generators.ofAlgHom (stageAlgHom I P n)
            (stageAlgHom_surjective I P n)).toExtension) := by
  rw [← stageGeneratorsOfSurjective_eq_ofAlgHom]
  exact ⟨stageComplexIsoOrdinary I P n (stageAlgHom_surjective I P n)⟩

end OrdinaryComparison

/-- The stage complex regarded as a complex of `B`-modules by restriction of scalars
along `B → B_{n+1}`. -/
def stageComplexRestrict [Fintype ι] (n : ℕ) : ChainComplex (ModuleCat B) ℕ :=
  (stageComplex I P n).restrictScalarsAlong (Ideal.Quotient.mk (stageIdeal I n))

/-- Restriction of scalars along `B → B_{n+1}` recovers `stageComplexRestrict`. -/
theorem stageComplexRestrict_eq [Fintype ι] (n : ℕ) :
    stageComplexRestrict I P n =
      (stageComplex I P n).restrictScalarsAlong (Ideal.Quotient.mk (stageIdeal I n)) :=
  rfl

/-- The termwise quotient complex `NL_{B/A}^∧ / I^{n+1} NL_{B/A}^∧`, equivalently
`NL_{B/A}^∧ ⊗_B B / I^{n+1} B`. -/
def modComplex [Fintype ι] (n : ℕ) : ChainComplex (ModuleCat B) ℕ :=
  restrictedComplex (stageIdeal I n) (naiveCotangent I P)

/-- Unfolding of the mod-`I^{n+1}` completed naive cotangent complex. -/
theorem modComplex_eq [Fintype ι] (n : ℕ) :
    modComplex I P n = restrictedComplex (stageIdeal I n) (naiveCotangent I P) :=
  rfl

/-- Tensoring `NL_{B/A}^∧` by `B / I^{n+1} B` is canonically the termwise quotient
complex `modComplex`. -/
def modComplex_tensorIso [Fintype ι] (n : ℕ) :
    tensorQuotientComplex (stageIdeal I n) (naiveCotangent I P) ≅ modComplex I P n :=
  tensorQuotientIso (stageIdeal I n) (naiveCotangent I P)

/-- The inverse-system transition `NL_{B/A}^∧ / I^{n+2} → NL_{B/A}^∧ / I^{n+1}`. -/
def modSystemStep [Fintype ι] (n : ℕ) : modComplex I P (n + 1) ⟶ modComplex I P n :=
  restrictedOfLE (stageIdeal_succ_le I n) (naiveCotangent I P)

/-- The inverse system `{NL_{B/A}^∧ ⊗_B B / I^{n+1} B}` of complexes of `B`-modules. -/
def modSystem [Fintype ι] : SequentialInverseSystem (ChainComplex (ModuleCat B) ℕ) :=
  Functor.ofOpSequence (modSystemStep I P)

/-- Stages of `modSystem` are the termwise quotient complexes `modComplex`. -/
theorem modSystem_obj [Fintype ι] (n : ℕ) :
    (modSystem I P).obj (op n) = modComplex I P n :=
  rfl

/-- Successor maps of `modSystem` are the canonical change-of-ideal maps. -/
theorem modSystem_stepMap [Fintype ι] (n : ℕ) :
    SequentialInverseSystem.stepMap (modSystem I P) n = modSystemStep I P n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (modSystemStep I P) n

/-- Coordinatewise reduction `(ι → B) → (ι → B_{n+1})`. -/
private def modToStageZeroOnFreeValue [Fintype ι] (n : ℕ) :
    (naiveCotangent I P).X 0 → (stageComplexRestrict I P n).X 0 :=
  fun x i ↦ Ideal.Quotient.mk (stageIdeal I n) (x i)

/-- Coordinatewise quotient reduction preserves addition. -/
private theorem modToStageZeroOnFree_add [Fintype ι] (n : ℕ) (x y : (naiveCotangent I P).X 0) :
    modToStageZeroOnFreeValue I P n (x + y) =
      modToStageZeroOnFreeValue I P n x + modToStageZeroOnFreeValue I P n y := by
  funext i
  change Ideal.Quotient.mk (stageIdeal I n) ((x + y) i) =
    Ideal.Quotient.mk (stageIdeal I n) (x i) +
      Ideal.Quotient.mk (stageIdeal I n) (y i)
  change Ideal.Quotient.mk (stageIdeal I n) (x i + y i) = _
  exact map_add (Ideal.Quotient.mk (stageIdeal I n)) (x i) (y i)

/-- Coordinatewise quotient reduction commutes with scalars. -/
private theorem modToStageZeroOnFree_smul [Fintype ι] (n : ℕ) (r : B) (x : (naiveCotangent I P).X 0) :
    modToStageZeroOnFreeValue I P n (r • x) = r • modToStageZeroOnFreeValue I P n x := by
  funext i
  change Ideal.Quotient.mk (stageIdeal I n) ((r • x) i) =
    r • Ideal.Quotient.mk (stageIdeal I n) (x i)
  change Ideal.Quotient.mk (stageIdeal I n) (r * x i) =
    algebraMap B (B ⧸ stageIdeal I n) r * Ideal.Quotient.mk (stageIdeal I n) (x i)
  rw [map_mul]
  rfl

/-- Coordinatewise quotient reduction as a linear map. -/
@[no_expose] def modToStageZeroOnFree [Fintype ι] (n : ℕ) :
    (naiveCotangent I P).X 0 →ₗ[B] (stageComplexRestrict I P n).X 0 where
  toFun := modToStageZeroOnFreeValue I P n
  map_add' := modToStageZeroOnFree_add I P n
  map_smul' := modToStageZeroOnFree_smul I P n

/-- Coordinatewise reduction vanishes on representatives that are zero in
`NL_{B/A}^∧ / I^{n+1} NL_{B/A}^∧` in degree zero. -/
theorem modToStageZeroOnFree_eq_zero_of_projection [Fintype ι] (n : ℕ)
    {x : (naiveCotangent I P).X 0}
    (hx :
      HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n) (naiveCotangent I P) 0 x = 0) :
    modToStageZeroOnFree I P n x = 0 :=
  by
    funext i
    change Ideal.Quotient.mk (stageIdeal I n) (x i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Submodule.Quotient.mk x = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha y _
      change a * y i ∈ stageIdeal I n
      exact Ideal.mul_mem_right _ _ ha
    · intro y z hy hz
      change (y + z) i ∈ stageIdeal I n
      exact (stageIdeal I n).add_mem hy hz

private def cotangentToStageOnKerValue [IsNoetherianRing A] (n : ℕ)
    (g : P.ker) :
    (ModuleCat.restrictScalars (algebraMap A B)).obj
      ((ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj
        (stageConormal I P n)) :=
  (1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n), (stageAlgHom I P n).toRingHom]
    ((stageKernel I P n).toCotangent
      ⟨toStagePolynomial I n g.val, toStagePolynomial_mem_ker I P n g.property⟩)

/-- Reduction of completed relations to tensor-conormal classes preserves addition. -/
private theorem cotangentToStageOnKer_add [IsNoetherianRing A] (n : ℕ) (g h : P.ker) :
    cotangentToStageOnKerValue I P n (g + h) =
      cotangentToStageOnKerValue I P n g + cotangentToStageOnKerValue I P n h := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  let g' : stageKernel I P n := ⟨toStagePolynomial I n g.val,
    toStagePolynomial_mem_ker I P n g.property⟩
  let h' : stageKernel I P n := ⟨toStagePolynomial I n h.val,
    toStagePolynomial_mem_ker I P n h.property⟩
  have he : (⟨toStagePolynomial I n (g + h).val,
      toStagePolynomial_mem_ker I P n (g + h).property⟩ : stageKernel I P n) = g' + h' :=
    Subtype.ext (map_add (toStagePolynomial I n) g.val h.val)
  change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent _ = _
  rw [he, map_add, TensorProduct.tmul_add]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reduction of completed relations to tensor-conormal classes is `A`-linear. -/
private theorem cotangentToStageOnKer_smul [IsNoetherianRing A] (n : ℕ) (r : A) (g : P.ker) :
    cotangentToStageOnKerValue I P n (r • g) = r • cotangentToStageOnKerValue I P n g := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  let g' : stageKernel I P n := ⟨toStagePolynomial I n g.val,
    toStagePolynomial_mem_ker I P n g.property⟩
  have he : (⟨toStagePolynomial I n (r • g).val,
      toStagePolynomial_mem_ker I P n (r • g).property⟩ : stageKernel I P n) =
      (MvPolynomial.C (Ideal.Quotient.mk (I ^ (n + 1)) r) : MvPolynomial ι (stageBase I n)) • g' := by
    apply Subtype.ext
    change toStagePolynomial I n (r • g.val) = _
    rw [map_smul]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_apply]
    rfl
  change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent _ = _
  rw [he, map_smul, TensorProduct.tmul_smul]
  change (stageAlgHom I P n (MvPolynomial.C (Ideal.Quotient.mk (I ^ (n + 1)) r)) * 1)
      ⊗ₜ[_, (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g' =
    (algebraMap A (B ⧸ stageIdeal I n) r * 1)
      ⊗ₜ[_, (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g'
  simp only [stageAlgHom, aeval_C]
  rfl

/-- A completed relation maps to one tensor the conormal class of its reduction. -/
@[no_expose] def cotangentToStageOnKer [IsNoetherianRing A] (n : ℕ) :
    P.ker →ₗ[A] (ModuleCat.restrictScalars (algebraMap A B)).obj
      ((ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj
        (stageConormal I P n)) where
  toFun := cotangentToStageOnKerValue I P n
  map_add' := cotangentToStageOnKer_add I P n
  map_smul' := cotangentToStageOnKer_smul I P n

set_option backward.isDefEq.respectTransparency false in
/-- Reduction of relations annihilates the square of the completed kernel. -/
theorem cotangentToStageOnKer_square [IsNoetherianRing A] (n : ℕ) :
    ((P.ker • ⊤ : Submodule (polynomialCompletion A I ι) P.ker).restrictScalars A) ≤
      LinearMap.ker (cotangentToStageOnKer I P n) := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  intro x hx
  change x ∈ (P.ker • ⊤ : Submodule (polynomialCompletion A I ι) P.ker) at hx
  change cotangentToStageOnKer I P n x = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr g _
    let r' : stageKernel I P n := ⟨toStagePolynomial I n r, toStagePolynomial_mem_ker I P n hr⟩
    let g' : stageKernel I P n := ⟨toStagePolynomial I n g.val,
      toStagePolynomial_mem_ker I P n g.property⟩
    have he : (⟨toStagePolynomial I n (r • g).val,
        toStagePolynomial_mem_ker I P n (r • g).property⟩ : stageKernel I P n) =
        toStagePolynomial I n r • g' := Subtype.ext (map_mul (toStagePolynomial I n) r g.val)
    change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
      (stageKernel I P n).toCotangent _ = 0
    rw [he, map_smul, Ideal.Cotangent.smul_eq_zero_of_mem r'.property, TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

private def cotangentToStageValue [IsNoetherianRing A] (n : ℕ)
    (x : P.toExtension.Cotangent) :
    (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj
      (stageConormal I P n) :=
  let p := (P.ker • ⊤ : Submodule (polynomialCompletion A I ι) P.ker)
  Submodule.liftQ (p.restrictScalars A) (cotangentToStageOnKer I P n)
    (cotangentToStageOnKer_square I P n)
    ((Submodule.Quotient.restrictScalarsEquiv A p).symm
      (Algebra.Extension.Cotangent.val x))

/-- The descended conormal comparison preserves addition. -/
private theorem cotangentToStage_add [IsNoetherianRing A] (n : ℕ) (x y : P.toExtension.Cotangent) :
    cotangentToStageValue I P n (x + y) =
      cotangentToStageValue I P n x + cotangentToStageValue I P n y := by
  let p := (P.ker • ⊤ : Submodule (polynomialCompletion A I ι) P.ker)
  let f := (Submodule.liftQ (p.restrictScalars A) (cotangentToStageOnKer I P n)
    (cotangentToStageOnKer_square I P n)).comp
      (Submodule.Quotient.restrictScalarsEquiv A p).symm.toLinearMap
  exact map_add f (Algebra.Extension.Cotangent.val x) (Algebra.Extension.Cotangent.val y)

set_option backward.isDefEq.respectTransparency false in
/-- The descended conormal comparison is `B`-linear. -/
private theorem cotangentToStage_smul [IsNoetherianRing A] (n : ℕ) (r : B)
    (x : P.toExtension.Cotangent) :
    cotangentToStageValue I P n (r • x) = r • cotangentToStageValue I P n x := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  obtain ⟨g, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  change P.ker at g
  obtain ⟨a, rfl⟩ := P.surjective r
  have hs : P.toAlgHom a • Algebra.Extension.Cotangent.mk (P := P.toExtension) g =
      Algebra.Extension.Cotangent.mk (P := P.toExtension)
        ((show P.toExtension.Ring from a) • g) := by
    change (algebraMap P.toExtension.Ring B a) •
      Algebra.Extension.Cotangent.mk (P := P.toExtension) g = _
    rw [algebraMap_smul]
    exact (map_smul (Algebra.Extension.Cotangent.mk (P := P.toExtension))
      (show P.toExtension.Ring from a) g).symm
  rw [hs]
  let g' : stageKernel I P n := ⟨toStagePolynomial I n g.val,
    toStagePolynomial_mem_ker I P n g.property⟩
  have hag : a * g.val ∈ P.ker := Ideal.mul_mem_left P.ker a g.property
  let ag' : stageKernel I P n := ⟨toStagePolynomial I n (a * g.val),
    toStagePolynomial_mem_ker I P n hag⟩
  have he : ag' = toStagePolynomial I n a • g' :=
    Subtype.ext (map_mul (toStagePolynomial I n) a g.val)
  change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent ag' =
    (Ideal.Quotient.mk (stageIdeal I n) (P.toAlgHom a) * 1)
      ⊗ₜ[_, (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent g'
  rw [he, map_smul, TensorProduct.tmul_smul]
  change (stageAlgHom I P n (toStagePolynomial I n a) * 1) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent g' =
    (Ideal.Quotient.mk (stageIdeal I n) (P.toAlgHom a) * 1) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
      (stageKernel I P n).toCotangent g'
  rw [stageAlgHom_toStagePolynomial]

/-- The canonical map from completed conormals to stage tensor-conormals. -/
@[no_expose] def cotangentToStage [IsNoetherianRing A] (n : ℕ) :
    P.toExtension.Cotangent →ₗ[B]
      (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj
        (stageConormal I P n) where
  toFun := cotangentToStageValue I P n
  map_add' := cotangentToStage_add I P n
  map_smul' := cotangentToStage_smul I P n

set_option backward.isDefEq.respectTransparency false in
/-- The conormal comparison vanishes on representatives that are zero in
`NL_{B/A}^∧ / I^{n+1} NL_{B/A}^∧` in degree one. -/
theorem cotangentToStage_eq_zero_of_projection [IsNoetherianRing A] [Fintype ι] (n : ℕ)
    {x : (naiveCotangent I P).X 1}
    (hx :
      HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n) (naiveCotangent I P) 1 x = 0) :
    cotangentToStage I P n x = 0 := by
  change P.toExtension.Cotangent at x
  change Submodule.Quotient.mk x = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [map_smul]
    change Ideal.Quotient.mk (stageIdeal I n) a • cotangentToStage I P n y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  · intro y z hy hz
    rw [map_add, hy, hz, add_zero]

/-- Degree-zero comparison after reducing the free module on the variables
modulo `I^{n+1}`. -/
theorem modToStageZeroLinear_wellDefined [Fintype ι] (n : ℕ)
    (x y : (naiveCotangent I P).X 0)
    (h : (HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n)
      (naiveCotangent I P) 0) x =
      (HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n)
        (naiveCotangent I P) 0) y) :
    modToStageZeroOnFree I P n x = modToStageZeroOnFree I P n y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply modToStageZeroOnFree_eq_zero_of_projection I P n
  rw [map_sub, h, sub_self]

private def modToStageZeroLinearValue [Fintype ι] (n : ℕ)
    (x : (modComplex I P n).X 0) : (stageComplexRestrict I P n).X 0 :=
  Quotient.liftOn x (modToStageZeroOnFree I P n) (fun x y h ↦
    modToStageZeroLinear_wellDefined I P n x y (Quotient.sound h))

/-- The quotient comparison preserves addition. -/
private theorem modToStageZeroLinear_add [Fintype ι] (n : ℕ) (x y : (modComplex I P n).X 0) :
    modToStageZeroLinearValue I P n (x + y) =
      modToStageZeroLinearValue I P n x + modToStageZeroLinearValue I P n y := by
  refine Quotient.inductionOn₂ x y ?_
  intro x y
  change modToStageZeroOnFree I P n (x + y) =
    modToStageZeroOnFree I P n x + modToStageZeroOnFree I P n y
  exact modToStageZeroOnFree_add I P n x y

/-- The quotient comparison is linear over the original algebra. -/
private theorem modToStageZeroLinear_smul [Fintype ι] (n : ℕ) (r : B) (x : (modComplex I P n).X 0) :
    modToStageZeroLinearValue I P n (r • x) = r • modToStageZeroLinearValue I P n x := by
  refine Quotient.inductionOn x ?_
  intro x
  change modToStageZeroOnFree I P n (r • x) =
    r • modToStageZeroOnFree I P n x
  exact modToStageZeroOnFree_smul I P n r x

/-- The descended comparison in degree 0. -/
@[no_expose] def modToStageZeroLinear [Fintype ι] (n : ℕ) :
    (modComplex I P n).X 0 →ₗ[B] (stageComplexRestrict I P n).X 0 where
  toFun := modToStageZeroLinearValue I P n
  map_add' := modToStageZeroLinear_add I P n
  map_smul' := modToStageZeroLinear_smul I P n

/-- Degree-one comparison after reducing the conormal module modulo `I^{n+1}`. -/
theorem modToStageOneLinear_wellDefined [IsNoetherianRing A] [Fintype ι] (n : ℕ)
    (x y : (naiveCotangent I P).X 1)
    (h : (HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n)
      (naiveCotangent I P) 1) x =
      (HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n)
        (naiveCotangent I P) 1) y) :
    cotangentToStage I P n x = cotangentToStage I P n y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply cotangentToStage_eq_zero_of_projection I P n
  change (HomologicalComplex.ModIdeal.projectionLinear (stageIdeal I n)
    (naiveCotangent I P) 1) (x - y) = 0
  rw [map_sub, h, sub_self]

private def modToStageOneLinearValue [IsNoetherianRing A] [Fintype ι] (n : ℕ)
    (x : (modComplex I P n).X 1) : (stageComplexRestrict I P n).X 1 :=
  Quotient.liftOn x (cotangentToStage I P n) (fun x y h ↦
    modToStageOneLinear_wellDefined I P n x y (Quotient.sound h))

/-- The quotient comparison preserves addition. -/
private theorem modToStageOneLinear_add [IsNoetherianRing A] [Fintype ι]
    (n : ℕ) (x y : (modComplex I P n).X 1) :
    modToStageOneLinearValue I P n (x + y) =
      modToStageOneLinearValue I P n x + modToStageOneLinearValue I P n y := by
  refine Quotient.inductionOn₂ x y ?_
  intro x y
  change cotangentToStage I P n (x + y) =
    cotangentToStage I P n x + cotangentToStage I P n y
  exact cotangentToStage_add I P n x y

/-- The quotient comparison is linear over the original algebra. -/
private theorem modToStageOneLinear_smul [IsNoetherianRing A] [Fintype ι]
    (n : ℕ) (r : B) (x : (modComplex I P n).X 1) :
    modToStageOneLinearValue I P n (r • x) = r • modToStageOneLinearValue I P n x := by
  refine Quotient.inductionOn x ?_
  intro x
  change cotangentToStage I P n (r • x) = r • cotangentToStage I P n x
  exact cotangentToStage_smul I P n r x

/-- The descended comparison in degree 1. -/
@[no_expose] def modToStageOneLinear [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modComplex I P n).X 1 →ₗ[B] (stageComplexRestrict I P n).X 1 where
  toFun := modToStageOneLinearValue I P n
  map_add' := modToStageOneLinear_add I P n
  map_smul' := modToStageOneLinear_smul I P n

/-- Degree-zero component of the canonical comparison of complexes. -/
def modToStage_f_zero [Fintype ι] (n : ℕ) :
    (modComplex I P n).X 0 ⟶ (stageComplexRestrict I P n).X 0 :=
  ModuleCat.ofHom (modToStageZeroLinear I P n)

/-- Degree-one component of the canonical comparison of complexes. -/
def modToStage_f_one [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modComplex I P n).X 1 ⟶ (stageComplexRestrict I P n).X 1 :=
  ModuleCat.ofHom (modToStageOneLinear I P n)

set_option backward.isDefEq.respectTransparency false in
/-- On a completed relation, the descended comparison is its reduced conormal class. -/
theorem cotangentToStage_mk [IsNoetherianRing A] (n : ℕ) (g : P.ker) :
    cotangentToStage I P n (Extension.Cotangent.mk (P := P.toExtension) g) =
      (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
        (stageKernel I P n).toCotangent
          ⟨toStagePolynomial I n g.val, toStagePolynomial_mem_ker I P n g.property⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree `1 → 0` square of the canonical comparison commutes. -/
private theorem modToStage_one_zero_comm [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    modToStage_f_one I P n ≫ (stageComplexRestrict I P n).d 1 0 =
      (modComplex I P n).d 1 0 ≫ modToStage_f_zero I P n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  obtain ⟨g, rfl⟩ := Extension.Cotangent.mk_surjective x
  change stageJacobian I P n
      (cotangentToStage I P n (Extension.Cotangent.mk (P := P.toExtension) g)) =
    modToStageZeroOnFree I P n (jacobian P (Extension.Cotangent.mk (P := P.toExtension) g))
  rw [cotangentToStage_mk]
  ext i
  rw [stageJacobian_one_tmul, ← toStagePolynomial_pderiv, stageAlgHom_toStagePolynomial]
  change _ = Ideal.Quotient.mk (stageIdeal I n)
    (jacobian P (Extension.Cotangent.mk (P := P.toExtension) g) i)
  rw [jacobian_apply]

/-- Higher components of the canonical comparison form commutative squares. -/
private theorem modToStage_succ_comm [IsNoetherianRing A] [Fintype ι] (n k : ℕ)
    (p :
      Σ' (zero : (modComplex I P n).X k ⟶ (stageComplexRestrict I P n).X k)
        (one : (modComplex I P n).X (k + 1) ⟶ (stageComplexRestrict I P n).X (k + 1)),
        one ≫ (stageComplexRestrict I P n).d (k + 1) k =
          (modComplex I P n).d (k + 1) k ≫ zero) :
    (0 : (modComplex I P n).X (k + 2) ⟶ (stageComplexRestrict I P n).X (k + 2)) ≫
        (stageComplexRestrict I P n).d (k + 2) (k + 1) =
      (modComplex I P n).d (k + 2) (k + 1) ≫ p.2.1 :=
  by
    have hs : (stageComplexRestrict I P n).d (k + 2) (k + 1) = 0 := by
      change (ModuleCat.restrictScalars (Ideal.Quotient.mk (stageIdeal I n))).map
          ((stageComplex I P n).d (k + 2) (k + 1)) = 0
      rw [stageComplex_d_succ_succ]
      simp
    have hm : (modComplex I P n).d (k + 2) (k + 1) = 0 := by
      have hd : (naiveCotangent I P).d (k + 2) (k + 1) = 0 := by
        simp only [naiveCotangent, Algebra.NaiveCotangent.Adic.complex,
          ChainComplex.mk'_d, CategoryTheory.Limits.comp_zero]
        rfl
      have hd' : ((naiveCotangent I P).d (k + 2) (k + 1)).hom = 0 :=
        congrArg (fun f => f.hom) hd
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      induction x using Quotient.inductionOn' with
      | h x =>
        change Submodule.Quotient.mk (((naiveCotangent I P).d (k + 2) (k + 1)).hom x) = 0
        rw [hd']
        simp
    rw [hs, hm]
    simp

/-- The canonical chain map
`NL_{B/A}^∧ ⊗_B B / I^{n+1} B ⟶ NL_{B_{n+1}/A_{n+1}}` of complexes of
`B`-modules. -/
@[no_expose] def modToStage [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    modComplex I P n ⟶ stageComplexRestrict I P n :=
  ChainComplex.mkHom _ _ (modToStage_f_zero I P n) (modToStage_f_one I P n)
    (modToStage_one_zero_comm I P n)
    (fun k p ↦ ⟨0, modToStage_succ_comm I P n k p⟩)

/-- The degree-zero component of `modToStage` is the free-module comparison. -/
theorem modToStage_f_zero_eq [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modToStage I P n).f 0 = modToStage_f_zero I P n :=
  ChainComplex.mkHom_f_0 ..

/-- The degree-one component of `modToStage` is the conormal comparison. -/
theorem modToStage_f_one_eq [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modToStage I P n).f 1 = modToStage_f_one I P n :=
  ChainComplex.mkHom_f_1 ..

/-- Coordinatewise transition `(ι → B_{n+2}) → (ι → B_{n+1})`. -/
private def stageStepZeroOnFreeValue (n : ℕ) :
    (ι → (B ⧸ stageIdeal I (n + 1))) → (ι → (B ⧸ stageIdeal I n)) :=
  fun x i ↦ Submodule.factor (stageIdeal_succ_le I n) (x i)

/-- Coordinatewise quotient reduction preserves addition. -/
private theorem stageStepZeroOnFree_add (n : ℕ) (x y : (ι → (B ⧸ stageIdeal I (n + 1)))) :
    stageStepZeroOnFreeValue I n (x + y) =
      stageStepZeroOnFreeValue I n x + stageStepZeroOnFreeValue I n y := by
  funext i
  simp [stageStepZeroOnFreeValue]

/-- Coordinatewise quotient reduction commutes with scalars. -/
private theorem stageStepZeroOnFree_smul (n : ℕ) (r : B) (x : (ι → (B ⧸ stageIdeal I (n + 1)))) :
    stageStepZeroOnFreeValue I n (r • x) = r • stageStepZeroOnFreeValue I n x := by
  funext i
  simp [stageStepZeroOnFreeValue, Algebra.smul_def]

/-- Coordinatewise quotient reduction as a linear map. -/
@[no_expose] def stageStepZeroOnFree (n : ℕ) :
    (ι → (B ⧸ stageIdeal I (n + 1))) →ₗ[B] (ι → (B ⧸ stageIdeal I n)) where
  toFun := stageStepZeroOnFreeValue I n
  map_add' := stageStepZeroOnFree_add I n
  map_smul' := stageStepZeroOnFree_smul I n

/-- Coefficientwise polynomial transition `(A_{n+2})[x_ι] → (A_{n+1})[x_ι]`. -/
def stagePolyMap (n : ℕ) :
    MvPolynomial ι (stageBase I (n + 1)) →+* MvPolynomial ι (stageBase I n) :=
  MvPolynomial.map (algebraMap (stageBase I (n + 1)) (stageBase I n))

/-- Evaluation commutes with reduction of the coefficients to the preceding stage. -/
theorem stageAlgHom_stagePolyMap (n : ℕ) (g : MvPolynomial ι (stageBase I (n + 1))) :
    stageAlgHom I P n (stagePolyMap I n g) =
      Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n)
        (stageAlgHom I P (n + 1) g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [stagePolyMap, MvPolynomial.map_C, stageAlgHom, aeval_C]
    induction a using Quotient.inductionOn' with
    | h a => rfl
  | add g h hg hh => simp only [map_add, hg, hh]
  | mul_X g i hg =>
    simp only [map_mul, stagePolyMap, MvPolynomial.map_X, stageAlgHom_X] at *
    rw [hg]
    rfl

/-- The polynomial transition sends the stage kernel at `n+1` into the stage kernel at `n`. -/
theorem stagePolyMap_mem_ker (n : ℕ) {g : MvPolynomial ι (stageBase I (n + 1))}
    (hg : g ∈ stageKernel I P (n + 1)) :
    stagePolyMap I n g ∈ stageKernel I P n := by
  change stageAlgHom I P n (stagePolyMap I n g) = 0
  rw [stageAlgHom_stagePolyMap]
  exact (congrArg _ (show stageAlgHom I P (n + 1) g = 0 from hg)).trans (map_zero _)

private def stageStepOneOnKerValue (n : ℕ) (g : stageKernel I P (n + 1)) :
    (ModuleCat.restrictScalars (stageAlgHom I P (n + 1)).toRingHom).obj
      ((ModuleCat.restrictScalars
        (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))).obj
          (stageConormal I P n)) :=
  (1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n), (stageAlgHom I P n).toRingHom]
    ((stageKernel I P n).toCotangent
      ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩)

/-- Reduction of stage relations to tensor-conormal classes preserves addition. -/
private theorem stageStepOneOnKer_add (n : ℕ) (g h : stageKernel I P (n + 1)) :
    stageStepOneOnKerValue I P n (g + h) =
      stageStepOneOnKerValue I P n g + stageStepOneOnKerValue I P n h := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  let g' : stageKernel I P n := ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩
  let h' : stageKernel I P n := ⟨stagePolyMap I n h.val, stagePolyMap_mem_ker I P n h.property⟩
  have he : (⟨stagePolyMap I n (g + h).val,
      stagePolyMap_mem_ker I P n (g + h).property⟩ : stageKernel I P n) = g' + h' :=
    Subtype.ext (map_add (stagePolyMap I n) g.val h.val)
  change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent _ = _
  rw [he, map_add, TensorProduct.tmul_add]
  rfl

/-- Reduction of stage relations is linear for the source polynomial action. -/
private theorem stageStepOneOnKer_smul (n : ℕ)
    (r : MvPolynomial ι (stageBase I (n + 1))) (g : stageKernel I P (n + 1)) :
    stageStepOneOnKerValue I P n (r • g) = r • stageStepOneOnKerValue I P n g := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  let g' : stageKernel I P n := ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩
  have he : (⟨stagePolyMap I n (r • g).val,
      stagePolyMap_mem_ker I P n (r • g).property⟩ : stageKernel I P n) = stagePolyMap I n r • g' :=
    Subtype.ext (map_mul (stagePolyMap I n) r g.val)
  change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent _ = _
  rw [he, map_smul, TensorProduct.tmul_smul]
  change (stageAlgHom I P n (stagePolyMap I n r) * 1) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
    (stageKernel I P n).toCotangent g' =
    (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n)
      (stageAlgHom I P (n + 1) r) * 1) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
        (stageKernel I P n).toCotangent g'
  rw [stageAlgHom_stagePolyMap]

/-- A stage relation maps to one tensor the conormal class of its reduction. -/
@[no_expose] def stageStepOneOnKer (n : ℕ) :
    stageKernel I P (n + 1) →ₗ[MvPolynomial ι (stageBase I (n + 1))]
      (ModuleCat.restrictScalars (stageAlgHom I P (n + 1)).toRingHom).obj
      ((ModuleCat.restrictScalars
        (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))).obj
          (stageConormal I P n)) where
  toFun := stageStepOneOnKerValue I P n
  map_add' := stageStepOneOnKer_add I P n
  map_smul' := stageStepOneOnKer_smul I P n

/-- Reduction of stage relations annihilates the square of the source kernel. -/
theorem stageStepOneOnKer_square (n : ℕ) :
    (stageKernel I P (n + 1) • ⊤ :
      Submodule (MvPolynomial ι (stageBase I (n + 1))) (stageKernel I P (n + 1))) ≤
        LinearMap.ker (stageStepOneOnKer I P n) := by
  letI := (stageAlgHom I P n).toRingHom.toAlgebra
  intro x hx
  change stageStepOneOnKer I P n x = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr g _
    let r' : stageKernel I P n := ⟨stagePolyMap I n r, stagePolyMap_mem_ker I P n hr⟩
    let g' : stageKernel I P n := ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩
    have he : (⟨stagePolyMap I n (r • g).val,
        stagePolyMap_mem_ker I P n (r • g).property⟩ : stageKernel I P n) =
        stagePolyMap I n r • g' := Subtype.ext (map_mul (stagePolyMap I n) r g.val)
    change (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
      (stageKernel I P n).toCotangent _ = 0
    rw [he, map_smul, Ideal.Cotangent.smul_eq_zero_of_mem r'.property, TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

private def conormalDescend {R S : Type u} [CommRing R] [CommRing S]
    (J : Ideal R) (f : R →+* S) (M : ModuleCat S)
    (g : J →ₗ[R] (ModuleCat.restrictScalars f).obj M)
    (hg : (J • ⊤ : Submodule R J) ≤ LinearMap.ker g) :
    ModuleCat.of R J.Cotangent ⟶ (ModuleCat.restrictScalars f).obj M :=
  ModuleCat.ofHom (X := ModuleCat.of R J.Cotangent)
    (Y := (ModuleCat.restrictScalars f).obj M) (Submodule.liftQ _ g hg)

private def stageStepCotangentMap (n : ℕ) :
    ModuleCat.of (MvPolynomial ι (stageBase I (n + 1)))
      (stageKernel I P (n + 1)).Cotangent ⟶
    (ModuleCat.restrictScalars (stageAlgHom I P (n + 1)).toRingHom).obj
      ((ModuleCat.restrictScalars
        (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))).obj
          (stageConormal I P n)) :=
  conormalDescend (stageKernel I P (n + 1)) (stageAlgHom I P (n + 1)).toRingHom
    ((ModuleCat.restrictScalars
      (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))).obj
        (stageConormal I P n))
    (stageStepOneOnKer I P n) (stageStepOneOnKer_square I P n)

private def stageStepTensorMap (n : ℕ) :
    stageConormal I P (n + 1) ⟶
      (ModuleCat.restrictScalars
        (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))).obj
          (stageConormal I P n) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (stageAlgHom I P (n + 1)).toRingHom (stageStepCotangentMap I P n)

private def stageStepOneValue (n : ℕ) (x : stageConormal I P (n + 1)) :
    (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj
      (stageConormal I P n) :=
  (stageStepTensorMap I P n).hom x

/-- The tensor-conormal transition preserves addition. -/
private theorem stageStepOneLinear_add (n : ℕ) (x y : stageConormal I P (n + 1)) :
    stageStepOneValue I P n (x + y) =
      stageStepOneValue I P n x + stageStepOneValue I P n y := by
  exact (stageStepTensorMap I P n).hom.map_add x y

/-- The tensor-conormal transition is `B`-linear. -/
private theorem stageStepOneLinear_smul (n : ℕ) (r : B)
    (x : (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I (n + 1)))).obj
      (stageConormal I P (n + 1))) :
    stageStepOneValue I P n (r • x) = r • stageStepOneValue I P n x := by
  exact (stageStepTensorMap I P n).hom.map_smul r x

/-- The canonical transition between stage tensor-conormal modules, restricted to `B`. -/
@[no_expose] def stageStepOneLinear (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I (n + 1)))).obj
      (stageConormal I P (n + 1)) →ₗ[B]
    (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I n))).obj (stageConormal I P n) where
  toFun := stageStepOneValue I P n
  map_add' := stageStepOneLinear_add I P n
  map_smul' := stageStepOneLinear_smul I P n

/-- The degree-zero transition reduces each variable coefficient along the
canonical quotient map. -/
theorem stageStepZeroOnFree_apply (n : ℕ)
    (x : ι → B ⧸ stageIdeal I (n + 1)) (i : ι) :
    stageStepZeroOnFree I n x i =
      Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n) (x i) := by
  change Submodule.factor (stageIdeal_succ_le I n) (x i) = _
  induction x i using Quotient.inductionOn' with
  | h b => rfl

/-- Degree-zero component of the stage transition of restricted complexes. -/
def stageStep_f_zero [Fintype ι] (n : ℕ) :
    (stageComplexRestrict I P (n + 1)).X 0 ⟶ (stageComplexRestrict I P n).X 0 :=
  ModuleCat.ofHom (stageStepZeroOnFree I n)

/-- Degree-one component of the stage transition of restricted complexes. -/
def stageStep_f_one [Fintype ι] (n : ℕ) :
    (stageComplexRestrict I P (n + 1)).X 1 ⟶ (stageComplexRestrict I P n).X 1 :=
  ModuleCat.ofHom (stageStepOneLinear I P n)

private theorem stageStepCotangentMap_toCotangent (n : ℕ)
    (g : stageKernel I P (n + 1)) :
    (stageStepCotangentMap I P n).hom ((stageKernel I P (n + 1)).toCotangent g) =
      ((1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n),
        (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent
          ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩ :
        stageConormal I P n) := by
  change (Submodule.liftQ _ (stageStepOneOnKer I P n) _) _ = _
  erw [Submodule.liftQ_apply]
  rfl

private theorem fromExtendScalars_tmul {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {X : ModuleCat R} {Y : ModuleCat S}
    (g : X ⟶ (ModuleCat.restrictScalars f).obj Y) (s : S) (x : X) :
    (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f g).hom
        (s ⊗ₜ[R, f] x) = @SMul.smul S Y inferInstance s (g.hom x) := by
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply]
  rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The conormal transition on a relation tensored with one is relation reduction. -/
theorem stageStepOneLinear_one_tmul (n : ℕ) (g : stageKernel I P (n + 1)) :
    stageStepOneLinear I P n
      ((1 : B ⧸ stageIdeal I (n + 1)) ⊗ₜ[_, (stageAlgHom I P (n + 1)).toRingHom]
        (stageKernel I P (n + 1)).toCotangent g) =
      (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
        (stageKernel I P n).toCotangent
          ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩ := by
  change (stageStepTensorMap I P n).hom _ = _
  dsimp only [stageStepTensorMap]
  have ht := fromExtendScalars_tmul (stageAlgHom I P (n + 1)).toRingHom
    (stageStepCotangentMap I P n) 1 ((stageKernel I P (n + 1)).toCotangent g)
  have hs := ModuleCat.restrictScalars.smul_def
    (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))
    (M := stageConormal I P n) (1 : B ⧸ stageIdeal I (n + 1))
    ((stageStepCotangentMap I P n).hom ((stageKernel I P (n + 1)).toCotangent g))
  rw [map_one] at hs
  have hu : (1 : B ⧸ stageIdeal I n) •
      (show stageConormal I P n from
        (stageStepCotangentMap I P n).hom ((stageKernel I P (n + 1)).toCotangent g)) =
      (stageStepCotangentMap I P n).hom ((stageKernel I P (n + 1)).toCotangent g) := one_smul _ _
  exact ht.trans (hs.trans (hu.trans (stageStepCotangentMap_toCotangent I P n g)))

set_option backward.isDefEq.respectTransparency false in
/-- The degree `1 → 0` square of the stage transition commutes. -/
private theorem stageStep_one_zero_comm [Fintype ι] (n : ℕ) :
    stageStep_f_one I P n ≫ (stageComplexRestrict I P n).d 1 0 =
      (stageComplexRestrict I P (n + 1)).d 1 0 ≫ stageStep_f_zero I P n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r q =>
    change B ⧸ stageIdeal I (n + 1) at r
    change (stageKernel I P (n + 1)).Cotangent at q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective (stageKernel I P (n + 1)) q
    let t : (ModuleCat.restrictScalars (algebraMap B (B ⧸ stageIdeal I (n + 1)))).obj
        (stageConormal I P (n + 1)) :=
      (1 : B ⧸ stageIdeal I (n + 1))
        ⊗ₜ[_, (stageAlgHom I P (n + 1)).toRingHom] (stageKernel I P (n + 1)).toCotangent g
    have ht :
        Ideal.Quotient.mk (stageIdeal I (n + 1)) b
          ⊗ₜ[_, (stageAlgHom I P (n + 1)).toRingHom] (stageKernel I P (n + 1)).toCotangent g =
        b • t := by
      change _ = (Ideal.Quotient.mk (stageIdeal I (n + 1)) b * 1)
        ⊗ₜ[_, (stageAlgHom I P (n + 1)).toRingHom] (stageKernel I P (n + 1)).toCotangent g
      rw [mul_one]
    rw [ht, map_smul, map_smul]
    congr 1
    change stageJacobian I P n (stageStepOneLinear I P n _) =
      stageStepZeroOnFree I n (stageJacobian I P (n + 1) _)
    rw [stageStepOneLinear_one_tmul]
    ext i
    rw [stageJacobian_one_tmul, stageStepZeroOnFree_apply, stageJacobian_one_tmul]
    change stageAlgHom I P n (MvPolynomial.pderiv i (MvPolynomial.map _ g.val)) = _
    rw [MvPolynomial.pderiv_map, ← stageAlgHom_stagePolyMap]
    rfl

/-- Higher components of the stage transition form commutative squares. -/
private theorem stageStep_succ_comm [Fintype ι] (n k : ℕ)
    (p :
      Σ' (zero :
          (stageComplexRestrict I P (n + 1)).X k ⟶ (stageComplexRestrict I P n).X k)
        (one :
          (stageComplexRestrict I P (n + 1)).X (k + 1) ⟶
            (stageComplexRestrict I P n).X (k + 1)),
        one ≫ (stageComplexRestrict I P n).d (k + 1) k =
          (stageComplexRestrict I P (n + 1)).d (k + 1) k ≫ zero) :
    (0 :
          (stageComplexRestrict I P (n + 1)).X (k + 2) ⟶
            (stageComplexRestrict I P n).X (k + 2)) ≫
        (stageComplexRestrict I P n).d (k + 2) (k + 1) =
      (stageComplexRestrict I P (n + 1)).d (k + 2) (k + 1) ≫ p.2.1 :=
  by
    have hs : (stageComplexRestrict I P n).d (k + 2) (k + 1) = 0 := by
      change (ModuleCat.restrictScalars (Ideal.Quotient.mk (stageIdeal I n))).map
          ((stageComplex I P n).d (k + 2) (k + 1)) = 0
      rw [stageComplex_d_succ_succ]
      simp
    have hs' : (stageComplexRestrict I P (n + 1)).d (k + 2) (k + 1) = 0 := by
      change (ModuleCat.restrictScalars (Ideal.Quotient.mk (stageIdeal I (n + 1)))).map
          ((stageComplex I P (n + 1)).d (k + 2) (k + 1)) = 0
      rw [stageComplex_d_succ_succ]
      simp
    rw [hs, hs']
    simp

/-- The transition map of stage complexes of `B`-modules. -/
@[no_expose] def stageSystemStep [Fintype ι] (n : ℕ) :
    stageComplexRestrict I P (n + 1) ⟶ stageComplexRestrict I P n :=
  ChainComplex.mkHom _ _ (stageStep_f_zero I P n) (stageStep_f_one I P n)
    (stageStep_one_zero_comm I P n)
    (fun k p ↦ ⟨0, stageStep_succ_comm I P n k p⟩)

/-- The inverse system `{NL_{B_{n+1}/A_{n+1}}}` of complexes of `B`-modules. -/
def stageSystem [Fintype ι] : SequentialInverseSystem (ChainComplex (ModuleCat B) ℕ) :=
  Functor.ofOpSequence (stageSystemStep I P)

/-- Stages of `stageSystem` are the restricted stage complexes. -/
theorem stageSystem_obj [Fintype ι] (n : ℕ) :
    (stageSystem I P).obj (op n) = stageComplexRestrict I P n :=
  rfl

/-- Successor maps of `stageSystem` are the restricted stage transitions. -/
theorem stageSystem_stepMap [Fintype ι] (n : ℕ) :
    SequentialInverseSystem.stepMap (stageSystem I P) n = stageSystemStep I P n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (stageSystemStep I P) n

/-- Reducing a completed polynomial commutes with passage to the preceding stage. -/
theorem stagePolyMap_toStagePolynomial (n : ℕ) (g : polynomialCompletion A I ι) :
    stagePolyMap I n (toStagePolynomial I (n + 1) g) = toStagePolynomial I n g := by
  let K := polynomialIdeal A I ι
  have h₀ : (K ^ (n + 1) • ⊤ : Ideal (MvPolynomial ι A)) ≤ K ^ (n + 1) := by simp
  have h₁ : (K ^ (n + 1 + 1) • ⊤ : Ideal (MvPolynomial ι A)) ≤ K ^ (n + 1 + 1) := by simp
  let f₀ := Ideal.Quotient.liftₐ (K ^ (n + 1))
    (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1)))) (toStagePolynomial_ker (ι := ι) I n)
  let f₁ := Ideal.Quotient.liftₐ (K ^ (n + 1 + 1))
    (mapAlgHom (Ideal.Quotient.mkₐ A (I ^ (n + 1 + 1)))) (toStagePolynomial_ker (ι := ι) I (n + 1))
  change stagePolyMap I n (f₁ (AdicCompletion.evalₐ K (n + 1 + 1) g)) =
    f₀ (AdicCompletion.evalₐ K (n + 1) g)
  rw [← AdicCompletion.factor_eval_eq_evalₐ K g h₀,
    ← AdicCompletion.factor_eval_eq_evalₐ K g h₁]
  have he := g.property (Nat.le_succ (n + 1))
  change AdicCompletion.transitionMap K (MvPolynomial ι A) (Nat.le_succ (n + 1))
      (AdicCompletion.eval K _ (n + 1 + 1) g) = AdicCompletion.eval K _ (n + 1) g at he
  rw [← he]
  generalize AdicCompletion.eval K (MvPolynomial ι A) (n + 1 + 1) g = q
  induction q using Quotient.inductionOn' with
  | h f =>
    change MvPolynomial.map (algebraMap (stageBase I (n + 1)) (stageBase I n))
      (MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1 + 1))) f) =
        MvPolynomial.map (Ideal.Quotient.mk (I ^ (n + 1))) f
    rw [MvPolynomial.map_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical comparison with respect to successor transitions. -/
theorem modToStage_naturality [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modSystem I P).map (homOfLE (Nat.le_add_right n 1)).op ≫ modToStage I P n =
      modToStage I P (n + 1) ≫
        (stageSystem I P).map (homOfLE (Nat.le_add_right n 1)).op := by
  simp only [modSystem, stageSystem, Functor.ofOpSequence_map_homOfLE_succ]
  ext k : 1
  cases k with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Quotient.inductionOn x ?_
    intro x
    change modToStageZeroOnFree I P n x =
      stageStepZeroOnFree I n (modToStageZeroOnFree I P (n + 1) x)
    funext i
    rfl
  | succ k =>
    cases k with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Quotient.inductionOn x ?_
      intro x
      change cotangentToStage I P n x = stageStepOneLinear I P n (cotangentToStage I P (n + 1) x)
      obtain ⟨g, rfl⟩ := Extension.Cotangent.mk_surjective x
      rw [cotangentToStage_mk, cotangentToStage_mk, stageStepOneLinear_one_tmul]
      apply congrArg (fun q : stageKernel I P n ↦
        (1 : B ⧸ stageIdeal I n) ⊗ₜ[_, (stageAlgHom I P n).toRingHom]
          (stageKernel I P n).toCotangent q)
      apply Subtype.ext
      exact (stagePolyMap_toStagePolynomial I n g.val).symm
    | succ k =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (stageComplex_componentSuccSuccIsoUnit I P n k).toLinearEquiv.injective
        (Subsingleton.elim _ _)

/-- The canonical comparison as a morphism of inverse systems of complexes. -/
def modToStageNatTrans [IsNoetherianRing A] [Fintype ι] : modSystem I P ⟶ stageSystem I P :=
  NatTrans.ofOpSequence (modToStage I P) (modToStage_naturality I P)

/-- Components of `modToStageNatTrans` are the chain maps `modToStage`. -/
theorem modToStageNatTrans_app [IsNoetherianRing A] [Fintype ι] (n : ℕ) :
    (modToStageNatTrans I P).app (op n) = modToStage I P n :=
  rfl

/-- The derived inverse system `{NL_{B/A}^∧ ⊗_B B / I^{n+1} B}` in `D(B)`. -/
def modDerivedSystem [Fintype ι] : SequentialInverseSystem (DerivedCategory (ModuleCat B)) :=
  modSystem I P ⋙
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat B) ⋙ DerivedCategory.Q

/-- Stages of `modDerivedSystem` are the derived images of `modComplex`. -/
theorem modDerivedSystem_obj [Fintype ι] (n : ℕ) :
    (modDerivedSystem I P).obj (op n) =
      DerivedCategory.Q.obj ((modComplex I P n).extend ComplexShape.embeddingDownNat) :=
  rfl

/-- The derived inverse system `{NL_{B_{n+1}/A_{n+1}}}` in `D(B)`. -/
def stageDerivedSystem [Fintype ι] : SequentialInverseSystem (DerivedCategory (ModuleCat B)) :=
  stageSystem I P ⋙
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat B) ⋙ DerivedCategory.Q

/-- Stages of `stageDerivedSystem` are the derived images of the restricted stage
complexes. -/
theorem stageDerivedSystem_obj [Fintype ι] (n : ℕ) :
    (stageDerivedSystem I P).obj (op n) =
      DerivedCategory.Q.obj
        ((stageComplexRestrict I P n).extend ComplexShape.embeddingDownNat) :=
  rfl

/-- The canonical comparison, whiskered to a morphism of inverse systems in `D(B)`. -/
def modToStageDerivedNatTrans [IsNoetherianRing A] [Fintype ι] :
    modDerivedSystem I P ⟶ stageDerivedSystem I P :=
  Functor.whiskerRight
    (Functor.whiskerRight (modToStageNatTrans I P)
      (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat B)))
    DerivedCategory.Q

/-- The sequential pro-morphism in `D(B)` represented by the derived comparison. -/
def modToStageDerivedHom [IsNoetherianRing A] [Fintype ι] :
    Pro.SequentialHom (modDerivedSystem I P) (stageDerivedSystem I P) :=
  Pro.SequentialHom.ofNatTrans (modToStageDerivedNatTrans I P)

/-- The derived comparison representative uses the identity reindexing. -/
theorem modToStageDerivedHom_reindex [IsNoetherianRing A] [Fintype ι] :
    (modToStageDerivedHom I P).reindex = OrderHom.id := by
  exact Pro.SequentialHom.ofNatTrans_reindex _

section OrdinaryTransitions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable [IsNoetherianRing A]

/-- The ordinary polynomial presentation at a positive adic stage. -/
abbrev stageOrdinaryGenerators (n : ℕ) :
    Generators (stageBase I n) (B ⧸ stageIdeal I n) ι :=
  stageGeneratorsOfSurjective I P n (stageAlgHom_surjective I P n)

/-- The ordinary stage complex, regarded as a complex of `B`-modules. -/
abbrev stageOrdinaryComplex (n : ℕ) : ChainComplex (ModuleCat B) ℕ :=
  (Extension.NaiveCotangent.complex (stageOrdinaryGenerators I P n).toExtension).restrictScalarsAlong
    (Ideal.Quotient.mk (stageIdeal I n))

/-- Restriction of the explicit stage comparison to `B`. -/
def stageComplexRestrictIsoOrdinary [Fintype ι] (n : ℕ) :
    stageComplexRestrict I P n ≅ stageOrdinaryComplex I P n :=
  ((ModuleCat.restrictScalars (Ideal.Quotient.mk (stageIdeal I n))).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapIso
      (stageComplexIsoOrdinary I P n (stageAlgHom_surjective I P n))

local instance stageTransitionAlgebra (n : ℕ) :
    Algebra (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n) :=
  (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n)).toAlgebra

local instance stageTransitionBaseAlgebra (n : ℕ) :
    Algebra (stageBase I (n + 1)) (B ⧸ stageIdeal I n) :=
  ((algebraMap (stageBase I n) (B ⧸ stageIdeal I n)).comp
    (algebraMap (stageBase I (n + 1)) (stageBase I n))).toAlgebra

local instance stageTransitionBaseTower (n : ℕ) :
    IsScalarTower (stageBase I (n + 1)) (stageBase I n) (B ⧸ stageIdeal I n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

local instance stageTransitionTargetTower (n : ℕ) :
    IsScalarTower (stageBase I (n + 1)) (B ⧸ stageIdeal I (n + 1))
      (B ⧸ stageIdeal I n) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    induction x using Quotient.inductionOn' with
    | h a => rfl

local instance stageTransitionBTower (n : ℕ) :
    IsScalarTower B (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Successive ordinary presentations are connected by coefficient reduction,
with every variable sent to the same variable. -/
def stageGeneratorsStep (n : ℕ) :
    (stageOrdinaryGenerators I P (n + 1)).Hom (stageOrdinaryGenerators I P n) where
  val := MvPolynomial.X
  aeval_val i := by
    rw [aeval_X]
    rfl

/-- The underlying map of ordinary presentations is the original coefficient
reduction, rather than a map transported through the comparison isomorphisms. -/
theorem stageGeneratorsStep_toRingHom (n : ℕ) :
    (stageGeneratorsStep I P n).toExtensionHom.toRingHom = stagePolyMap I n := by
  change (aeval (R := stageBase I (n + 1))
    (X : ι → MvPolynomial ι (stageBase I n))).toRingHom = stagePolyMap I n
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [stagePolyMap]
  · intro i
    simp [stagePolyMap]

/-- The ordinary stage transition supplied by the shared target-changing
cotangent API, restricted to `B`. -/
def stageOrdinaryStep (n : ℕ) :
    stageOrdinaryComplex I P (n + 1) ⟶ stageOrdinaryComplex I P n := by
  let f := Extension.NaiveCotangent.RestrictScalars.map
    (stageGeneratorsStep I P n).toExtensionHom
  let e := ModuleCat.restrictScalarsComp'
    (Ideal.Quotient.mk (stageIdeal I (n + 1)))
    (algebraMap (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n))
    (Ideal.Quotient.mk (stageIdeal I n)) (by ext b; rfl)
  exact ((ModuleCat.restrictScalars (Ideal.Quotient.mk (stageIdeal I (n + 1)))).mapHomologicalComplex
      (ComplexShape.down ℕ)).map f ≫
    (NatIso.mapHomologicalComplex e.symm (ComplexShape.down ℕ)).hom.app
      (Extension.NaiveCotangent.complex (stageOrdinaryGenerators I P n).toExtension)

omit [IsNoetherianRing A] in
/-- On a pure relation tensor the coordinate transition reduces its scalar
and its polynomial relation. -/
theorem stageStepOneLinear_tmul (n : ℕ) (r : B ⧸ stageIdeal I (n + 1))
    (g : stageKernel I P (n + 1)) :
    stageStepOneLinear I P n
      (r ⊗ₜ[MvPolynomial ι (stageBase I (n + 1)),
        (stageAlgHom I P (n + 1)).toRingHom] (stageKernel I P (n + 1)).toCotangent g) =
      algebraMap (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n) r •
        ((1 : B ⧸ stageIdeal I n) ⊗ₜ[MvPolynomial ι (stageBase I n),
          (stageAlgHom I P n).toRingHom] (stageKernel I P n).toCotangent
            ⟨stagePolyMap I n g.val, stagePolyMap_mem_ker I P n g.property⟩ :
          stageConormal I P n) := by
  change (stageStepTensorMap I P n).hom _ = _
  dsimp only [stageStepTensorMap]
  have ht := fromExtendScalars_tmul (stageAlgHom I P (n + 1)).toRingHom
    (stageStepCotangentMap I P n) r ((stageKernel I P (n + 1)).toCotangent g)
  have hs := ModuleCat.restrictScalars.smul_def
    (Ideal.quotientMap (stageIdeal I n) (RingHom.id B) (stageIdeal_succ_le I n))
    (M := stageConormal I P n) r
    ((stageStepCotangentMap I P n).hom ((stageKernel I P (n + 1)).toCotangent g))
  exact ht.trans (hs.trans (congrArg
    (fun y : stageConormal I P n ↦
      algebraMap (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n) r • y)
    (stageStepCotangentMap_toCotangent I P n g)))

/-- The ordinary transition on conormals agrees with relation reduction under
the explicit scalar-extension comparisons. -/
theorem stageConormalOrdinaryIso_step (n : ℕ) (x : stageConormal I P (n + 1)) :
    Extension.Cotangent.map (stageGeneratorsStep I P n).toExtensionHom
        ((stageConormalOrdinaryIso I P (n + 1)
          (stageAlgHom_surjective I P (n + 1))).hom.hom x) =
      (stageConormalOrdinaryIso I P n (stageAlgHom_surjective I P n)).hom.hom
        (stageStepOneLinear I P n x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(stageConormalOrdinaryIso I P (n + 1)
      (stageAlgHom_surjective I P (n + 1))).hom.hom.map_zero,
      (Extension.Cotangent.map (stageGeneratorsStep I P n).toExtensionHom).map_zero,
      (stageStepOneLinear I P n).map_zero,
      (stageConormalOrdinaryIso I P n (stageAlgHom_surjective I P n)).hom.hom.map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r q =>
    change B ⧸ stageIdeal I (n + 1) at r
    change (stageKernel I P (n + 1)).Cotangent at q
    obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective (stageKernel I P (n + 1)) q
    rw [stageConormalOrdinaryIso_tmul, stageStepOneLinear_tmul]
    rw [(Extension.Cotangent.map (stageGeneratorsStep I P n).toExtensionHom).map_smul,
      (stageConormalOrdinaryIso I P n (stageAlgHom_surjective I P n)).hom.hom.map_smul]
    erw [stageConormalOrdinaryIso_tmul I P n (stageAlgHom_surjective I P n)]
    rw [one_smul]
    change (algebraMap (B ⧸ stageIdeal I (n + 1)) (B ⧸ stageIdeal I n) r) •
        Extension.Cotangent.map (stageGeneratorsStep I P n).toExtensionHom
          (Extension.Cotangent.mk g) = _
    rw [Extension.Cotangent.map_mk]
    congr 1
    apply congrArg Extension.Cotangent.mk
    apply Subtype.ext
    exact DFunLike.congr_fun (stageGeneratorsStep_toRingHom I P n) g.val

/-- In variable coordinates the ordinary cotangent-space transition reduces
each coefficient along the quotient map. -/
theorem stageCotangentSpaceEquiv_symm_step [Fintype ι] (n : ℕ)
    (x : ι → B ⧸ stageIdeal I (n + 1)) :
    Extension.CotangentSpace.map (stageGeneratorsStep I P n).toExtensionHom
        ((stageCotangentSpaceEquiv I P (n + 1)
          (stageAlgHom_surjective I P (n + 1))).symm x) =
      (stageCotangentSpaceEquiv I P n (stageAlgHom_surjective I P n)).symm
        (stageStepZeroOnFree I n x) := by
  classical
  simp only [stageCotangentSpaceEquiv, Module.Basis.equivFun_symm_apply,
    map_sum, map_smul, Generators.cotangentSpaceBasis_apply, stageStepZeroOnFree_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  erw [Extension.CotangentSpace.map_tmul,
    Generators.Hom.toExtensionHom_toAlgHom_apply, Generators.Hom.toAlgHom_X]
  rw [map_one]
  rfl

/-- The comparison with the ordinary model commutes with the canonical
successor transitions after restriction to `B`. -/
theorem stageComplexIsoOrdinary_naturality [Fintype ι] (n : ℕ) :
    (stageComplexRestrictIsoOrdinary I P (n + 1)).hom ≫ stageOrdinaryStep I P n =
      stageSystemStep I P n ≫ (stageComplexRestrictIsoOrdinary I P n).hom := by
  ext k : 1
  cases k with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Extension.CotangentSpace.map (stageGeneratorsStep I P n).toExtensionHom
        ((stageCotangentSpaceEquiv I P (n + 1)
          (stageAlgHom_surjective I P (n + 1))).symm x) =
      (stageCotangentSpaceEquiv I P n (stageAlgHom_surjective I P n)).symm
        (stageStepZeroOnFree I n x)
    exact stageCotangentSpaceEquiv_symm_step I P n x
  | succ k =>
    cases k with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (Extension.NaiveCotangent.liftEquiv
        (stageOrdinaryGenerators I P n).toExtension).injective
      change Extension.Cotangent.map (stageGeneratorsStep I P n).toExtensionHom
          ((stageConormalOrdinaryIso I P (n + 1)
            (stageAlgHom_surjective I P (n + 1))).hom.hom x) =
        (stageConormalOrdinaryIso I P n (stageAlgHom_surjective I P n)).hom.hom
          (stageStepOneLinear I P n x)
      exact stageConormalOrdinaryIso_step I P n x
    | succ k =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : x = 0 :=
        (stageComplex_componentSuccSuccIsoUnit I P (n + 1) k).toLinearEquiv.injective
          (Subsingleton.elim _ _)
      simp [hx]

/-- The ordinary inverse system uses the shared presentation-induced maps. -/
def stageOrdinarySystem : SequentialInverseSystem (ChainComplex (ModuleCat B) ℕ) :=
  Functor.ofOpSequence (stageOrdinaryStep I P)

/-- The coordinate and ordinary stage systems are canonically isomorphic. -/
def stageSystemIsoOrdinary [Fintype ι] : stageSystem I P ≅ stageOrdinarySystem I P := by
  let α : stageSystem I P ⟶ stageOrdinarySystem I P :=
    NatTrans.ofOpSequence (fun n ↦ (stageComplexRestrictIsoOrdinary I P n).hom) (by
      intro n
      simpa only [stageSystem, stageOrdinarySystem, Functor.ofOpSequence_map_homOfLE_succ]
        using (stageComplexIsoOrdinary_naturality I P n).symm)
  exact NatIso.ofComponents (fun n ↦ stageComplexRestrictIsoOrdinary I P n.unop)
    (fun f ↦ α.naturality f)

end OrdinaryTransitions

end Algebra.NaiveCotangent.Adic
