module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal

universe u v

noncomputable section

@[expose] public section

open MvPolynomial

namespace MvPolynomial

/-- For an injective finite-type domain extension of a polynomial ring over an algebraically closed
field, the nonzero fiber over the origin has dimension between the total dimension minus the
number of variables and the total dimension minus one. -/
theorem ringKrullDim_map_idealOfVars_bounds
    {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    {n : ℕ} [NeZero n] [Algebra (MvPolynomial (Fin n) k) A]
    [Algebra.FiniteType (MvPolynomial (Fin n) k) A]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) A))
    (hne : Ideal.map (algebraMap (MvPolynomial (Fin n) k) A) (idealOfVars (Fin n) k) ≠ ⊤) :
    ringKrullDim
        (A ⧸ Ideal.map (algebraMap (MvPolynomial (Fin n) k) A) (idealOfVars (Fin n) k)) + 1 ≤
      ringKrullDim A ∧
    ringKrullDim A ≤
      ringKrullDim
          (A ⧸ Ideal.map (algebraMap (MvPolynomial (Fin n) k) A) (idealOfVars (Fin n) k)) + n :=
  sorry

/-- The finite-type chart sending each generator `X i` to itself when `(i : ℕ) + r < n` and to
`X 0 * X i` otherwise. -/
def fiberDimHom (k : Type u) [CommRing k] (n : ℕ) [NeZero n] (r : ℕ) :
    MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
  (aeval fun i : Fin n ↦ if (i : ℕ) + r < n then X i else X (0 : Fin n) * X i).toRingHom

/-- The generators evaluated by `fiberDimHom`. -/
theorem fiberDimHom_X (k : Type u) [CommRing k] (n : ℕ) [NeZero n] (r : ℕ) (i : Fin n) :
    fiberDimHom k n r (X i) = if (i : ℕ) + r < n then X i else X 0 * X i :=
  by simp [fiberDimHom, aeval_def]

/-- `fiberDimHom k n r` is injective over a field. -/
theorem fiberDimHom_injective (k : Type u) [Field k] (n : ℕ) [NeZero n] (r : ℕ) :
    Function.Injective (fiberDimHom k n r) :=
  sorry

/-- `fiberDimHom k n r` is of finite type. -/
theorem fiberDimHom_finiteType (k : Type u) [CommRing k] (n : ℕ) [NeZero n] (r : ℕ) :
    (fiberDimHom k n r).FiniteType :=
  by
    classical
    letI : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) :=
      (fiberDimHom k n r).toAlgebra
    change @Algebra.FiniteType (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)
      _ _ (fiberDimHom k n r).toAlgebra
    let S := Algebra.adjoin (MvPolynomial (Fin n) k)
      (Set.range (X : Fin n → MvPolynomial (Fin n) k))
    have hS_mem : ∀ p : MvPolynomial (Fin n) k, p ∈ S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
          rw [← show fiberDimHom k n r (C a) = C a by simp [fiberDimHom]]
          exact S.algebraMap_mem (C a)
      | add p q hp hq => exact S.add_mem hp hq
      | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
    have hS : S = ⊤ := top_unique (fun p _ => hS_mem p)
    refine ⟨?_⟩
    refine ⟨Finset.univ.image (X : Fin n → MvPolynomial (Fin n) k), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hS

/-- Over a nontrivial coefficient ring, the origin ideal remains proper after extension along
`fiberDimHom k n r`. -/
theorem map_idealOfVars_fiberDimHom_ne_top
    (k : Type u) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] (r : ℕ) :
    Ideal.map (fiberDimHom k n r) (idealOfVars (Fin n) k) ≠ ⊤ :=
  by
    let e : MvPolynomial (Fin n) k →+* k :=
      MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 0)
    intro htop
    have hle : Ideal.map e (Ideal.map (fiberDimHom k n r) (idealOfVars (Fin n) k)) ≤ ⊥ := by
      rw [Ideal.map_map]
      refine Ideal.map_le_iff_le_comap.mpr ?_
      rw [idealOfVars]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      by_cases h : (i : ℕ) + r < n <;> simp [e, fiberDimHom, h]
    rw [htop, Ideal.map_top] at hle
    have h1 : (1 : k) ∈ (⊥ : Ideal k) := hle (by simp)
    simpa using h1

/-- For `r < n`, the closed fiber of `fiberDimHom` has Krull dimension `r`. -/
theorem ringKrullDim_map_fiberDimHom {k : Type u} [Field k] [IsAlgClosed k]
    {n r : ℕ} [NeZero n] (hr : r < n) :
    ringKrullDim
        (MvPolynomial (Fin n) k ⧸ Ideal.map (fiberDimHom k n r) (idealOfVars (Fin n) k)) = r :=
  sorry

/-- The chart sending `X 0` to `X 0 * X 1` and `X 1` to `X 0 * X 2`. -/
def unequalComponentsHom (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 3) k :=
  (aeval fun i ↦ if i = 0 then X 0 * X 1 else X 0 * X 2).toRingHom

/-- `unequalComponentsHom` sends `X 0` to `X 0 * X 1`. -/
theorem unequalComponentsHom_X_zero (k : Type u) [CommRing k] :
    unequalComponentsHom k (X (0 : Fin 2)) = X (0 : Fin 3) * X 1 :=
  by simp [unequalComponentsHom, aeval_def]

/-- `unequalComponentsHom` sends `X 1` to `X 0 * X 2`. -/
theorem unequalComponentsHom_X_one (k : Type u) [CommRing k] :
    unequalComponentsHom k (X (1 : Fin 2)) = X (0 : Fin 3) * X 2 :=
  by simp [unequalComponentsHom, aeval_def]

/-- `unequalComponentsHom` is injective over a field. -/
theorem unequalComponentsHom_injective (k : Type u) [Field k] :
    Function.Injective (unequalComponentsHom k) := by
  let e : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    (aeval fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then X 0 else X 1).toRingHom
  have he : e.comp (unequalComponentsHom k) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, unequalComponentsHom, aeval_def]
    · intro i
      fin_cases i <;> simp [e, unequalComponentsHom, aeval_def]
  have hleft : Function.LeftInverse e (unequalComponentsHom k) :=
    fun p ↦ RingHom.congr_fun he p
  exact hleft.injective

/-- `unequalComponentsHom` is of finite type. -/
theorem unequalComponentsHom_finiteType (k : Type u) [CommRing k] :
    (unequalComponentsHom k).FiniteType :=
  by
    classical
    letI : Algebra (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 3) k) :=
      (unequalComponentsHom k).toAlgebra
    change @Algebra.FiniteType (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 3) k)
      _ _ (unequalComponentsHom k).toAlgebra
    let S := Algebra.adjoin (MvPolynomial (Fin 2) k)
      (Set.range (X : Fin 3 → MvPolynomial (Fin 3) k))
    have hS_mem : ∀ p : MvPolynomial (Fin 3) k, p ∈ S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
          rw [← show unequalComponentsHom k (C a) = C a by simp [unequalComponentsHom]]
          exact S.algebraMap_mem (C a)
      | add p q hp hq => exact S.add_mem hp hq
      | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
    have hS : S = ⊤ := top_unique (fun p _ => hS_mem p)
    refine ⟨?_⟩
    refine ⟨Finset.univ.image (X : Fin 3 → MvPolynomial (Fin 3) k), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hS

/-- Over a nontrivial coefficient ring, the origin ideal remains proper after extension along
`unequalComponentsHom`. -/
theorem map_idealOfVars_unequalComponentsHom_ne_top
    (k : Type u) [CommRing k] [Nontrivial k] :
    Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k) ≠ ⊤ :=
  by
    let e : MvPolynomial (Fin 3) k →+* k :=
      MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 0)
    intro htop
    have hle : Ideal.map e (Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k)) ≤ ⊥ := by
      rw [Ideal.map_map]
      refine Ideal.map_le_iff_le_comap.mpr ?_
      rw [idealOfVars]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [e, unequalComponentsHom]
    rw [htop, Ideal.map_top] at hle
    have h1 : (1 : k) ∈ (⊥ : Ideal k) := hle (by simp)
    simpa using h1

/-- The ideal `(X 0)` in `MvPolynomial (Fin 3) k`. -/
def planePrime (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {X (0 : Fin 3)}

/-- The ideal `(X 1, X 2)` in `MvPolynomial (Fin 3) k`. -/
def linePrime (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {X (1 : Fin 3), X 2}

/-- The extended origin ideal is contained in `planePrime`. -/
theorem map_idealOfVars_le_planePrime (k : Type u) [CommRing k] :
    Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k) ≤ planePrime k :=
  by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    rw [idealOfVars]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change unequalComponentsHom k (X (0 : Fin 2)) ∈ planePrime k
      rw [unequalComponentsHom_X_zero]
      exact (planePrime k).mul_mem_right (X (1 : Fin 3))
        (Ideal.subset_span (show X (0 : Fin 3) ∈ {X (0 : Fin 3)} by simp))
    · change unequalComponentsHom k (X (1 : Fin 2)) ∈ planePrime k
      rw [unequalComponentsHom_X_one]
      exact (planePrime k).mul_mem_right (X (2 : Fin 3))
        (Ideal.subset_span (show X (0 : Fin 3) ∈ {X (0 : Fin 3)} by simp))

/-- The extended origin ideal is contained in `linePrime`. -/
theorem map_idealOfVars_le_linePrime (k : Type u) [CommRing k] :
    Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k) ≤ linePrime k :=
  by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    rw [idealOfVars]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change unequalComponentsHom k (X (0 : Fin 2)) ∈ linePrime k
      rw [unequalComponentsHom_X_zero]
      simpa [mul_comm] using (linePrime k).mul_mem_left (X (0 : Fin 3))
        (Ideal.subset_span (show X (1 : Fin 3) ∈ {X (1 : Fin 3), X 2} by simp))
    · change unequalComponentsHom k (X (1 : Fin 2)) ∈ linePrime k
      rw [unequalComponentsHom_X_one]
      simpa [mul_comm] using (linePrime k).mul_mem_left (X (0 : Fin 3))
        (Ideal.subset_span (show X (2 : Fin 3) ∈ {X (1 : Fin 3), X 2} by simp))

/-- Set `X 0` to zero, with inverse induced by renaming along `Fin.succ`. -/
private def closedFiberPlaneQuotientEquiv (k : Type u) [CommRing k] :
    (MvPolynomial (Fin 3) k ⧸ planePrime k) ≃+* MvPolynomial (Fin 2) k := by
  let f : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    eval₂Hom C (Fin.cases 0 X)
  have hf : planePrime k ≤ RingHom.ker f := by
    simp [planePrime, Ideal.span_le, RingHom.mem_ker, f]
  let g := Ideal.Quotient.lift (planePrime k) f (fun p hp ↦ hf hp)
  let h := (Ideal.Quotient.mk (planePrime k)).comp (rename Fin.succ).toRingHom
  refine RingEquiv.ofRingHom g h ?_ ?_
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, h, f]
    · intro i
      simp [g, h, f]
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, h, f]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hx : Ideal.Quotient.mk (planePrime k) (X 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        simp [g, h, f, hx]
      · simp [g, h, f]

/-- Set the last two variables to zero, with inverse sending the remaining variable to `X 0`. -/
private def closedFiberLineQuotientEquiv (k : Type u) [CommRing k] :
    (MvPolynomial (Fin 3) k ⧸ linePrime k) ≃+* MvPolynomial (Fin 1) k := by
  let f : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 1) k :=
    eval₂Hom C (Fin.cases (X 0) (fun _ ↦ 0))
  have hf : linePrime k ≤ RingHom.ker f := by
    simp [linePrime, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      RingHom.mem_ker, f]
    exact ⟨rfl, rfl⟩
  let g := Ideal.Quotient.lift (linePrime k) f (fun p hp ↦ hf hp)
  let h := (Ideal.Quotient.mk (linePrime k)).comp
    (rename (fun _ : Fin 1 ↦ (0 : Fin 3))).toRingHom
  refine RingEquiv.ofRingHom g h ?_ ?_
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, h, f]
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [g, h, f, hi]
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, h, f]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [g, h, f]
      · have hx : Ideal.Quotient.mk (linePrime k) (X j.succ) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          apply Ideal.subset_span
          fin_cases j <;> simp
        simp [g, h, f, hx]

/-- `planePrime` is prime over a field. -/
instance planePrime.instIsPrime (k : Type u) [Field k] : (planePrime k).IsPrime := by
  exact Ideal.isPrime_span_singleton_of_prime (X_prime (i := (0 : Fin 3)))

/-- `linePrime` is prime over a field. -/
instance linePrime.instIsPrime (k : Type u) [Field k] : (linePrime k).IsPrime := by
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  exact (closedFiberLineQuotientEquiv k).toMulEquiv.isDomain _

/-- `planePrime` is a minimal prime of the closed-fiber ideal. -/
theorem planePrime_mem_minimalPrimes (k : Type u) [Field k] :
    planePrime k ∈
      (Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k)).minimalPrimes := by
  refine ⟨⟨inferInstance, map_idealOfVars_le_planePrime k⟩, ?_⟩
  intro q hq hle
  have hmul : X (0 : Fin 3) * X 1 ∈ q := by
    simpa only [unequalComponentsHom_X_zero] using
      hq.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (0 : Fin 2))))
  rcases hq.1.mem_or_mem hmul with h | h
  · exact Ideal.span_le.mpr (by simpa using h)
  · have hnot : X (1 : Fin 3) ∉ planePrime k := by
      simp [planePrime, Ideal.mem_span_singleton, X_dvd_X]
    exact False.elim (hnot (hle h))

/-- `linePrime` is a minimal prime of the closed-fiber ideal. -/
theorem linePrime_mem_minimalPrimes (k : Type u) [Field k] :
    linePrime k ∈
      (Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k)).minimalPrimes := by
  refine ⟨⟨inferInstance, map_idealOfVars_le_linePrime k⟩, ?_⟩
  intro q hq hle
  have hnot : X (0 : Fin 3) ∉ linePrime k := by
    let e : MvPolynomial (Fin 3) k →+* k :=
      eval₂Hom (RingHom.id k) (fun i ↦ if i = 0 then 1 else 0)
    have hker : linePrime k ≤ RingHom.ker e := by
      rw [linePrime, Ideal.span_le]
      simp [Set.insert_subset_iff, Set.singleton_subset_iff, RingHom.mem_ker, e]
    intro h
    have := RingHom.mem_ker.mp (hker h)
    simpa [e] using this
  have hzero : X (0 : Fin 3) ∉ q := fun h ↦ hnot (hle h)
  have h1 : X (1 : Fin 3) ∈ q := by
    have hm : X (0 : Fin 3) * X 1 ∈ q := by
      simpa only [unequalComponentsHom_X_zero] using
        hq.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (0 : Fin 2))))
    exact (hq.1.mem_or_mem hm).resolve_left hzero
  have h2 : X (2 : Fin 3) ∈ q := by
    have hm : X (0 : Fin 3) * X 2 ∈ q := by
      simpa only [unequalComponentsHom_X_one] using
        hq.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (1 : Fin 2))))
    exact (hq.1.mem_or_mem hm).resolve_left hzero
  apply Ideal.span_le.mpr
  simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] using
    And.intro h1 h2

/-- The quotient by `planePrime` has Krull dimension `2`. -/
theorem ringKrullDim_quotient_planePrime (k : Type u) [Field k] :
    ringKrullDim (MvPolynomial (Fin 3) k ⧸ planePrime k) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv (closedFiberPlaneQuotientEquiv k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp [Nat.card_eq_fintype_card, ringKrullDim_eq_zero_of_field]

/-- The quotient by `linePrime` has Krull dimension `1`. -/
theorem ringKrullDim_quotient_linePrime (k : Type u) [Field k] :
    ringKrullDim (MvPolynomial (Fin 3) k ⧸ linePrime k) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (closedFiberLineQuotientEquiv k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp [Nat.card_eq_fintype_card, ringKrullDim_eq_zero_of_field]

/-- The closed fiber of `unequalComponentsHom` has minimal components of unequal Krull dimension. -/
theorem ringKrullDim_planePrime_ne_linePrime {k : Type u} [Field k] [IsAlgClosed k] :
    planePrime k ∈
        (Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k)).minimalPrimes ∧
    linePrime k ∈
        (Ideal.map (unequalComponentsHom k) (idealOfVars (Fin 2) k)).minimalPrimes ∧
    ringKrullDim (MvPolynomial (Fin 3) k ⧸ planePrime k) ≠
      ringKrullDim (MvPolynomial (Fin 3) k ⧸ linePrime k) := by
  refine ⟨planePrime_mem_minimalPrimes k, linePrime_mem_minimalPrimes k, ?_⟩
  rw [ringKrullDim_quotient_planePrime, ringKrullDim_quotient_linePrime]
  norm_num

end MvPolynomial
