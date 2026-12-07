module

public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.ZMod.Basic
public import ReasLib.LinearAlgebra.Quotient.Descent

public section

noncomputable section

open Polynomial
open scoped TensorProduct

universe u

namespace PurelyInseparableTrace.Higher

variable (p : ℕ) (hp : p.Prime)
variable (Λ R : Type u) [CommRing Λ] [CommRing R]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable (a : R)

/-- The power basis of `R[x]/(x ^ p - a)` used to extract coefficients in the higher trace. -/
private noncomputable def powerBasis :
    PowerBasis R (AdjoinRoot (X ^ p - C a)) :=
  AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hp.ne_zero)

/-- The generator of `powerBasis` is the distinguished root of `x ^ p - a`. -/
private theorem powerBasis_gen :
    (powerBasis p hp R a).gen = AdjoinRoot.root (X ^ p - C a) := rfl

/-- The dimension of `powerBasis` is `p`. -/
private theorem powerBasis_dim : (powerBasis p hp R a).dim = p := by
  exact Polynomial.natDegree_X_pow_sub_C

/-- The basis index selecting the coefficient of `x ^ (p - 1)`. -/
private theorem topIndex_lt : p - 1 < (powerBasis p hp R a).dim := by
  rw [powerBasis_dim]
  exact Nat.sub_lt hp.pos Nat.zero_lt_one

/-- The basis index selecting the coefficient of `x ^ (p - 1)`. -/
private def topIndex : Fin (powerBasis p hp R a).dim :=
  ⟨p - 1, topIndex_lt p hp R a⟩

/-- The natural-number value of `topIndex` is `p - 1`. -/
private theorem topIndex_val : (topIndex p hp R a : ℕ) = p - 1 := rfl

/-- A scalar from the base ring has only a constant power-basis coordinate. -/
private theorem powerBasis_coord_algebraMap
    (i : Fin (powerBasis p hp R a).dim) (r : R) :
    (powerBasis p hp R a).basis.coord i (algebraMap R (AdjoinRoot (X ^ p - C a)) r) =
      if (i : ℕ) = 0 then r else 0 := by
  classical
  let z : Fin (powerBasis p hp R a).dim :=
    ⟨0, by rw [powerBasis_dim]; exact hp.pos⟩
  have hz : (powerBasis p hp R a).basis z = 1 := by
    rw [PowerBasis.basis_eq_pow]
    exact pow_zero _
  have hr : algebraMap R (AdjoinRoot (X ^ p - C a)) r =
      r • (powerBasis p hp R a).basis z := by
    rw [hz, Algebra.smul_def, mul_one]
  rw [hr, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  have hzi : (z = i) ↔ (i : ℕ) = 0 := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp only [hzi, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The coordinates of a power in the power basis are Kronecker deltas. -/
private theorem powerBasis_coord_pow
    (i j : Fin (powerBasis p hp R a).dim) :
    (powerBasis p hp R a).basis.coord i ((powerBasis p hp R a).gen ^ (j : ℕ)) =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  classical
  rw [← PowerBasis.basis_eq_pow, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply]
  simp only [Fin.ext_iff, eq_comm]

/-- The distinguished root has just its degree-one coordinate. -/
private theorem powerBasis_coord_root (i : Fin (powerBasis p hp R a).dim) :
    (powerBasis p hp R a).basis.coord i (AdjoinRoot.root (X ^ p - C a)) =
      if (i : ℕ) = 1 then 1 else 0 := by
  let o : Fin (powerBasis p hp R a).dim :=
    ⟨1, by rw [powerBasis_dim]; exact hp.one_lt⟩
  simpa only [o, Fin.val_mk, pow_one, powerBasis_gen] using
    powerBasis_coord_pow p hp R a i o

/-- The top coordinate of a scalar multiple of a basis power is nonzero only at `p - 1`. -/
private theorem powerBasis_top_coord_mul_pow (r : R) (i : Fin p) :
    (powerBasis p hp R a).basis.coord (topIndex p hp R a)
        (algebraMap R (AdjoinRoot (X ^ p - C a)) r *
          (AdjoinRoot.root (X ^ p - C a)) ^ (i : ℕ)) =
      if (i : ℕ) = p - 1 then r else 0 := by
  classical
  let q : Fin (powerBasis p hp R a).dim :=
    ⟨i, by rw [powerBasis_dim]; exact i.isLt⟩
  rw [← Algebra.smul_def]
  change (powerBasis p hp R a).basis.coord (topIndex p hp R a)
    (r • (powerBasis p hp R a).gen ^ (q : ℕ)) = _
  rw [map_smul, powerBasis_coord_pow]
  simp only [topIndex_val, q, Fin.val_mk, eq_comm, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- An exact form with a zero differential entry vanishes. -/
private theorem exact_eq_zero_of_entry (n : ℕ) (b : Fin n → R)
    (j : Fin n) (hb : b j = 0) : KaehlerDifferential.DeRham.exact Λ R n b = 0 := by
  apply KaehlerDifferential.DeRham.toExterior_injective Λ R n
  rw [map_zero]
  change KaehlerDifferential.DeRham.toExterior Λ R n
    (KaehlerDifferential.DeRham.basic Λ R n 1 b) = 0
  rw [KaehlerDifferential.DeRham.toExterior_basic]
  simp only [DifferentialOperator.DeRham.basicForm, one_smul]
  rcases n with _ | _ | n
  · exact Fin.elim0 j
  · have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    change KaehlerDifferential.D Λ R (b 0) = 0
    rw [← hj, hb, map_zero]
  · exact (exteriorPower.ιMulti R (n + 2)).map_coord_zero j (by rw [hb, map_zero])

/-- The contribution of a basic form `b₀ db₁ ∧ ... ∧ dbₙ` to the higher trace.

Each element of `R[x]/(x ^ p - a)` is expanded in the power basis.  One differential factor
contributes its formal `dx` term, the remaining factors contribute coefficient differentials,
and the coefficient of `x ^ (p - 1)` is wedged with `da`. -/
noncomputable def basicTraceValue (n : ℕ)
    (b₀ : AdjoinRoot (X ^ p - C a))
    (b : Fin n → AdjoinRoot (X ^ p - C a)) :
    KaehlerDifferential.DeRham.Form Λ R n :=
  let P := powerBasis p hp R a
  ∑ i₀ : Fin P.dim, ∑ i : Fin n → Fin P.dim, ∑ j : Fin n,
    P.basis.coord (topIndex p hp R a)
        (algebraMap R (AdjoinRoot (X ^ p - C a)) (P.basis.coord i₀ b₀) *
          P.gen ^ (i₀ : ℕ) *
          ∏ k : Fin n, if k = j then
            algebraMap R (AdjoinRoot (X ^ p - C a))
                (((i k : ℕ) : R) * P.basis.coord (i k) (b k)) *
              P.gen ^ ((i k : ℕ) - 1)
          else P.gen ^ (i k : ℕ)) •
      KaehlerDifferential.DeRham.exact Λ R n fun k ↦
        if k = j then a else P.basis.coord (i k) (b k)

/-- A basic form all of whose differential entries come from `R` has no `dx` contribution. -/
private theorem basicTraceValue_algebraMap (n : ℕ)
    (b₀ : AdjoinRoot (X ^ p - C a)) (b : Fin n → R) :
    basicTraceValue p hp Λ R a n b₀ (fun k ↦ algebraMap R _ (b k)) = 0 := by
  classical
  unfold basicTraceValue
  apply Finset.sum_eq_zero
  intro i₀ _
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hc : ((i j : ℕ) : R) *
      (powerBasis p hp R a).basis.coord (i j) (algebraMap R _ (b j)) = 0 := by
    rw [powerBasis_coord_algebraMap]
    split_ifs with h
    · simp [h]
    · simp
  have hprod : (∏ k : Fin n, if k = j then
      algebraMap R (AdjoinRoot (X ^ p - C a))
          (((i k : ℕ) : R) * (powerBasis p hp R a).basis.coord (i k)
            (algebraMap R _ (b k))) * (powerBasis p hp R a).gen ^ ((i k : ℕ) - 1)
      else (powerBasis p hp R a).gen ^ (i k : ℕ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [ite_true, hc, map_zero, zero_mul]
  rw [hprod, mul_zero, map_zero, zero_smul]

/-- With base-ring differential entries followed by `dx`, the trace extracts the top
coordinate of the coefficient and replaces `dx` by `da`. -/
private theorem basicTraceValue_snoc_root (t : ℕ)
    (b₀ : AdjoinRoot (X ^ p - C a)) (b : Fin t → R) :
    basicTraceValue p hp Λ R a (t + 1) b₀
        (Fin.snoc (fun k ↦ algebraMap R _ (b k)) (AdjoinRoot.root (X ^ p - C a))) =
      (powerBasis p hp R a).basis.coord (topIndex p hp R a) b₀ •
        KaehlerDifferential.DeRham.exact Λ R (t + 1) (Fin.snoc b a) := by
  classical
  let P := powerBasis p hp R a
  let z : Fin P.dim := ⟨0, by rw [powerBasis_dim]; exact hp.pos⟩
  let o : Fin P.dim := ⟨1, by rw [powerBasis_dim]; exact hp.one_lt⟩
  let B : Fin (t + 1) → AdjoinRoot (X ^ p - C a) :=
    Fin.snoc (fun k ↦ algebraMap R (AdjoinRoot (X ^ p - C a)) (b k))
      (AdjoinRoot.root (X ^ p - C a))
  let U : Fin (t + 1) → Fin P.dim := Fin.snoc (fun _ ↦ z) o
  let C' (i : Fin (t + 1) → Fin P.dim) (j : Fin (t + 1)) :=
    ∏ k : Fin (t + 1), if k = j then
      algebraMap R (AdjoinRoot (X ^ p - C a))
          (((i k : ℕ) : R) * P.basis.coord (i k) (B k)) * P.gen ^ ((i k : ℕ) - 1)
    else P.gen ^ (i k : ℕ)
  let E (i : Fin (t + 1) → Fin P.dim) (j : Fin (t + 1)) :=
    KaehlerDifferential.DeRham.exact Λ R (t + 1)
      (fun k ↦ if k = j then a else P.basis.coord (i k) (B k))
  let F (i₀ : Fin P.dim) (i : Fin (t + 1) → Fin P.dim) (j : Fin (t + 1)) :=
    P.basis.coord (topIndex p hp R a)
        (algebraMap R (AdjoinRoot (X ^ p - C a)) (P.basis.coord i₀ b₀) *
          P.gen ^ (i₀ : ℕ) * C' i j) • E i j
  change (∑ i₀, ∑ i, ∑ j, F i₀ i j) = _
  have hcoord (q : Fin P.dim) (r : R) :
      P.basis.coord q (algebraMap R (AdjoinRoot (X ^ p - C a)) r) =
        if (q : ℕ) = 0 then r else 0 :=
    powerBasis_coord_algebraMap p hp R a q r
  have hroot (q : Fin P.dim) :
      P.basis.coord q (AdjoinRoot.root (X ^ p - C a)) =
        if (q : ℕ) = 1 then 1 else 0 :=
    powerBasis_coord_root p hp R a q
  have hconst (q : Fin P.dim) (r : R) :
      ((q : ℕ) : R) * P.basis.coord q (algebraMap R _ r) = 0 := by
    rw [hcoord]
    split_ifs with h
    · simp [h]
    · simp
  have hother (i₀ : Fin P.dim) (i : Fin (t + 1) → Fin P.dim)
      (j : Fin (t + 1)) (hj : j ≠ Fin.last t) : F i₀ i j = 0 := by
    cases j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
        have hC : C' i j.castSucc = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j.castSucc)
          simp only [ite_true, B, Fin.snoc_castSucc, hconst, map_zero, zero_mul]
        simp only [F, hC, mul_zero, map_zero, zero_smul]
  have hsumj (i₀ : Fin P.dim) (i : Fin (t + 1) → Fin P.dim) :
      (∑ j, F i₀ i j) = F i₀ i (Fin.last t) := by
    apply Finset.sum_eq_single (Fin.last t)
    · intro j _ hj
      exact hother i₀ i j hj
    · simp
  have hsum (i₀ : Fin P.dim) : (∑ i, F i₀ i (Fin.last t)) =
      P.basis.coord (topIndex p hp R a)
          (algebraMap R (AdjoinRoot (X ^ p - C a)) (P.basis.coord i₀ b₀) *
            P.gen ^ (i₀ : ℕ)) •
        KaehlerDifferential.DeRham.exact Λ R (t + 1) (Fin.snoc b a) := by
    rw [Finset.sum_eq_single U]
    · have hC : C' U (Fin.last t) = 1 := by
        apply Finset.prod_eq_one
        intro k _
        cases k using Fin.lastCases with
        | last =>
            simp only [U, B, Fin.snoc_last, ite_true, o, Fin.val_mk,
              Nat.cast_one, one_mul, hroot, Nat.sub_self, pow_zero, mul_one, map_one]
        | cast k =>
            simp only [U, Fin.snoc_castSucc, Fin.castSucc_ne_last, ite_false,
              z, Fin.val_mk, pow_zero]
      have hE : E U (Fin.last t) =
          KaehlerDifferential.DeRham.exact Λ R (t + 1) (Fin.snoc b a) := by
        dsimp only [E]
        congr 1
        funext k
        cases k using Fin.lastCases with
        | last => simp
        | cast k =>
            simp only [U, B, Fin.snoc_castSucc, Fin.castSucc_ne_last, ite_false,
              hcoord, z, Fin.val_mk, ite_true]
      simp only [F, hC, mul_one, hE]
    · intro i _ hi
      by_cases hlast : i (Fin.last t) = o
      · have hexists : ∃ k : Fin t, i k.castSucc ≠ z := by
          by_contra h
          apply hi
          funext k
          cases k using Fin.lastCases with
          | last => simpa only [U, Fin.snoc_last] using hlast
          | cast k =>
              simpa only [U, Fin.snoc_castSucc] using not_not.mp (not_exists.mp h k)
        obtain ⟨k, hk⟩ := hexists
        have hkval : (i k.castSucc : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        have hE : E i (Fin.last t) = 0 := by
          apply exact_eq_zero_of_entry Λ R (t + 1) _ k.castSucc
          simp only [Fin.castSucc_ne_last, ite_false, B, Fin.snoc_castSucc,
            hcoord, if_neg hkval]
        simp only [F, hE, smul_zero]
      · have hval : (i (Fin.last t) : ℕ) ≠ 1 := fun h ↦ hlast (Fin.ext h)
        have hc : ((i (Fin.last t) : ℕ) : R) *
            P.basis.coord (i (Fin.last t)) (B (Fin.last t)) = 0 := by
          simp only [B, Fin.snoc_last, hroot, if_neg hval, mul_zero]
        have hC : C' i (Fin.last t) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last t))
          simp only [ite_true, hc, map_zero, zero_mul]
        simp only [F, hC, mul_zero, map_zero, zero_smul]
    · simp
  simp_rw [hsumj, hsum]
  rw [← Finset.sum_smul, ← map_sum]
  have hrepr : (∑ i₀ : Fin P.dim,
      algebraMap R (AdjoinRoot (X ^ p - C a)) (P.basis.coord i₀ b₀) *
        P.gen ^ (i₀ : ℕ)) = b₀ := by
    simpa only [Module.Basis.coord_apply, PowerBasis.basis_eq_pow, Algebra.smul_def] using
      P.basis.sum_repr b₀
  rw [hrepr]

/-- `basicTraceValue` is additive in the coefficient of a basic form. -/
private theorem basicTraceValue_add (n : ℕ) (b : Fin n → AdjoinRoot (X ^ p - C a))
    (b₀ b₀' : AdjoinRoot (X ^ p - C a)) :
    basicTraceValue p hp Λ R a n (b₀ + b₀') b =
      basicTraceValue p hp Λ R a n b₀ b + basicTraceValue p hp Λ R a n b₀' b := by
  classical
  simp only [basicTraceValue, map_add, add_mul, add_smul, Finset.sum_add_distrib]

/-- `basicTraceValue` is `R`-linear in the coefficient of a basic form. -/
private theorem basicTraceValue_smul (n : ℕ) (b : Fin n → AdjoinRoot (X ^ p - C a))
    (r : R) (b₀ : AdjoinRoot (X ^ p - C a)) :
    basicTraceValue p hp Λ R a n (r • b₀) b =
      r • basicTraceValue p hp Λ R a n b₀ b := by
  classical
  have hmap (c : R) :
      algebraMap R (AdjoinRoot (X ^ p - C a)) (r • c) =
        r • algebraMap R (AdjoinRoot (X ^ p - C a)) c := by
    simpa only [Algebra.linearMap_apply] using
      (Algebra.linearMap R (AdjoinRoot (X ^ p - C a))).map_smul r c
  unfold basicTraceValue
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i₀ _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, hmap, smul_mul_assoc, smul_mul_assoc, map_smul, smul_smul,
    smul_eq_mul]

/-- The `R`-linear contribution of the coefficient of one formal basic form. -/
private noncomputable def basicTraceLinear (n : ℕ)
    (b : Fin n → AdjoinRoot (X ^ p - C a)) :
    AdjoinRoot (X ^ p - C a) →ₗ[R]
      KaehlerDifferential.DeRham.Form Λ R n where
  toFun := fun b₀ ↦ basicTraceValue p hp Λ R a n b₀ b
  map_add' := basicTraceValue_add p hp Λ R a n b
  map_smul' := basicTraceValue_smul p hp Λ R a n b

/-- Evaluation of `basicTraceLinear` is `basicTraceValue`. -/
private theorem basicTraceLinear_apply (n : ℕ)
    (b : Fin n → AdjoinRoot (X ^ p - C a))
    (b₀ : AdjoinRoot (X ^ p - C a)) :
    basicTraceLinear p hp Λ R a n b b₀ = basicTraceValue p hp Λ R a n b₀ b := rfl

/-- The higher trace rule on the free module generated by basic relative forms. -/
private noncomputable def freeTrace (n : ℕ) :
    KaehlerDifferential.DeRham.Free (AdjoinRoot (X ^ p - C a)) n →ₗ[R]
      KaehlerDifferential.DeRham.Form Λ R n :=
  Finsupp.lsum R fun x ↦
    (basicTraceLinear p hp Λ R a n x.2).comp (LinearMap.mulRight R x.1)

/-- `freeTrace` sends a formal basic generator to its explicit trace value. -/
private theorem freeTrace_single (n : ℕ)
    (x : KaehlerDifferential.DeRham.Generator (AdjoinRoot (X ^ p - C a)) n)
    (c : AdjoinRoot (X ^ p - C a)) :
    freeTrace p hp Λ R a n (Finsupp.single x c) =
      basicTraceValue p hp Λ R a n (c * x.1) x.2 := by
  rw [freeTrace, Finsupp.lsum_single]
  rfl

/-- The explicit higher trace kills the scalar-restricted relations between basic forms. -/
private theorem relations_le_ker_freeTrace (n : ℕ) :
    (KaehlerDifferential.DeRham.relations Λ
        (AdjoinRoot (X ^ p - C a)) n).restrictScalars R ≤
      LinearMap.ker (freeTrace p hp Λ R a n) := sorry

/-- The higher trace induced by the explicit rule on representatives. -/
noncomputable def trace (n : ℕ) :
    RestrictScalars R (AdjoinRoot (X ^ p - C a))
        (KaehlerDifferential.DeRham.Form Λ (AdjoinRoot (X ^ p - C a)) n) →ₗ[R]
      KaehlerDifferential.DeRham.Form Λ R n :=
  KaehlerDifferential.DeRham.descendRestrictScalars Λ (AdjoinRoot (X ^ p - C a)) R n
    (freeTrace p hp Λ R a n)
    (relations_le_ker_freeTrace p hp Λ R a n)

/-- Descent evaluates the trace at a quotient class by the rule on representatives. -/
private theorem trace_quotient (n : ℕ)
    (x : KaehlerDifferential.DeRham.Free (AdjoinRoot (X ^ p - C a)) n) :
    trace p hp Λ R a n
      (KaehlerDifferential.DeRham.quotientRestrictScalars Λ
        (AdjoinRoot (X ^ p - C a)) R n x) =
      freeTrace p hp Λ R a n x := by
  exact KaehlerDifferential.DeRham.descendRestrictScalars_quotient _ _ _ _ _ _ x

/-- The canonical higher trace evaluates on a basic form by `basicTraceValue`. -/
theorem trace_basic (n : ℕ) (b₀ : AdjoinRoot (X ^ p - C a))
    (b : Fin n → AdjoinRoot (X ^ p - C a)) :
    PurelyInseparableTrace.Higher.trace p hp Λ R a n (KaehlerDifferential.DeRham.basic Λ
      (AdjoinRoot (X ^ p - C a)) n b₀ b) =
        basicTraceValue p hp Λ R a n b₀ b := by
  change trace p hp Λ R a n
    (KaehlerDifferential.DeRham.quotientRestrictScalars Λ
      (AdjoinRoot (X ^ p - C a)) R n (Finsupp.single (b₀, b) 1)) = _
  rw [trace_quotient, freeTrace_single, one_mul]

/-- The coefficient of a formal generator can be absorbed into its basic-form coefficient. -/
private theorem quotient_single_eq_basic (n : ℕ)
    (x : KaehlerDifferential.DeRham.Generator R n) (c : R) :
    (KaehlerDifferential.DeRham.relations Λ R n).mkQ (Finsupp.single x c) =
      KaehlerDifferential.DeRham.basic Λ R n (c * x.1) x.2 := by
  apply (Submodule.Quotient.eq _).mpr
  change (Finsupp.linearCombination R fun x : KaehlerDifferential.DeRham.Generator R n ↦
    DifferentialOperator.DeRham.basicForm (KaehlerDifferential.D Λ R) n x.1 x.2)
    (Finsupp.single x c - Finsupp.single (c * x.1, x.2) 1) = 0
  simp [DifferentialOperator.DeRham.basicForm, mul_smul]

variable {Λ R}
variable {S : Type u} [CommRing S] [Algebra R S] [Algebra Λ S]
variable [IsScalarTower Λ R S]

/-- The commutative square expressing functoriality of relative forms along `R → S`. -/
private theorem algebraMap_square :
    (algebraMap Λ S).comp (RingHom.id Λ) =
      (algebraMap R S).comp (algebraMap Λ R) := by
  ext x
  exact IsScalarTower.algebraMap_apply Λ R S x

/-- Pullback of relative forms along the extension `R → S`. -/
noncomputable def pullback (n : ℕ) :
    KaehlerDifferential.DeRham.Form Λ R n →ₛₗ[algebraMap R S]
      KaehlerDifferential.DeRham.Form Λ S n :=
  KaehlerDifferential.DeRham.formMap (RingHom.id Λ) (algebraMap R S)
    algebraMap_square n

/-- Pullback applies the algebra map entrywise to a basic relative form. -/
theorem pullback_basic (n : ℕ) (b₀ : R) (b : Fin n → R) :
    pullback (Λ := Λ) (R := R) (S := S) n
        (KaehlerDifferential.DeRham.basic Λ R n b₀ b) =
      KaehlerDifferential.DeRham.basic Λ S n (algebraMap R S b₀)
        (fun i ↦ algebraMap R S (b i)) := by
  exact KaehlerDifferential.DeRham.formMap_basic _ _ _ n b₀ b

/-- The square defining transport of relative forms along an `R`-algebra equivalence commutes. -/
private theorem equivalence_square {T : Type u} [CommRing T] [Algebra R T] [Algebra Λ T]
    [IsScalarTower Λ R T] (e : S ≃ₐ[R] T) :
    (algebraMap Λ T).comp (RingHom.id Λ) =
      e.toRingEquiv.toRingHom.comp (algebraMap Λ S) := by
  ext x
  change algebraMap Λ T x = e (algebraMap Λ S x)
  rw [IsScalarTower.algebraMap_apply Λ R T,
    IsScalarTower.algebraMap_apply Λ R S, e.commutes]

/-- Transport of relative forms along an `R`-algebra equivalence is additive. -/
private theorem transport_add {T : Type u} [CommRing T] [Algebra R T] [Algebra Λ T]
    [IsScalarTower Λ R T] (e : S ≃ₐ[R] T) (n : ℕ)
    (x y : KaehlerDifferential.DeRham.Form Λ S n) :
    KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
        (equivalence_square e) n (x + y) =
      KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
          (equivalence_square e) n x +
        KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
          (equivalence_square e) n y := by
  exact map_add _ x y

/-- Transport of relative forms along an `R`-algebra equivalence is `R`-linear. -/
private theorem transport_smul {T : Type u} [CommRing T] [Algebra R T] [Algebra Λ T]
    [IsScalarTower Λ R T] (e : S ≃ₐ[R] T) (n : ℕ) (r : R)
    (x : RestrictScalars R S (KaehlerDifferential.DeRham.Form Λ S n)) :
    KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
        (equivalence_square e) n (r • x) =
      @SMul.smul R (RestrictScalars R T (KaehlerDifferential.DeRham.Form Λ T n))
        inferInstance r (KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
        (equivalence_square e) n x) := by
  change KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
    (equivalence_square e) n
      ((algebraMap R S r) • (show KaehlerDifferential.DeRham.Form Λ S n from x)) =
      (algebraMap R T r) •
        KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
          (equivalence_square e) n x
  rw [map_smulₛₗ]
  exact congrArg (fun c ↦ c •
    KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
      (equivalence_square e) n x) (e.commutes r)

/-- Transport of relative forms along an `R`-algebra equivalence, viewed over `R`. -/
private noncomputable def transport {T : Type u} [CommRing T] [Algebra R T] [Algebra Λ T]
    [IsScalarTower Λ R T] (e : S ≃ₐ[R] T) (n : ℕ) :
    RestrictScalars R S (KaehlerDifferential.DeRham.Form Λ S n) →ₗ[R]
      RestrictScalars R T (KaehlerDifferential.DeRham.Form Λ T n) where
  toFun := KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
    (equivalence_square e) n
  map_add' := transport_add (Λ := Λ) (R := R) e n
  map_smul' := transport_smul (Λ := Λ) (R := R) e n

/-- Transport applies the algebra equivalence entrywise to a basic relative form. -/
private theorem transport_basic {T : Type u} [CommRing T] [Algebra R T] [Algebra Λ T]
    [IsScalarTower Λ R T] (e : S ≃ₐ[R] T) (n : ℕ) (b₀ : S) (b : Fin n → S) :
    transport e n (KaehlerDifferential.DeRham.basic Λ S n b₀ b) =
      KaehlerDifferential.DeRham.basic Λ T n (e b₀) (fun i ↦ e (b i)) := by
  change KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
    (equivalence_square e) n (KaehlerDifferential.DeRham.basic Λ S n b₀ b) = _
  exact KaehlerDifferential.DeRham.formMap_basic _ _ _ n b₀ b

/-- Transport of a scalar multiple of a pulled-back basic form keeps its differential entries
in the base ring. -/
private theorem transport_smul_pullback_basic {T : Type u} [CommRing T]
    [Algebra R T] [Algebra Λ T] [IsScalarTower Λ R T]
    (e : S ≃ₐ[R] T) (n : ℕ) (s : S) (b₀ : R) (b : Fin n → R) :
    transport e n (s • pullback n (KaehlerDifferential.DeRham.basic Λ R n b₀ b)) =
      KaehlerDifferential.DeRham.basic Λ T n (e s * algebraMap R T b₀)
        (fun k ↦ algebraMap R T (b k)) := by
  change KaehlerDifferential.DeRham.formMap (RingHom.id Λ) e.toRingEquiv.toRingHom
    (equivalence_square e) n (s • pullback n
      (KaehlerDifferential.DeRham.basic Λ R n b₀ b)) = _
  rw [map_smulₛₗ, pullback_basic, KaehlerDifferential.DeRham.formMap_basic]
  change e s • KaehlerDifferential.DeRham.basic Λ T n (e (algebraMap R S b₀))
    (fun k ↦ e (algebraMap R S (b k))) = _
  simp only [e.commutes]
  rw [KaehlerDifferential.DeRham.basic_eq_smul_exact,
    KaehlerDifferential.DeRham.basic_eq_smul_exact, smul_smul]

/-- The higher trace for an `R`-algebra presented as `R[x]/(x ^ p - a)`. -/
noncomputable def traceOfEquiv (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a)) (n : ℕ) :
    RestrictScalars R S (KaehlerDifferential.DeRham.Form Λ S n) →ₗ[R]
      KaehlerDifferential.DeRham.Form Λ R n :=
  (PurelyInseparableTrace.Higher.trace p hp Λ R a n).comp (transport e n)

/-- `traceOfEquiv` is the canonical trace after transport to the standard power presentation. -/
private theorem traceOfEquiv_apply (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a)) (n : ℕ)
    (ω : KaehlerDifferential.DeRham.Form Λ S n) :
    traceOfEquiv p hp a e n ω =
      PurelyInseparableTrace.Higher.trace p hp Λ R a n (transport e n ω) := rfl

variable (p : ℕ) (hp : p.Prime)
variable (Λ R S : Type u) [CommRing Λ] [CommRing R] [CommRing S]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable [Algebra R S] [Algebra Λ S] [IsScalarTower Λ R S]
variable (a : R) (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a))

/-- The canonical linear higher trace the canonical `R`-linear higher trace sends
`η ∧ x ^ i dx` to `η ∧ da` when `i = p - 1`, and to zero for `i < p - 1`.
Here `x` is the element of `S` corresponding under `e` to the distinguished root. -/
theorem traceOfEquiv_wedge_rootPowD (t : ℕ)
    (η : KaehlerDifferential.DeRham.Form Λ R t) (i : Fin p) :
    traceOfEquiv p hp a e (t + 1)
        (KaehlerDifferential.DeRham.formWedge Λ S t 1
          (pullback t η ⊗ₜ
            KaehlerDifferential.DeRham.basic Λ S 1
              ((e.symm (AdjoinRoot.root (X ^ p - C a))) ^ (i : ℕ))
              (fun _ ↦ e.symm (AdjoinRoot.root (X ^ p - C a))))) =
      if (i : ℕ) = p - 1 then
        KaehlerDifferential.DeRham.formWedge Λ R t 1
          (η ⊗ₜ KaehlerDifferential.DeRham.basic Λ R 1 1 (fun _ ↦ a))
      else 0 := by
  let f : KaehlerDifferential.DeRham.Form Λ S (t + 1) →+
      KaehlerDifferential.DeRham.Form Λ R (t + 1) :=
    (traceOfEquiv p hp a e (t + 1)).toAddMonoidHom
  change f (KaehlerDifferential.DeRham.formWedge Λ S t 1
    (pullback t η ⊗ₜ KaehlerDifferential.DeRham.basic Λ S 1
      ((e.symm (AdjoinRoot.root (X ^ p - C a))) ^ (i : ℕ))
      (fun _ ↦ e.symm (AdjoinRoot.root (X ^ p - C a))))) = _
  refine Submodule.Quotient.induction_on _ η fun y ↦ ?_
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
      simp only [Submodule.Quotient.mk_add, map_add, TensorProduct.add_tmul, hy, hz]
      split_ifs <;> simp
  | single x c =>
      change f (KaehlerDifferential.DeRham.formWedge Λ S t 1
        (pullback t ((KaehlerDifferential.DeRham.relations Λ R t).mkQ
          (Finsupp.single x c)) ⊗ₜ _)) = _
      rw [quotient_single_eq_basic]
      change traceOfEquiv p hp a e (t + 1)
        (KaehlerDifferential.DeRham.formWedge Λ S t 1
          (pullback t (KaehlerDifferential.DeRham.basic Λ R t (c * x.1) x.2) ⊗ₜ _)) = _
      rw [pullback_basic, KaehlerDifferential.DeRham.formWedge_basic]
      change trace p hp Λ R a (t + 1) (transport e (t + 1) _) = _
      rw [transport_basic]
      have hcoeff : e (algebraMap R S (c * x.1) *
          e.symm (AdjoinRoot.root (X ^ p - C a)) ^ (i : ℕ)) =
          algebraMap R (AdjoinRoot (X ^ p - C a)) (c * x.1) *
            AdjoinRoot.root (X ^ p - C a) ^ (i : ℕ) := by
        rw [map_mul, map_pow, e.apply_symm_apply, e.commutes]
      have hentries : (fun k ↦ e ((Fin.append
          (fun k ↦ algebraMap R S (x.2 k))
          (fun _ ↦ e.symm (AdjoinRoot.root (X ^ p - C a)))) k)) =
          Fin.snoc (fun k ↦ algebraMap R (AdjoinRoot (X ^ p - C a)) (x.2 k))
            (AdjoinRoot.root (X ^ p - C a)) := by
        rw [Fin.append_right_eq_snoc]
        funext k
        cases k using Fin.lastCases with
        | last => simp
        | cast k => simp only [Fin.snoc_castSucc, e.commutes]
      rw [hcoeff, hentries, trace_basic, basicTraceValue_snoc_root,
        powerBasis_top_coord_mul_pow]
      change _ = if (i : ℕ) = p - 1 then
        KaehlerDifferential.DeRham.formWedge Λ R t 1
          (((KaehlerDifferential.DeRham.relations Λ R t).mkQ (Finsupp.single x c)) ⊗ₜ
            KaehlerDifferential.DeRham.basic Λ R 1 1 (fun _ ↦ a)) else 0
      rw [quotient_single_eq_basic, KaehlerDifferential.DeRham.formWedge_basic, mul_one,
        Fin.append_right_eq_snoc, KaehlerDifferential.DeRham.basic_eq_smul_exact]
      split_ifs <;> simp

/-- The higher trace the higher trace annihilates the image of
`S ⊗[R] Ω^(t+1)_{R/Λ} → Ω^(t+1)_{S/Λ}`. -/
theorem traceOfEquiv_baseChange (t : ℕ)
    (s : S) (η : KaehlerDifferential.DeRham.Form Λ R (t + 1)) :
    traceOfEquiv p hp a e (t + 1)
      (s • pullback (t + 1) η) = 0 := by
  let f : KaehlerDifferential.DeRham.Form Λ S (t + 1) →+
      KaehlerDifferential.DeRham.Form Λ R (t + 1) :=
    (traceOfEquiv p hp a e (t + 1)).toAddMonoidHom
  change f (s • pullback (t + 1) η) = 0
  refine Submodule.Quotient.induction_on _ η fun y ↦ ?_
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
      simpa only [Submodule.Quotient.mk_add, map_add, smul_add, hy, hz, add_zero]
  | single x c =>
      change traceOfEquiv p hp a e (t + 1)
        (s • pullback (t + 1)
          ((KaehlerDifferential.DeRham.relations Λ R (t + 1)).mkQ
            (Finsupp.single x c))) = 0
      rw [quotient_single_eq_basic]
      change trace p hp Λ R a (t + 1) (transport e (t + 1) _) = 0
      rw [transport_smul_pullback_basic, trace_basic, basicTraceValue_algebraMap]


/-- Higher traces in positive degree agree for any two power presentations of the same algebra. -/
theorem traceOfEquiv_eq (b : R) (e' : S ≃ₐ[R] AdjoinRoot (X ^ p - C b)) (t : ℕ) :
    traceOfEquiv (Λ := Λ) p hp a e (t + 1) =
      traceOfEquiv (Λ := Λ) p hp b e' (t + 1) := sorry

end PurelyInseparableTrace.Higher
