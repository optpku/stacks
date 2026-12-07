module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinate algebra of crossed axes

The quotient `k[x, y] / (x * y)` maps to `k[T, T⁻¹] × k[T, T⁻¹]` through
positive and inverse coordinates. Evaluation at the origin and restriction to
each axis give the distinguished quotient algebra maps.
-/

@[expose] public section

noncomputable section

open MvPolynomial

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- The crossed-axes equation `X 0 * X 1` in `k[x, y]`. -/
def relation (k : Type u) [Field k] : MvPolynomial (Fin 2) k :=
  X 0 * X 1

/-- The common coordinate ring `k[x, y] / (x * y)` of the two affine charts. -/
abbrev CoordinateRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {relation k}

/-- The class of the first coordinate, corresponding to the first variable of each chart. -/
def coordX (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (Ideal.span {relation k}) (X 0)

/-- The class of the second coordinate, corresponding to the second variable of each chart. -/
def coordY (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (Ideal.span {relation k}) (X 1)

/-- The two coordinates satisfy the crossed-axes equation `coordX * coordY = 0`. -/
theorem coordX_mul_coordY (k : Type u) [Field k] :
    coordX k * coordY k = 0 := by
  change Ideal.Quotient.mk (Ideal.span {relation k}) (relation k) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The overlap ring `C = k[T, T⁻¹] × k[T, T⁻¹]`. -/
abbrev OverlapRing (k : Type u) [Field k] : Type u :=
  LaurentPolynomial k × LaurentPolynomial k

/-- Evaluation of polynomials at `(T, 0)` and `(0, T)` in the overlap ring. -/
def fromAEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] OverlapRing k :=
  aeval fun i ↦
    if i = 0 then (LaurentPolynomial.T (R := k) 1, 0)
    else (0, LaurentPolynomial.T (R := k) 1)

/-- The crossed-axes equation lies in the kernel of `fromAEval`. -/
private theorem fromAEval_eq_zero_of_mem_span {k : Type u} [Field k]
    {p : MvPolynomial (Fin 2) k} (hp : p ∈ Ideal.span {relation k}) :
    fromAEval k p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have h : fromAEval k (relation k) = 0 := by
    ext <;> simp [fromAEval, relation]
  rw [map_mul, h, mul_zero]

/-- The `k`-algebra map `A ⟶ C` sending `x ↦ (T, 0)` and `y ↦ (0, T)`. -/
@[no_expose]
def fromA (k : Type u) [Field k] : CoordinateRing k →ₐ[k] OverlapRing k :=
  Ideal.Quotient.liftₐ (Ideal.span {relation k}) (fromAEval k)
    fun _ hp ↦ fromAEval_eq_zero_of_mem_span hp

/-- `fromA` sends `coordX` to `(T, 0)`. -/
theorem fromA_coordX (k : Type u) [Field k] :
    fromA k (coordX k) = (LaurentPolynomial.T (R := k) 1, 0) := by
  simp [fromA, coordX, fromAEval]

/-- `fromA` sends `coordY` to `(0, T)`. -/
theorem fromA_coordY (k : Type u) [Field k] :
    fromA k (coordY k) = (0, LaurentPolynomial.T (R := k) 1) := by
  simp [fromA, coordY, fromAEval]

/-- Evaluation of polynomials at `(T⁻¹, 0)` and `(0, T⁻¹)` in the overlap ring. -/
def fromBEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] OverlapRing k :=
  aeval fun i ↦
    if i = 0 then (LaurentPolynomial.T (R := k) (-1), 0)
    else (0, LaurentPolynomial.T (R := k) (-1))

/-- The crossed-axes equation lies in the kernel of `fromBEval`. -/
private theorem fromBEval_eq_zero_of_mem_span {k : Type u} [Field k]
    {p : MvPolynomial (Fin 2) k} (hp : p ∈ Ideal.span {relation k}) :
    fromBEval k p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have h : fromBEval k (relation k) = 0 := by
    ext <;> simp [fromBEval, relation]
  rw [map_mul, h, mul_zero]

/-- The `k`-algebra map `B ⟶ C` sending `u ↦ (T⁻¹, 0)` and `v ↦ (0, T⁻¹)`. -/
@[no_expose]
def fromB (k : Type u) [Field k] : CoordinateRing k →ₐ[k] OverlapRing k :=
  Ideal.Quotient.liftₐ (Ideal.span {relation k}) (fromBEval k)
    fun _ hp ↦ fromBEval_eq_zero_of_mem_span hp

/-- `fromB` sends `coordX` to `(T⁻¹, 0)`. -/
theorem fromB_coordX (k : Type u) [Field k] :
    fromB k (coordX k) = (LaurentPolynomial.T (R := k) (-1), 0) := by
  simp [fromB, coordX, fromBEval]

/-- `fromB` sends `coordY` to `(0, T⁻¹)`. -/
theorem fromB_coordY (k : Type u) [Field k] :
    fromB k (coordY k) = (0, LaurentPolynomial.T (R := k) (-1)) := by
  simp [fromB, coordY, fromBEval]

/-- The image of `x + y` under `fromA` is a unit of `C`. -/
theorem fromA_map_add_isUnit (k : Type u) [Field k] :
    IsUnit (fromA k (coordX k + coordY k)) := by
  rw [map_add, fromA_coordX, fromA_coordY]
  apply Prod.isUnit_iff.mpr
  constructor <;> simpa using LaurentPolynomial.isUnit_T (R := k) 1

/-- The image of `u + v` under `fromB` is a unit of `C`. -/
theorem fromB_map_add_isUnit (k : Type u) [Field k] :
    IsUnit (fromB k (coordX k + coordY k)) := by
  rw [map_add, fromB_coordX, fromB_coordY]
  apply Prod.isUnit_iff.mpr
  constructor <;> simpa using LaurentPolynomial.isUnit_T (R := k) (-1)

/-- The induced map `A_{x + y} ⟶ C`. -/
def fromAAway (k : Type u) [Field k] :
    Localization.Away (coordX k + coordY k) →+* OverlapRing k :=
  Localization.awayLift (fromA k).toRingHom (coordX k + coordY k)
    (fromA_map_add_isUnit k)

/-- The induced map `B_{u + v} ⟶ C`. -/
def fromBAway (k : Type u) [Field k] :
    Localization.Away (coordX k + coordY k) →+* OverlapRing k :=
  Localization.awayLift (fromB k).toRingHom (coordX k + coordY k)
    (fromB_map_add_isUnit k)

/-- Multiplication by one coordinate discards terms involving the other coordinate. -/
private theorem aeval_mul_axis {k : Type u} [CommSemiring k]
    {R : Type*} [CommSemiring R] [Algebra k R] (x : Fin 2 → R)
    (hxy : x 0 * x 1 = 0) (p : MvPolynomial (Fin 2) k) (i : Fin 2) :
    aeval x p * x i =
      Polynomial.aeval (x i)
        (aeval (fun j : Fin 2 ↦ if j = i then (Polynomial.X : Polynomial k) else 0) p) *
        x i := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p j hp =>
      by_cases hji : j = i
      · subst j
        simpa [map_mul, mul_assoc] using congrArg (fun z ↦ z * x i) hp
      · have hzero : x j * x i = 0 := by
          fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
        simp [map_mul, aeval_X, hji, mul_assoc, hzero]

/-- The kernel of the overlap map is killed by the sum of the coordinates. -/
private theorem fromA_mul_add_eq_zero_of_eq_zero {k : Type u} [Field k]
    (a : CoordinateRing k) (ha : fromA k a = 0) :
    a * (coordX k + coordY k) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change fromAEval k p = 0 at ha
  let q := Ideal.Quotient.mkₐ k (Ideal.span {relation k})
  let ev : Fin 2 → MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    fun i ↦ aeval (fun j ↦ if j = i then Polynomial.X else 0)
  let pr : Fin 2 → OverlapRing k →ₐ[k] LaurentPolynomial k :=
    fun i ↦ if i = 0 then AlgHom.fst k _ _ else AlgHom.snd k _ _
  have heval (i : Fin 2) :
      Polynomial.toLaurentAlg.comp (ev i) = (pr i).comp (fromAEval k) := by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [ev, pr, fromAEval]
  have hev (i : Fin 2) : ev i p = 0 := by
    apply Polynomial.toLaurent_injective
    change (Polynomial.toLaurentAlg.comp (ev i)) p = Polynomial.toLaurent 0
    rw [heval]
    simp only [AlgHom.comp_apply, ha, map_zero]
  have hzero (i : Fin 2) : q p * q (X i) = 0 := by
    have h := aeval_mul_axis (fun j ↦ q (X j)) (coordX_mul_coordY k) p i
    have hq : aeval (fun j ↦ q (X j)) p = q p :=
      AlgHom.congr_fun (MvPolynomial.aeval_unique q).symm p
    rw [hq] at h
    change q p * q (X i) = Polynomial.aeval (q (X i)) (ev i p) * q (X i) at h
    simpa only [hev, map_zero, zero_mul] using h
  change q p * (q (X 0) + q (X 1)) = 0
  rw [mul_add, hzero, hzero, zero_add]

/-- The induced map `A_{x + y} ⟶ C` is bijective. -/
theorem fromAAway_bijective (k : Type u) [Field k] :
    Function.Bijective (fromAAway k) := by
  letI : Algebra (CoordinateRing k) (OverlapRing k) := (fromA k).toRingHom.toAlgebra
  have hL (p : Polynomial k) :
      Polynomial.aeval (LaurentPolynomial.T (R := k) 1) p = Polynomial.toLaurent p := by
    have h : Polynomial.aeval (LaurentPolynomial.T (R := k) 1) =
        (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] LaurentPolynomial k) := by
      apply Polynomial.algHom_ext
      simp [Polynomial.toLaurentAlg_apply]
    exact AlgHom.congr_fun h p
  have hx (p : Polynomial k) :
      (fromA k (Polynomial.aeval (coordX k) p)).1 = Polynomial.toLaurent p := by
    rw [← Polynomial.aeval_algHom_apply, fromA_coordX, Polynomial.aeval_prod_apply]
    exact hL p
  have hy (p : Polynomial k) :
      (fromA k (Polynomial.aeval (coordY k) p)).2 = Polynomial.toLaurent p := by
    rw [← Polynomial.aeval_algHom_apply, fromA_coordY, Polynomial.aeval_prod_apply]
    exact hL p
  letI : IsLocalization.Away (coordX k + coordY k) (OverlapRing k) :=
    IsLocalization.Away.mk _ (fromA_map_add_isUnit k) (fun z ↦ by
      obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow z.1
      obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow z.2
      refine ⟨n + m + 1,
        coordX k * Polynomial.aeval (coordX k) p * (coordX k + coordY k) ^ m +
          coordY k * Polynomial.aeval (coordY k) q * (coordX k + coordY k) ^ n, ?_⟩
      change z * (fromA k (coordX k + coordY k)) ^ (n + m + 1) = fromA k _
      apply Prod.ext
      · simp only [map_add, map_mul, map_pow, fromA_coordX, fromA_coordY,
          Prod.fst_add, Prod.fst_mul, Prod.pow_fst, hx,
          zero_mul, mul_zero, add_zero, zero_add]
        rw [hp, mul_left_comm (LaurentPolynomial.T (R := k) 1) z.1
          (LaurentPolynomial.T (R := k) n)]
        simp only [LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_add,
          LaurentPolynomial.mul_T_assoc]
        apply congrArg (fun j : ℤ ↦ z.1 * LaurentPolynomial.T j)
        simp only [Nat.cast_add, Nat.cast_one]
        ac_rfl
      · simp only [map_add, map_mul, map_pow, fromA_coordX, fromA_coordY,
          Prod.snd_add, Prod.snd_mul, Prod.pow_snd, hy,
          zero_mul, mul_zero, add_zero, zero_add]
        rw [hq, mul_left_comm (LaurentPolynomial.T (R := k) 1) z.2
          (LaurentPolynomial.T (R := k) m)]
        simp only [LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_add,
          LaurentPolynomial.mul_T_assoc]
        apply congrArg (fun j : ℤ ↦ z.2 * LaurentPolynomial.T j)
        simp only [Nat.cast_add, Nat.cast_one]
        ac_rfl) (fun a b hab ↦ by
      refine ⟨1, ?_⟩
      have h : fromA k (a - b) = 0 := by
        change algebraMap (CoordinateRing k) (OverlapRing k) (a - b) = 0
        rw [map_sub, hab, sub_self]
      have hz := fromA_mul_add_eq_zero_of_eq_zero (a - b) h
      rw [sub_mul, sub_eq_zero] at hz
      simpa only [pow_one, mul_comm] using hz)
  apply IsLocalization.bijective (Submonoid.powers (coordX k + coordY k)) (fromAAway k)
  change (fromAAway k).comp
    (algebraMap (CoordinateRing k) (Localization.Away (coordX k + coordY k))) =
      (fromA k).toRingHom
  exact IsLocalization.Away.lift_comp (coordX k + coordY k) (fromA_map_add_isUnit k)

/-- The induced map `B_{u + v} ⟶ C` is bijective. -/
theorem fromBAway_bijective (k : Type u) [Field k] :
    Function.Bijective (fromBAway k) := by
  let e : OverlapRing k ≃ₐ[k] OverlapRing k :=
    AlgEquiv.prodCongr LaurentPolynomial.invert LaurentPolynomial.invert
  have hmaps : e.toAlgHom.comp (fromA k) = fromB k := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change e (fromA k (coordX k)) = fromB k (coordX k)
      rw [fromA_coordX, fromB_coordX]
      simp [e]
    · change e (fromA k (coordY k)) = fromB k (coordY k)
      rw [fromA_coordY, fromB_coordY]
      simp [e]
  have hlift : e.toRingHom.comp (fromAAway k) = fromBAway k := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (coordX k + coordY k))
    apply RingHom.ext
    intro a
    change e (fromAAway k (algebraMap (CoordinateRing k) _ a)) =
      fromBAway k (algebraMap (CoordinateRing k) _ a)
    simp only [fromAAway, fromBAway, Localization.awayLift, IsLocalization.Away.lift_eq]
    exact AlgHom.congr_fun hmaps a
  rw [← hlift]
  exact e.bijective.comp (fromAAway_bijective k)

/-- The crossed-axes equation lies in the kernel of evaluation at the origin. -/
private theorem originEval_eq_zero_of_mem_span {k : Type u} [Field k]
    {p : MvPolynomial (Fin 2) k} (hp : p ∈ Ideal.span {relation k}) :
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : k)) p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  simp [relation]

/-- Evaluation at the origin `(0, 0)` of the affine crossed axes. -/
@[no_expose]
def originEval (k : Type u) [Field k] : CoordinateRing k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span {relation k})
    (MvPolynomial.aeval fun _ ↦ (0 : k))
    fun _ hp ↦ originEval_eq_zero_of_mem_span hp

/-- Evaluation at the origin sends `coordX` to `0`. -/
theorem originEval_coordX (k : Type u) [Field k] :
    originEval k (coordX k) = 0 := by
  simp [originEval, coordX]

/-- Evaluation at the origin sends `coordY` to `0`. -/
theorem originEval_coordY (k : Type u) [Field k] :
    originEval k (coordY k) = 0 := by
  simp [originEval, coordY]

/-- Evaluation of polynomials onto the `x`-axis, sending `x ↦ X 0` and `y ↦ 0`. -/
def xAxisEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  MvPolynomial.aeval fun i ↦
    if i = 0 then MvPolynomial.X (ULift.up (0 : Fin 1)) else 0

/-- The crossed-axes equation lies in the kernel of `xAxisEval`. -/
private theorem xAxisEval_eq_zero_of_mem_span {k : Type u} [Field k]
    {p : MvPolynomial (Fin 2) k} (hp : p ∈ Ideal.span {relation k}) :
    xAxisEval k p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  simp [xAxisEval, relation]

/-- The closed immersion of the `x`-axis on the ring side. -/
@[no_expose]
def xAxisHom (k : Type u) [Field k] :
    CoordinateRing k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  Ideal.Quotient.liftₐ (Ideal.span {relation k}) (xAxisEval k)
    fun _ hp ↦ xAxisEval_eq_zero_of_mem_span hp

/-- `xAxisHom` sends `coordX` to the affine-line coordinate. -/
theorem xAxisHom_coordX (k : Type u) [Field k] :
    xAxisHom k (coordX k) = MvPolynomial.X (ULift.up (0 : Fin 1)) := by
  simp [xAxisHom, coordX, xAxisEval]

/-- `xAxisHom` sends `coordY` to `0`. -/
theorem xAxisHom_coordY (k : Type u) [Field k] :
    xAxisHom k (coordY k) = 0 := by
  simp [xAxisHom, coordY, xAxisEval]

/-- Evaluation of polynomials onto the `y`-axis, sending `x ↦ 0` and `y ↦ X 0`. -/
def yAxisEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  MvPolynomial.aeval fun i ↦
    if i = 0 then 0 else MvPolynomial.X (ULift.up (0 : Fin 1))

/-- The crossed-axes equation lies in the kernel of `yAxisEval`. -/
private theorem yAxisEval_eq_zero_of_mem_span {k : Type u} [Field k]
    {p : MvPolynomial (Fin 2) k} (hp : p ∈ Ideal.span {relation k}) :
    yAxisEval k p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  simp [yAxisEval, relation]

/-- The closed immersion of the `y`-axis on the ring side. -/
@[no_expose]
def yAxisHom (k : Type u) [Field k] :
    CoordinateRing k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  Ideal.Quotient.liftₐ (Ideal.span {relation k}) (yAxisEval k)
    fun _ hp ↦ yAxisEval_eq_zero_of_mem_span hp

/-- `yAxisHom` sends `coordX` to `0`. -/
theorem yAxisHom_coordX (k : Type u) [Field k] :
    yAxisHom k (coordX k) = 0 := by
  simp [yAxisHom, coordX, yAxisEval]

/-- `yAxisHom` sends `coordY` to the affine-line coordinate. -/
theorem yAxisHom_coordY (k : Type u) [Field k] :
    yAxisHom k (coordY k) = MvPolynomial.X (ULift.up (0 : Fin 1)) := by
  simp [yAxisHom, coordY, yAxisEval]

end AlgebraicGeometry.GluedCrossedAxes
