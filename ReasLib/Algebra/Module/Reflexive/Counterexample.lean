module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.Algebra.Module.Reflexive
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

/-!
# A reflexive module over a ring which is not `(S₂)`

The explicit affine-algebra example separates reflexivity of a finite module from Serre's
condition on the base ring.  The algebra, ideal, multiplication maps, and linear equivalences
are concrete data with proved algebraic laws and bijectivity. The local obstruction to `(S₂)`
for the base ring is proved; the ambient module's local-depth assertion remains deferred.
-/

@[expose] public section

open MvPolynomial

universe u

namespace Module.ReflexiveCounterexample

noncomputable section

/-- The ambient polynomial ring `k[x, y]` in the reflexive counterexample. -/
@[stacks 0EBB "ambient polynomial ring of the reflexive counterexample"]
abbrev PolynomialRing (k : Type u) [CommSemiring k] := MvPolynomial (Fin 2) k

variable (k : Type u) [Field k]

/-- The variable `x` in the ambient polynomial ring. -/
@[stacks 0EBB "first variable of the reflexive counterexample"]
def x : PolynomialRing k := X (0 : Fin 2)

/-- The variable `y` in the ambient polynomial ring. -/
@[stacks 0EBB "second variable of the reflexive counterexample"]
def y : PolynomialRing k := X (1 : Fin 2)

/-- The subalgebra `R = k[y, x^2, xy, x^3]` of `k[x, y]`. -/
@[stacks 0EBB "Example 15.23.17 (1)"]
def ring : Subalgebra k (PolynomialRing k) :=
  Algebra.adjoin k ({y k, x k ^ 2, x k * y k, x k ^ 3} : Set (PolynomialRing k))

/-- The generator `y` belongs to `ring k`. -/
theorem y_mem_ring : y k ∈ ring k := by
  exact Algebra.subset_adjoin (by simp)

/-- The generator `x^2` belongs to `ring k`. -/
theorem xSq_mem_ring : x k ^ 2 ∈ ring k := by
  exact Algebra.subset_adjoin (by simp)

/-- The generator `xy` belongs to `ring k`. -/
theorem xy_mem_ring : x k * y k ∈ ring k := by
  exact Algebra.subset_adjoin (by simp)

/-- The generator `x^3` belongs to `ring k`. -/
theorem xCube_mem_ring : x k ^ 3 ∈ ring k := by
  exact Algebra.subset_adjoin (by simp)

/-- The generator `y`, regarded as an element of `ring k`. -/
@[stacks 0EBB "y generator of the counterexample ideal"]
def idealGeneratorY : ring k := ⟨y k, y_mem_ring k⟩

/-- The generator `x^2`, regarded as an element of `ring k`. -/
@[stacks 0EBB "x-squared generator of the counterexample ideal"]
def idealGeneratorXSq : ring k := ⟨x k ^ 2, xSq_mem_ring k⟩

/-- The generator `xy`, regarded as an element of `ring k`. -/
@[stacks 0EBB "xy generator of the counterexample ideal"]
def idealGeneratorXY : ring k := ⟨x k * y k, xy_mem_ring k⟩

/-- The generator `x^3`, regarded as an element of `ring k`. -/
@[stacks 0EBB "x-cubed generator of the counterexample ideal"]
def idealGeneratorXCube : ring k := ⟨x k ^ 3, xCube_mem_ring k⟩

/-- The four-element generating set for the origin ideal. -/
@[stacks 0EBB "generating set of the counterexample ideal"]
def idealGeneratorSet : Set (ring k) :=
  {idealGeneratorY k, idealGeneratorXSq k, idealGeneratorXY k, idealGeneratorXCube k}

/-- The ideal `𝔪 = (y, x^2, xy, x^3)` in `ring k`. -/
@[stacks 0EBB "Example 15.23.17 (2)"]
def ideal : Ideal (ring k) := Ideal.span (idealGeneratorSet k)

-- Local instance justification (defeq pin): use the subalgebra action defining the ambient
-- polynomial ring as a module over the counterexample subalgebra.
local instance : Module (ring k) (PolynomialRing k) := Subalgebra.moduleLeft (ring k)

-- Local instance justification (defeq pin): use the distinguished ideal's inherited subtype
-- action throughout both duals.
local instance : Module (ring k) (ideal k) := SMulMemClass.toModule (ideal k)

/-- The ambient polynomial ring as a bundled module over the counterexample subalgebra. -/
def ambientModule : ModuleCat (ring k) := ModuleCat.of (ring k) (PolynomialRing k)

/-- The ambient polynomial module is generated over the subalgebra by `1` and `x`. -/
theorem exists_eq_add_mul_x (p : PolynomialRing k) :
    ∃ a b : ring k, p = (a : PolynomialRing k) + (b : PolynomialRing k) * x k := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨algebraMap k (ring k) c, 0, by simp⟩
  | add p q hp hq =>
      obtain ⟨a, b, hp⟩ := hp
      obtain ⟨c, d, hq⟩ := hq
      refine ⟨a + c, b + d, ?_⟩
      rw [hp, hq]
      change (↑a + ↑b * x k) + (↑c + ↑d * x k) =
        (↑a + ↑c) + (↑b + ↑d) * x k
      ring
  | mul_X p i hp =>
      obtain ⟨a, b, hp⟩ := hp
      rw [hp]
      fin_cases i
      · refine ⟨b * idealGeneratorXSq k, a, ?_⟩
        change (↑a + ↑b * x k) * x k = ↑b * x k ^ 2 + ↑a * x k
        ring
      · refine ⟨a * idealGeneratorY k, b * idealGeneratorY k, ?_⟩
        change (↑a + ↑b * x k) * y k = ↑a * y k + (↑b * y k) * x k
        ring

/-- Multiplication by `x` sends the origin ideal into the subalgebra. -/
theorem ideal_mul_x_mem_ring (a : ring k) (ha : a ∈ ideal k) :
    (a : PolynomialRing k) * x k ∈ ring k := by
  change a ∈ Submodule.span (ring k) (idealGeneratorSet k) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
      simp only [idealGeneratorSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa only [idealGeneratorY, mul_comm, Subtype.coe_mk] using xy_mem_ring k
      · change x k ^ 2 * x k ∈ ring k
        simpa only [pow_succ] using xCube_mem_ring k
      · change (x k * y k) * x k ∈ ring k
        convert (ring k).mul_mem (xSq_mem_ring k) (y_mem_ring k) using 1
        ring
      · change x k ^ 3 * x k ∈ ring k
        convert (ring k).mul_mem (xSq_mem_ring k) (xSq_mem_ring k) using 1
        ring
  | zero =>
      simpa using (ring k).zero_mem
  | add a b _ _ ha hb =>
      simpa only [Subalgebra.coe_add, add_mul] using (ring k).add_mem ha hb
  | smul r a _ ha =>
      change ((r : PolynomialRing k) * ↑a) * x k ∈ ring k
      simpa only [mul_assoc] using (ring k).mul_mem r.property ha

/-- Multiplication by an element of `ideal k` sends every ambient polynomial back into `ring k`. -/
theorem ideal_mul_mem_ring (a : ideal k) (p : PolynomialRing k) :
    ((a : ring k) : PolynomialRing k) * p ∈ ring k := by
  obtain ⟨r, s, hp⟩ := exists_eq_add_mul_x k p
  rw [hp]
  have hx := ideal_mul_x_mem_ring k (a : ring k) a.property
  convert (ring k).add_mem ((ring k).mul_mem (a : ring k).property r.property)
    ((ring k).mul_mem hx s.property) using 1
  ring

/-- Multiplication by an ideal element, packaged as an element of the subalgebra. -/
@[stacks 0EBB "multiplication into the counterexample subalgebra"]
def mulIntoRing (a : ideal k) (p : PolynomialRing k) : ring k :=
  ⟨((a : ring k) : PolynomialRing k) * p, ideal_mul_mem_ring k a p⟩

/-- `mulIntoRing` is additive in its ambient-polynomial argument. -/
theorem mulIntoRing_add_right (a : ideal k) (p q : PolynomialRing k) :
    mulIntoRing k a (p + q) = mulIntoRing k a p + mulIntoRing k a q := by
  apply Subtype.ext
  exact mul_add _ _ _

/-- `mulIntoRing` is linear in its ambient-polynomial argument. -/
theorem mulIntoRing_smul_right (a : ideal k) (r : ring k) (p : PolynomialRing k) :
    mulIntoRing k a (r • p) = r • mulIntoRing k a p := by
  apply Subtype.ext
  change ((a : ring k) : PolynomialRing k) * ((r : PolynomialRing k) * p) =
    (r : PolynomialRing k) * (((a : ring k) : PolynomialRing k) * p)
  ring

/-- `mulIntoRing` is additive in its ideal argument. -/
theorem mulIntoRing_add_left (a b : ideal k) (p : PolynomialRing k) :
    mulIntoRing k (a + b) p = mulIntoRing k a p + mulIntoRing k b p := by
  apply Subtype.ext
  exact add_mul _ _ _

/-- `mulIntoRing` is linear in its ideal argument. -/
theorem mulIntoRing_smul_left (r : ring k) (a : ideal k) (p : PolynomialRing k) :
    mulIntoRing k (r • a) p = r • mulIntoRing k a p := by
  apply Subtype.ext
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _

/-- Multiplication by one ideal element as an `ring k`-linear functional on `k[x, y]`. -/
@[stacks 0EBB "action of an ideal element on the ambient polynomial ring"]
def idealElementAction (a : ideal k) : Dual (ring k) (PolynomialRing k) where
  toFun := mulIntoRing k a
  map_add' := mulIntoRing_add_right k a
  map_smul' := mulIntoRing_smul_right k a

/-- `idealElementAction` preserves addition of ideal elements. -/
theorem idealElementAction_add (a b : ideal k) :
    idealElementAction k (a + b) = idealElementAction k a + idealElementAction k b := by
  apply LinearMap.ext
  intro p
  exact mulIntoRing_add_left k a b p

/-- `idealElementAction` preserves scalar multiplication of ideal elements. -/
theorem idealElementAction_smul (r : ring k) (a : ideal k) :
    idealElementAction k (r • a) = r • idealElementAction k a := by
  apply LinearMap.ext
  intro p
  exact mulIntoRing_smul_left k r a p

/-- The multiplication map `𝔪 → Hom_R(k[x, y], R)`. -/
@[stacks 0EBB "map from the ideal to the ambient dual"]
def idealToAmbientDual : ideal k →ₗ[ring k] Dual (ring k) (PolynomialRing k) where
  toFun := idealElementAction k
  map_add' := idealElementAction_add k
  map_smul' := idealElementAction_smul k

/-- Every functional on the ambient module is multiplication by its value at `1`. -/
theorem ambientDual_apply_eq_mul_evalOne (φ : Dual (ring k) (PolynomialRing k))
    (p : PolynomialRing k) :
    (φ p : PolynomialRing k) = (φ 1 : PolynomialRing k) * p := by
  have harg : idealGeneratorXSq k • x k =
      idealGeneratorXCube k • (1 : PolynomialRing k) := by
    change x k ^ 2 * x k = x k ^ 3 * 1
    ring
  have hφ := congrArg (fun z : ring k => (z : PolynomialRing k)) (congrArg φ harg)
  rw [map_smul, map_smul] at hφ
  change x k ^ 2 * (φ (x k) : PolynomialRing k) =
    x k ^ 3 * (φ 1 : PolynomialRing k) at hφ
  have hx : (φ (x k) : PolynomialRing k) = x k * (φ 1 : PolynomialRing k) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)))
    calc
      x k ^ 2 * (φ (x k) : PolynomialRing k) =
          x k ^ 3 * (φ 1 : PolynomialRing k) := hφ
      _ = x k ^ 2 * (x k * (φ 1 : PolynomialRing k)) := by ring
  obtain ⟨a, b, hp⟩ := exists_eq_add_mul_x k p
  have hdecomp : p = a • (1 : PolynomialRing k) + b • x k := by
    change p = (a : PolynomialRing k) * 1 + (b : PolynomialRing k) * x k
    simpa only [mul_one] using hp
  calc
    (φ p : PolynomialRing k) =
        (a : PolynomialRing k) * (φ 1 : PolynomialRing k) +
          (b : PolynomialRing k) * (φ (x k) : PolynomialRing k) := by
      rw [hdecomp, map_add, map_smul, map_smul]
      rfl
    _ = (φ 1 : PolynomialRing k) * p := by
      rw [hx, hp]
      ring

/-- Elements of the subalgebra have zero linear coefficient in `x`. -/
theorem constantCoeff_pderiv_x_eq_zero (a : ring k) :
    constantCoeff (pderiv (0 : Fin 2) (a : PolynomialRing k)) = 0 := by
  obtain ⟨p, hp⟩ := a
  change p ∈ Algebra.adjoin k {y k, x k ^ 2, x k * y k, x k ^ 3} at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [y]
      · simp [x, pderiv_pow]
      · simp [x, y, pderiv_mul]
      · simp [x, pderiv_pow]
  | algebraMap c =>
      simp
  | add p q _ _ hp hq =>
      simp only [map_add, hp, hq, zero_add]
  | mul p q _ _ hp hq =>
      simp only [pderiv_mul, map_add, map_mul, hp, hq, zero_mul, mul_zero, zero_add]

/-- Subtracting the constant coefficient of a subalgebra element lands in the origin ideal. -/
theorem sub_constantCoeff_mem_ideal (a : ring k) :
    a - algebraMap k (ring k) (constantCoeff (a : PolynomialRing k)) ∈ ideal k := by
  obtain ⟨p, hp⟩ := a
  change p ∈ Algebra.adjoin k {y k, x k ^ 2, x k * y k, x k ^ 3} at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simpa [y, ideal, idealGeneratorY] using
          (Ideal.subset_span (by simp [idealGeneratorSet]) : idealGeneratorY k ∈ ideal k)
      · simpa [x, ideal, idealGeneratorXSq] using
          (Ideal.subset_span (by simp [idealGeneratorSet]) : idealGeneratorXSq k ∈ ideal k)
      · simpa [x, y, ideal, idealGeneratorXY] using
          (Ideal.subset_span (by simp [idealGeneratorSet]) : idealGeneratorXY k ∈ ideal k)
      · simpa [x, ideal, idealGeneratorXCube] using
          (Ideal.subset_span (by simp [idealGeneratorSet]) : idealGeneratorXCube k ∈ ideal k)
  | algebraMap c =>
      convert (ideal k).zero_mem using 1
      apply Subtype.ext
      simp
  | add p q hp hq ihp ihq =>
      convert (ideal k).add_mem ihp ihq using 1
      apply Subtype.ext
      simp
      ring
  | mul p q hp hq ihp ihq =>
      have h := (ideal k).add_mem
        ((ideal k).smul_mem (⟨q, hq⟩ : ring k) ihp)
        ((ideal k).smul_mem (algebraMap k (ring k) (constantCoeff p)) ihq)
      convert h using 1
      apply Subtype.ext
      simp
      ring

/-- Evaluation at `1` of an ambient dual functional belongs to the origin ideal. -/
theorem ambientDual_evalOne_mem_ideal (φ : Dual (ring k) (PolynomialRing k)) :
    φ 1 ∈ ideal k := by
  have h := constantCoeff_pderiv_x_eq_zero k (φ (x k))
  rw [ambientDual_apply_eq_mul_evalOne k φ (x k)] at h
  have hc : constantCoeff (φ 1 : PolynomialRing k) = 0 := by
    simpa [x, pderiv_mul] using h
  simpa only [hc, map_zero, sub_zero] using sub_constantCoeff_mem_ideal k (φ 1)

/-- Evaluation at `1`, with its proof of membership in the origin ideal. -/
@[stacks 0EBB "evaluation at one into the counterexample ideal"]
def ambientDualAtOne (φ : Dual (ring k) (PolynomialRing k)) : ideal k :=
  ⟨φ 1, ambientDual_evalOne_mem_ideal k φ⟩

/-- `ambientDualAtOne` preserves addition. -/
theorem ambientDualAtOne_add (φ ψ : Dual (ring k) (PolynomialRing k)) :
    ambientDualAtOne k (φ + ψ) = ambientDualAtOne k φ + ambientDualAtOne k ψ := by
  rfl

/-- `ambientDualAtOne` preserves scalar multiplication. -/
theorem ambientDualAtOne_smul (r : ring k) (φ : Dual (ring k) (PolynomialRing k)) :
    ambientDualAtOne k (r • φ) = r • ambientDualAtOne k φ := by
  rfl

/-- Evaluation at `1` as the linear map `Hom_R(k[x, y], R) → 𝔪`. -/
@[stacks 0EBB "ambient-dual evaluation map to the ideal"]
def ambientDualToIdeal : Dual (ring k) (PolynomialRing k) →ₗ[ring k] ideal k where
  toFun := ambientDualAtOne k
  map_add' := ambientDualAtOne_add k
  map_smul' := ambientDualAtOne_smul k

/-- Evaluation at `1` is bijective, with inverse given by multiplication. -/
theorem ambientDualToIdeal_bijective : Function.Bijective (ambientDualToIdeal k) := by
  constructor
  · intro φ ψ h
    have h1 : φ 1 = ψ 1 := congrArg Subtype.val h
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    rw [ambientDual_apply_eq_mul_evalOne k φ p, ambientDual_apply_eq_mul_evalOne k ψ p, h1]
  · intro a
    refine ⟨idealToAmbientDual k a, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_one _

/-- Evaluation at `1` followed by multiplication is the identity on the origin ideal. -/
theorem ambientDualToIdeal_comp_idealToAmbientDual :
    (ambientDualToIdeal k).comp (idealToAmbientDual k) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  exact mul_one _

/-- Multiplication followed by evaluation at `1` is the identity on the ambient dual. -/
theorem idealToAmbientDual_comp_ambientDualToIdeal :
    (idealToAmbientDual k).comp (ambientDualToIdeal k) = LinearMap.id := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact (ambientDual_apply_eq_mul_evalOne k φ p).symm

/-- The linear identification `Hom_R(k[x, y], R) ≃ 𝔪`. -/
@[stacks 0EBB "Example 15.23.17 (3)"]
noncomputable def ambientDualEquivIdeal :
    Dual (ring k) (PolynomialRing k) ≃ₗ[ring k] ideal k :=
  LinearEquiv.ofLinear (ambientDualToIdeal k) (idealToAmbientDual k)
    (ambientDualToIdeal_comp_idealToAmbientDual k)
    (idealToAmbientDual_comp_ambientDualToIdeal k)

/-- The equivalence `ambientDualEquivIdeal k` sends a functional to its value at `1`. -/
@[simp]
theorem ambientDualEquivIdeal_apply (φ : Dual (ring k) (PolynomialRing k)) :
    ambientDualEquivIdeal k φ = ambientDualAtOne k φ := by
  rfl

/-- The inverse of `ambientDualEquivIdeal k` is multiplication by an ideal element. -/
@[simp]
theorem ambientDualEquivIdeal_symm_apply (a : ideal k) :
    (ambientDualEquivIdeal k).symm a = idealElementAction k a := by
  rfl

/-- Evaluation at `1` uniquely determines `ambientDualEquivIdeal k`. -/
theorem ambientDualEquivIdeal_unique
    (e : Dual (ring k) (PolynomialRing k) ≃ₗ[ring k] ideal k)
    (h : e.toLinearMap = ambientDualToIdeal k) : e = ambientDualEquivIdeal k := by
  apply LinearEquiv.toLinearMap_injective
  exact h

/-- Multiplication by an ambient polynomial as a functional on the origin ideal. -/
@[stacks 0EBB "action of an ambient polynomial on the ideal"]
def ambientElementAction (p : PolynomialRing k) : Dual (ring k) (ideal k) where
  toFun := fun a ↦ mulIntoRing k a p
  map_add' := fun a b ↦ mulIntoRing_add_left k a b p
  map_smul' := fun r a ↦ mulIntoRing_smul_left k r a p

/-- `ambientElementAction` preserves addition of ambient polynomials. -/
theorem ambientElementAction_add (p q : PolynomialRing k) :
    ambientElementAction k (p + q) = ambientElementAction k p + ambientElementAction k q := by
  apply LinearMap.ext
  intro a
  exact mulIntoRing_add_right k a p q

/-- `ambientElementAction` preserves scalar multiplication of ambient polynomials. -/
theorem ambientElementAction_smul (r : ring k) (p : PolynomialRing k) :
    ambientElementAction k (r • p) = r • ambientElementAction k p := by
  apply LinearMap.ext
  intro a
  exact mulIntoRing_smul_right k a r p

/-- The multiplication map `k[x, y] → Hom_R(𝔪, R)`. -/
@[stacks 0EBB "map from ambient polynomials to the ideal dual"]
def ambientToIdealDual : PolynomialRing k →ₗ[ring k] Dual (ring k) (ideal k) where
  toFun := ambientElementAction k
  map_add' := ambientElementAction_add k
  map_smul' := ambientElementAction_smul k

/-- Multiplication identifies `k[x, y]` bijectively with `Hom_R(𝔪, R)`. -/
theorem ambientToIdealDual_bijective : Function.Bijective (ambientToIdealDual k) := by
  let a : ideal k := ⟨idealGeneratorY k, Ideal.subset_span (by simp [idealGeneratorSet])⟩
  let b : ideal k := ⟨idealGeneratorXSq k, Ideal.subset_span (by simp [idealGeneratorSet])⟩
  constructor
  · intro p q h
    have hy := congrArg (fun f : Dual (ring k) (ideal k) => (f a : PolynomialRing k)) h
    change y k * p = y k * q at hy
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (1 : Fin 2)) hy
  · intro φ
    have hab : idealGeneratorXSq k • a = idealGeneratorY k • b := by
      apply Subtype.ext
      exact mul_comm _ _
    have hφ := congrArg (fun z : ring k => (z : PolynomialRing k)) (congrArg φ hab)
    rw [map_smul, map_smul] at hφ
    change x k ^ 2 * (φ a : PolynomialRing k) = y k * (φ b : PolynomialRing k) at hφ
    have hdiv : y k ∣ (φ a : PolynomialRing k) := by
      have h : y k ∣ x k ^ 2 * (φ a : PolynomialRing k) := by
        rw [hφ]
        exact dvd_mul_right _ _
      rcases (MvPolynomial.X_prime (i := (1 : Fin 2))).dvd_or_dvd h with h | h
      · have hx : y k ∣ x k := (MvPolynomial.X_prime (i := (1 : Fin 2))).dvd_of_dvd_pow h
        have hf : (1 : Fin 2) = 0 := MvPolynomial.X_dvd_X.mp hx
        norm_num at hf
      · exact h
    obtain ⟨p, hp⟩ := hdiv
    refine ⟨p, ?_⟩
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change ((c : ring k) : PolynomialRing k) * p = (φ c : PolynomialRing k)
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (1 : Fin 2))
    have hac : (c : ring k) • a = idealGeneratorY k • c := by
      apply Subtype.ext
      exact mul_comm _ _
    have hφc := congrArg (fun z : ring k => (z : PolynomialRing k)) (congrArg φ hac)
    rw [map_smul, map_smul] at hφc
    change ((c : ring k) : PolynomialRing k) * (φ a : PolynomialRing k) =
      y k * (φ c : PolynomialRing k) at hφc
    calc
      y k * (((c : ring k) : PolynomialRing k) * p) =
          ((c : ring k) : PolynomialRing k) * (y k * p) := by ring
      _ = y k * (φ c : PolynomialRing k) := by rw [← hp]; exact hφc

/-- The linear identification `Hom_R(𝔪, R) ≃ k[x, y]`, parametrized by
an explicit bijectivity proof for the multiplication map. -/
@[stacks 0EBB "Example 15.23.17 (4)"]
noncomputable def idealDualEquivAmbientOf
    (hbij : Function.Bijective (ambientToIdealDual k)) :
    Dual (ring k) (ideal k) ≃ₗ[ring k] PolynomialRing k :=
  (LinearEquiv.ofBijective (ambientToIdealDual k) hbij).symm

/-- The inverse of `idealDualEquivAmbientOf k hbij` is multiplication by an ambient polynomial. -/
@[simp]
theorem idealDualEquivAmbientOf_symm_apply
    (hbij : Function.Bijective (ambientToIdealDual k)) (p : PolynomialRing k) :
    (idealDualEquivAmbientOf k hbij).symm p = ambientElementAction k p := by
  rfl

/-- The multiplication map `ambientToIdealDual k` uniquely determines
`idealDualEquivAmbientOf k hbij`. -/
theorem idealDualEquivAmbientOf_unique
    (hbij : Function.Bijective (ambientToIdealDual k))
    (e : Dual (ring k) (ideal k) ≃ₗ[ring k] PolynomialRing k)
    (h : e.symm.toLinearMap = ambientToIdealDual k) : e = idealDualEquivAmbientOf k hbij := by
  have hs : e.symm = (idealDualEquivAmbientOf k hbij).symm :=
    LinearEquiv.toLinearMap_injective h
  exact congrArg LinearEquiv.symm hs

/-- The equivalence `idealDualEquivAmbientOf k hbij` is independent of the chosen proof that
`ambientToIdealDual k` is bijective. -/
theorem idealDualEquivAmbientOf_congr
    (hbij hbij' : Function.Bijective (ambientToIdealDual k)) :
    idealDualEquivAmbientOf k hbij = idealDualEquivAmbientOf k hbij' := by
  rfl

/-- The counterexample ring is Noetherian. -/
@[stacks 0EBB "Example 15.23.17 (5)"]
instance ringIsNoetherian : IsNoetherianRing (ring k) := by
  letI : Algebra.FiniteType k (ring k) :=
    Algebra.FiniteType.adjoin_of_finite (by simp)
  exact Algebra.FiniteType.isNoetherianRing k (ring k)

/-- The ambient polynomial ring is finite as a module over `ring k`. -/
@[stacks 0EBB "Example 15.23.17 (6)"]
instance ambientModuleFinite : Module.Finite (ring k) (PolynomialRing k) := by
  classical
  apply Module.Finite.of_fg_top
  refine ⟨{(1 : PolynomialRing k), x k}, ?_⟩
  rw [Finset.coe_pair]
  apply top_unique
  intro p _
  obtain ⟨a, b, hp⟩ := exists_eq_add_mul_x k p
  apply Submodule.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  change (a : PolynomialRing k) * 1 + (b : PolynomialRing k) * x k = p
  simpa only [mul_one] using hp.symm

/-- The ambient polynomial ring is reflexive as an `ring k`-module. -/
@[stacks 0EBB "Example 15.23.17 (7)"]
theorem ambient_isReflexive : Module.IsReflexive (ring k) (PolynomialRing k) := by
  have h : (ambientDualEquivIdeal k).dualMap.toLinearMap.comp (ambientToIdealDual k) =
      Module.Dual.eval (ring k) (PolynomialRing k) := by
    apply LinearMap.ext
    intro p
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    exact (ambientDual_apply_eq_mul_evalOne k φ p).symm
  constructor
  rw [← h]
  exact (ambientDualEquivIdeal k).dualMap.bijective.comp (ambientToIdealDual_bijective k)

/-- The ambient polynomial ring satisfies module `(S₂)`. -/
@[stacks 0EBB "Example 15.23.17 (8)"]
theorem ambient_serreConditionSTwo : Module.SerreConditionS (ring k) (PolynomialRing k) 2 := sorry

/-- The origin ideal consists precisely of the elements with zero constant coefficient. -/
theorem mem_ideal_iff_constantCoeff_eq_zero (a : ring k) :
    a ∈ ideal k ↔ constantCoeff (a : PolynomialRing k) = 0 := by
  have hle : ideal k ≤ RingHom.ker
      ((constantCoeff : PolynomialRing k →+* k).comp (ring k).val.toRingHom) := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [idealGeneratorSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp [RingHom.mem_ker, idealGeneratorY, idealGeneratorXSq, idealGeneratorXY,
        idealGeneratorXCube, x, y]
  constructor
  · exact fun ha => hle ha
  · intro ha
    simpa [ha] using sub_constantCoeff_mem_ideal k a

/-- The origin ideal is the kernel of evaluation at the origin. -/
theorem ideal_eq_ker_constantCoeff : ideal k = RingHom.ker
    ((constantCoeff : PolynomialRing k →+* k).comp (ring k).val.toRingHom) := by
  ext a
  exact mem_ideal_iff_constantCoeff_eq_zero k a

/-- The origin ideal is prime, as the kernel of a map to the coefficient field. -/
instance idealIsPrime : (ideal k).IsPrime := by
  rw [ideal_eq_ker_constantCoeff]
  exact RingHom.ker_isPrime _

/-- The chain `(0) ⊊ (x) ∩ R ⊊ 𝔪` gives local dimension at least two at the origin. -/
theorem two_le_ringKrullDim_at_ideal :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime (ideal k)) := by
  let q : Ideal (ring k) := (Ideal.span {x k}).comap (ring k).val.toRingHom
  haveI : (Ideal.span {x k}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (MvPolynomial.X_prime (i := (0 : Fin 2)))
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : q ≤ ideal k := by
    intro a ha
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp ha
    apply (mem_ideal_iff_constantCoeff_eq_zero k a).mpr
    change constantCoeff (a : PolynomialRing k) = 0
    change (a : PolynomialRing k) = x k * p at hp
    rw [hp]
    simp [x]
  have hqne : q ≠ ⊥ := by
    intro hq
    have hmem : idealGeneratorXSq k ∈ q := by
      change x k ^ 2 ∈ Ideal.span {x k}
      exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by decide))
    rw [hq, Ideal.mem_bot] at hmem
    have hzero := congrArg (fun a : ring k => (a : PolynomialRing k)) hmem
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hzero
  have hqne' : q ≠ ideal k := by
    intro heq
    have hy : idealGeneratorY k ∈ q := by
      rw [heq]
      exact Ideal.subset_span (by simp [idealGeneratorSet])
    have hdiv : x k ∣ y k := Ideal.mem_span_singleton.mp hy
    have h01 : (0 : Fin 2) = 1 := MvPolynomial.X_dvd_X.mp hdiv
    norm_num at h01
  let L := Localization.AtPrime (ideal k)
  let qL := q.map (algebraMap (ring k) L)
  haveI : qL.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime (ideal k) (S := L) hqm
  have hqL : qL.under (ring k) = q :=
    Ideal.under_map_of_isLocalizationAtPrime (ideal k) (S := L) hqm
  have hqLne : qL ≠ ⊥ := by
    intro heq
    have : q = ⊥ := by
      rw [← hqL, heq]
      exact FaithfulSMul.ker_algebraMap_eq_bot (ring k) L
    exact hqne this
  have hqLmax : qL < IsLocalRing.maximalIdeal L := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hqm
    · intro heq
      have := congrArg (Ideal.under (ring k)) heq
      rw [hqL, Localization.AtPrime.under_maximalIdeal] at this
      exact hqne' this
  have h1 : (1 : ℕ∞) ≤ qL.height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime
      (bot_lt_iff_ne_bot.mpr hqLne : (⊥ : Ideal L) < qL)
    simpa using this
  have h2 : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal L).height :=
    (add_le_add h1 (le_refl (1 : ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime hqLmax)
  exact (WithBot.coe_le_coe.mpr h2).trans Ideal.height_le_ringKrullDim_of_isPrime

open scoped Pointwise in
open RingTheory.Sequence in
/-- An element outside a local ring embedded in a domain, whose products with the maximal
ideal lie in the ring, obstructs every regular sequence of length at least two. -/
theorem moduleDepth_le_one_of_fraction_obstruction
    {A K : Type*} [CommRing A] [IsLocalRing A] [CommRing K] [IsDomain K]
    (f : A →+* K) (hf : Function.Injective f) (z : K)
    (hz : ∀ a, f a ≠ z)
    (hmul : ∀ a ∈ IsLocalRing.maximalIdeal A, ∃ b, f b = f a * z) :
    moduleDepth A A ≤ 1 := by
  have hIM : IsLocalRing.maximalIdeal A • (⊤ : Submodule A A) ≠ ⊤ := by
    change IsLocalRing.maximalIdeal A * (⊤ : Ideal A) ≠ ⊤
    simpa using (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  change (IsLocalRing.maximalIdeal A).regularSequenceDepth A ≤ 1
  rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM]
  apply sSup_le
  rintro d ⟨rs, hreg, hmem, rfl⟩
  suffices rs.length ≤ 1 by exact_mod_cast this
  cases rs with
  | nil => simp
  | cons a rs =>
    cases rs with
    | nil => simp
    | cons b rs =>
      exfalso
      have ha : a ∈ IsLocalRing.maximalIdeal A :=
        hmem (Ideal.subset_span (by simp))
      have hb : b ∈ IsLocalRing.maximalIdeal A :=
        hmem (Ideal.subset_span (by simp))
      obtain ⟨c, hc⟩ := hmul a ha
      obtain ⟨e, he⟩ := hmul b hb
      have hreg' := (isRegular_cons_iff A a (b :: rs)).mp hreg
      have hreg'' := (isRegular_cons_iff (QuotSMulTop a A) b rs).mp hreg'.2
      have ha0 : a ≠ 0 := by
        intro ha0
        have h10 : (1 : A) = 0 := hreg'.1 (by simp [ha0])
        exact one_ne_zero h10
      have hbc : b • c ∈ a • (⊤ : Submodule A A) := by
        apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        refine ⟨e, Submodule.mem_top, ?_⟩
        apply hf
        simp only [smul_eq_mul, map_mul, hc, he]
        ring
      have hc' : c ∈ a • (⊤ : Submodule A A) :=
        mem_of_isSMulRegular_quotient_of_smul_mem hreg''.1 hbc
      obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hc'
      apply hz w
      have hfa : f a ≠ 0 := by simpa only [← map_zero f] using hf.ne ha0
      apply mul_left_cancel₀ hfa
      rw [← hc, ← hw]
      exact (map_mul f a w).symm

/-- At the origin, the missing element `x` obstructs depth at least two. -/
theorem moduleDepth_at_ideal_le_one : moduleDepth (Localization.AtPrime (ideal k))
    (Localization.AtPrime (ideal k)) ≤ 1 := by
  let L := Localization.AtPrime (ideal k)
  let F := FractionRing (PolynomialRing k)
  let g : ring k →+* F := (algebraMap (PolynomialRing k) F).comp (ring k).val.toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (PolynomialRing k) F).comp Subtype.val_injective
  have hu : ∀ s : (ideal k).primeCompl, IsUnit (g s) := by
    intro s
    apply isUnit_iff_ne_zero.mpr
    apply (map_ne_zero_iff g hg).mpr
    intro hs
    exact s.property (hs ▸ (ideal k).zero_mem)
  let f : L →+* F := IsLocalization.lift hu
  have hf : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (ideal k).primeCompl f).mpr
    intro a b
    simp only [f, IsLocalization.lift_eq]
    exact ⟨fun h => by simpa only [f, IsLocalization.lift_eq] using congrArg f h,
      fun h => congrArg (algebraMap (ring k) L) (hg h)⟩
  let z : F := algebraMap (PolynomialRing k) F (x k)
  apply moduleDepth_le_one_of_fraction_obstruction f hf z
  · intro a ha
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (ideal k).primeCompl a
    have hr : (r : PolynomialRing k) = (s : PolynomialRing k) * x k := by
      apply IsFractionRing.injective (PolynomialRing k) F
      rw [map_mul]
      change g r = g s * z
      exact (IsLocalization.lift_mk'_spec hu r z s).mp ha
    have h := constantCoeff_pderiv_x_eq_zero k r
    rw [hr] at h
    have hc : constantCoeff (s : PolynomialRing k) = 0 := by
      simpa [x, pderiv_mul] using h
    exact s.property ((mem_ideal_iff_constantCoeff_eq_zero k s).mpr hc)
  · intro a ha
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (ideal k).primeCompl a
    have hr : r ∈ ideal k := (IsLocalization.AtPrime.mk'_mem_maximal_iff L (ideal k) r s).mp ha
    let b : ring k := ⟨(r : PolynomialRing k) * x k, ideal_mul_x_mem_ring k r hr⟩
    refine ⟨IsLocalization.mk' L b s, ?_⟩
    apply (IsLocalization.lift_mk'_spec hu b _ s).mpr
    have hden : f (IsLocalization.mk' L r s) * g s = g r := by
      simpa only [map_mul, f, IsLocalization.lift_eq] using
        congrArg f (IsLocalization.mk'_spec L r s)
    change g b = g s * (f (IsLocalization.mk' L r s) * z)
    calc
      g b = g r * z := by exact map_mul (algebraMap (PolynomialRing k) F) _ _
      _ = g s * (f (IsLocalization.mk' L r s) * z) := by rw [← hden]; ring

/-- The counterexample ring itself does not satisfy `(S₂)`. -/
@[stacks 0EBB "Example 15.23.17 (9)"]
theorem ring_not_serreConditionSTwo : ¬ ((ring k) ⊧ (S₂)) := by
  intro h
  have hdepth := SerreConditionS.moduleDepth_localizationAtPrime_ge_min (ring k) h
    ⟨ideal k, inferInstance⟩
  have htwo : (2 : WithBot ℕ∞) ≤ min (↑(2 : ℕ))
      (ringKrullDim (Localization.AtPrime (ideal k))) :=
    le_min (by norm_num) (two_le_ringKrullDim_at_ideal k)
  have hle : (WithBot.some (moduleDepth (Localization.AtPrime (ideal k))
      (Localization.AtPrime (ideal k))) : WithBot ℕ∞) ≤ 1 :=
    WithBot.coe_le_coe.mpr (moduleDepth_at_ideal_le_one k)
  have : (2 : WithBot ℕ∞) ≤ 1 := htwo.trans (hdepth.trans hle)
  norm_num at this

end

end Module.ReflexiveCounterexample
