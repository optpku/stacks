module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Rational functions over a Frobenius-image subfield

Power substitution embeds the prime-field rational function field into itself.
Partial derivatives over its image are defined by the quotient rule.
-/

public section

noncomputable section

namespace MvRatFunc.Frobenius

/-- The rational function field in `n` variables over `ZMod p`. -/
abbrev functionField (n p : ℕ) [Fact p.Prime] : Type :=
  FractionRing (MvPolynomial (Fin n) (ZMod p))

/-- The fraction-field endomorphism induced by substitution of each variable by its
`p`th power. -/
def expandFraction (n p : ℕ) [Fact p.Prime] :
    functionField n p →+* functionField n p :=
  let substitution :=
    (MvPolynomial.expand p :
      MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p)).toRingHom
  IsLocalization.map (functionField n p) substitution
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective substitution
      (MvPolynomial.expand_injective (Nat.Prime.pos Fact.out)))

/-- Power substitution sends each rational-function variable to its `p`th power. -/
theorem expandFraction_X (n p : ℕ) [Fact p.Prime] (index : Fin n) :
    expandFraction n p
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
          (MvPolynomial.X index)) =
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
        (MvPolynomial.X index) ^ p := by
  simp [expandFraction, IsLocalization.map_eq]

/-- The image subfield of power substitution on the rational function field. -/
@[expose]
def baseSubfield (n p : ℕ) [Fact p.Prime] : Subfield (functionField n p) :=
  (expandFraction n p).fieldRange

/-- The field of rational functions in the `p`th powers of the variables. -/
abbrev baseField (n p : ℕ) [Fact p.Prime] : Type := baseSubfield n p

/-- A coordinate of the rational function field over the prime field. -/
@[expose]
def coordinate (n p : ℕ) [Fact p.Prime] (index : Fin n) : functionField n p :=
  algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) (MvPolynomial.X index)

/-- The image of a coordinate under power substitution, viewed in the image subfield. -/
@[expose]
def baseCoordinate (n p : ℕ) [Fact p.Prime] (index : Fin n) : baseField n p :=
  (expandFraction n p).rangeRestrictField (coordinate n p index)

/-- The inclusion of the power-substitution image sends its variable generators to
the `p`th powers of the ambient variables. -/
theorem algebraMap_X (n p : ℕ) [Fact p.Prime] (index : Fin n) :
    algebraMap (baseField n p) (functionField n p)
        ((expandFraction n p).rangeRestrictField
          (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
            (MvPolynomial.X index))) =
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
        (MvPolynomial.X index) ^ p := by
  change expandFraction n p
    (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
      (MvPolynomial.X index)) = _
  exact expandFraction_X n p index

/-- The rational function field is finite over the subfield of `p`th powers. -/
instance finite (n p : ℕ) [Fact p.Prime] :
    Module.Finite (baseField n p) (functionField n p) := by
  classical
  let R := MvPolynomial (Fin n) (ZMod p)
  let K := functionField n p
  let F := baseField n p
  let L : IntermediateField F K :=
    IntermediateField.adjoin F (Set.range (coordinate n p))
  have hcoord : ∀ i : Fin n, IsIntegral F (coordinate n p i) := by
    intro i
    refine ⟨Polynomial.X ^ p - Polynomial.C (baseCoordinate n p i),
      Polynomial.monic_X_pow_sub_C _ (Nat.Prime.ne_zero Fact.out), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    apply sub_eq_zero.mpr
    simpa [coordinate, baseCoordinate, R, F, K] using
      (algebraMap_X n p i).symm
  letI := Set.Finite.fintype (Set.finite_range (coordinate n p))
  have hLfin : Module.Finite F L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact hcoord i
  have hpoly : ∀ q : R, algebraMap R K q ∈ L := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
        have hc : algebraMap R K (MvPolynomial.C a) ∈ baseSubfield n p := by
          change algebraMap R K (MvPolynomial.C a) ∈ (expandFraction n p).fieldRange
          rw [RingHom.mem_fieldRange]
          refine ⟨algebraMap R K (MvPolynomial.C a), ?_⟩
          rw [expandFraction, IsLocalization.map_eq]
          change algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
            (MvPolynomial.expand p (MvPolynomial.C a)) = _
          rw [MvPolynomial.expand_C]
        change algebraMap F K
            (⟨algebraMap R K (MvPolynomial.C a), hc⟩ : baseField n p) ∈ L
        exact L.algebraMap_mem _
    | add a b ha hb =>
        simpa only [map_add] using L.add_mem ha hb
    | mul_X a i ha =>
        have hi : coordinate n p i ∈ L := by
          change coordinate n p i ∈ IntermediateField.adjoin F
            (Set.range (coordinate n p))
          exact IntermediateField.subset_adjoin F (Set.range (coordinate n p))
            (Set.mem_range.mpr ⟨i, rfl⟩)
        have hi' : algebraMap R K (MvPolynomial.X i) ∈ L := by
          simpa [coordinate] using hi
        simpa only [map_mul, MvPolynomial.map_X] using L.mul_mem ha hi'
  have hLtop : L = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨numerator, denominator, hdenominator, rfl⟩ :=
      IsFractionRing.div_surjective R x
    exact div_mem (hpoly numerator) (hpoly denominator)
  apply Module.Finite.of_surjective L.val.toLinearMap
  intro x
  have hx : x ∈ L := by
    rw [hLtop]
    trivial
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The quotient-rule expression for the partial derivative of a rational function,
computed from a chosen polynomial numerator and denominator. -/
private def pderivValue (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (value : functionField n p) : functionField n p :=
  let numerator := (IsFractionRing.div_surjective (MvPolynomial (Fin n) (ZMod p)) value).choose
  let denominator :=
    (IsFractionRing.div_surjective (MvPolynomial (Fin n) (ZMod p)) value).choose_spec.choose
  (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
      (MvPolynomial.pderiv index numerator) *
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator -
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator *
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
        (MvPolynomial.pderiv index denominator)) /
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator ^ 2

/-- The quotient-rule value agrees with every polynomial fraction representation
having a nonzero denominator. -/
private theorem pderivValue_div (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (numerator denominator : MvPolynomial (Fin n) (ZMod p))
    (h_denominator : denominator ≠ 0) :
    pderivValue n p index
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator /
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator) =
      (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
          (MvPolynomial.pderiv index numerator) *
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator -
        algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator *
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
            (MvPolynomial.pderiv index denominator)) /
        algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator ^ 2 := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let f : R →+* functionField n p := algebraMap R (functionField n p)
  let z := f numerator / f denominator
  let a := (IsFractionRing.div_surjective R z).choose
  let b := (IsFractionRing.div_surjective R z).choose_spec.choose
  have hb := (IsFractionRing.div_surjective R z).choose_spec.choose_spec
  have hb0 : f b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb.1)
  have hd0 : f denominator ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff).not.mpr h_denominator
  have hc : a * denominator = numerator * b := by
    apply IsFractionRing.injective R (functionField n p)
    simpa only [map_mul] using (div_eq_div_iff hb0 hd0).mp hb.2
  have hcross := congrArg f hc
  have hdiff := congrArg (fun q : R => f (MvPolynomial.pderiv index q)) hc
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hdiff
  simp only [map_mul] at hcross
  change (f (MvPolynomial.pderiv index a) * f b -
      f a * f (MvPolynomial.pderiv index b)) / f b ^ 2 = _
  change _ = (f (MvPolynomial.pderiv index numerator) * f denominator -
      f numerator * f (MvPolynomial.pderiv index denominator)) / f denominator ^ 2
  field_simp [hb0, hd0]
  linear_combination f b * f denominator * hdiff -
    (f denominator * f (MvPolynomial.pderiv index b) +
      f b * f (MvPolynomial.pderiv index denominator)) * hcross

/-- The quotient-rule partial derivative is additive. -/
private theorem pderivValue_add (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (left right : functionField n p) :
    pderivValue n p index (left + right) =
      pderivValue n p index left + pderivValue n p index right := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let f : R →+* functionField n p := algebraMap R (functionField n p)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R left
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective R right
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hb0 : f b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr hb'
  have hd0 : f d ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr hd'
  have hsum : f a / f b + f c / f d = f (a * d + c * b) / f (b * d) := by
    simp only [map_add, map_mul]
    field_simp [hb0, hd0]
  rw [hsum, pderivValue_div n p index _ _ (mul_ne_zero hb' hd'),
    pderivValue_div n p index a b hb', pderivValue_div n p index c d hd']
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  dsimp [f, R] at hb0 hd0 ⊢
  field_simp [hb0, hd0]
  ring

/-- Polynomial partial derivatives vanish after power substitution in characteristic `p`. -/
private theorem pderiv_expand_eq_zero (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (polynomial : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial.pderiv index (MvPolynomial.expand p polynomial) = 0 := by
  induction polynomial using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    simp [map_mul, MvPolynomial.expand_X, Derivation.leibniz,
      Derivation.leibniz_pow, ha, nsmul_eq_mul]

/-- The quotient-rule partial derivative is linear over the power-substitution image. -/
private theorem pderivValue_smul (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (scalar : baseField n p) (value : functionField n p) :
    pderivValue n p index (scalar • value) = scalar • pderivValue n p index value := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let f : R →+* functionField n p := algebraMap R (functionField n p)
  obtain ⟨s, hs⟩ := scalar.property
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R s
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective R value
  have hb' : MvPolynomial.expand p b ≠ 0 :=
    (MvPolynomial.expand_ne_zero (Nat.Prime.pos Fact.out)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hb0 : f (MvPolynomial.expand p b) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff).not.mpr hb'
  have hd0 : f d ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr hd'
  have hscalar : (scalar : functionField n p) =
      f (MvPolynomial.expand p a) / f (MvPolynomial.expand p b) := by
    rw [← hs, map_div₀]
    dsimp [R, f]
    simp [expandFraction, IsLocalization.map_eq]
  change pderivValue n p index ((scalar : functionField n p) * (f c / f d)) =
    (scalar : functionField n p) * pderivValue n p index (f c / f d)
  rw [hscalar]
  have hprod : f (MvPolynomial.expand p a) / f (MvPolynomial.expand p b) * (f c / f d) =
      f (MvPolynomial.expand p a * c) / f (MvPolynomial.expand p b * d) := by
    simp only [map_mul]
    exact div_mul_div_comm _ _ _ _
  rw [hprod, pderivValue_div n p index _ _ (mul_ne_zero hb' hd'),
    pderivValue_div n p index c d hd']
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_expand_eq_zero, map_add, map_mul,
    map_zero, mul_zero]
  dsimp [f, R] at hb0 hd0 ⊢
  field_simp [hb0, hd0]
  ring

/-- The quotient-rule partial derivative vanishes at one. -/
private theorem pderivValue_one (n p : ℕ) [Fact p.Prime] (index : Fin n) :
    pderivValue n p index 1 = 0 := by
  simpa using pderivValue_div n p index 1 1 one_ne_zero

/-- The quotient-rule partial derivative satisfies the Leibniz rule. -/
private theorem pderivValue_mul (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (left right : functionField n p) :
    pderivValue n p index (left * right) =
      left • pderivValue n p index right + right • pderivValue n p index left := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let f : R →+* functionField n p := algebraMap R (functionField n p)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R left
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective R right
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hb0 : f b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr hb'
  have hd0 : f d ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr hd'
  have hprod : f a / f b * (f c / f d) = f (a * c) / f (b * d) := by
    simp only [map_mul]
    exact div_mul_div_comm _ _ _ _
  rw [hprod, pderivValue_div n p index _ _ (mul_ne_zero hb' hd'),
    pderivValue_div n p index a b hb', pderivValue_div n p index c d hd']
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  dsimp [f, R] at hb0 hd0 ⊢
  field_simp [hb0, hd0]
  ring

/-- The partial derivative of rational functions in a specified variable, relative
to the subfield of `p`th powers. -/
def pderiv (n p : ℕ) [Fact p.Prime] (index : Fin n) :
    Derivation (baseField n p) (functionField n p) (functionField n p) where
  toFun := pderivValue n p index
  map_add' := pderivValue_add n p index
  map_smul' := pderivValue_smul n p index
  map_one_eq_zero' := pderivValue_one n p index
  leibniz' := pderivValue_mul n p index

/-- The relative partial derivative satisfies the quotient rule for every polynomial
numerator and nonzero polynomial denominator. -/
theorem pderiv_div (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (numerator denominator : MvPolynomial (Fin n) (ZMod p))
    (h_denominator : denominator ≠ 0) :
    pderiv n p index
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator /
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator) =
      (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
          (MvPolynomial.pderiv index numerator) *
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator -
        algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator *
          algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
            (MvPolynomial.pderiv index denominator)) /
        algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator ^ 2 := by
  exact pderivValue_div n p index numerator denominator h_denominator

/-- The rational-function partial derivative extends the polynomial partial derivative. -/
theorem pderiv_algebraMap (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (polynomial : MvPolynomial (Fin n) (ZMod p)) :
    pderiv n p index
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) polynomial) =
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
        (MvPolynomial.pderiv index polynomial) := by
  simpa using pderiv_div n p index polynomial 1 one_ne_zero

/-- The partial derivative of its own variable is one. -/
theorem pderiv_X (n p : ℕ) [Fact p.Prime] (index : Fin n) :
    pderiv n p index
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
          (MvPolynomial.X index)) = 1 := by
  rw [pderiv_algebraMap, MvPolynomial.pderiv_X_self, map_one]

/-- The partial derivative vanishes on each other variable. -/
theorem pderiv_X_of_ne (n p : ℕ) [Fact p.Prime] {index other : Fin n}
    (h_ne : other ≠ index) :
    pderiv n p index
        (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
          (MvPolynomial.X other)) = 0 := by
  rw [pderiv_algebraMap, MvPolynomial.pderiv_X_of_ne h_ne, map_zero]

end MvRatFunc.Frobenius
