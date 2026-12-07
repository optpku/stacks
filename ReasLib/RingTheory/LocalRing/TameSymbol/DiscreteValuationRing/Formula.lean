module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing.Factorization

@[expose] public section

/-!
# The tame symbol of a discrete valuation ring

This module constructs the usual tame symbol on the units of an arbitrary fraction field of a
discrete valuation ring. Its value is obtained by reducing the signed valuation-zero ratio in the
residue field.
-/

noncomputable section

open IsDedekindDomain
open scoped nonZeroDivisors WithZero

universe u v

namespace DVR.TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The additive order attached to the maximal-ideal valuation of a discrete valuation ring. -/
noncomputable def ord (x : Kˣ) : ℤ :=
  -WithZero.log (((IsDiscreteValuationRing.maximalIdeal A).valuation K) (x : K))

/-- The additive order sends products to sums. -/
theorem ord_mul (x y : Kˣ) : ord A K (x * y) = ord A K x + ord A K y := by
  unfold ord
  simp only [Units.val_mul]
  rw [Valuation.map_mul, WithZero.log_mul (by simp) (by simp)]
  ring

/-- The additive order negates under inversion. -/
theorem ord_inv (x : Kˣ) : ord A K x⁻¹ = -ord A K x := by
  unfold ord
  simp only [Units.val_inv_eq_inv_val]
  rw [map_inv₀, WithZero.log_inv]

/-- The canonical fraction-ring unit map, shared with the total-fraction-ring construction. -/
noncomputable abbrev mapNonzero (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] : A⁰ →* Kˣ :=
  _root_.TameSymbol.Total.mapNonzero A K

/-- The underlying element of `mapNonzero A K a` is the image of `a` under `algebraMap A K`. -/
theorem coe_mapNonzero_apply (a : A⁰) :
    (mapNonzero A K a : K) = algebraMap A K a :=
  _root_.TameSymbol.Total.coe_mapNonzero_apply A K a

/-- The signed valuation-zero ratio whose residue is the tame symbol. -/
def signedRatio (x y : Kˣ) : Kˣ :=
  (-1 : Kˣ) ^ (ord A K x * ord A K y) * x ^ ord A K y / y ^ ord A K x

/-- The signed ratio is explicitly the sign times the quotient with crossed orders. -/
theorem signedRatio_apply (x y : Kˣ) :
    signedRatio A K x y =
      (-1 : Kˣ) ^ (ord A K x * ord A K y) * x ^ ord A K y / y ^ ord A K x := rfl

/-- The signed ratio has multiplicative valuation one. -/
theorem signedRatio_valuation (x y : Kˣ) :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K) (signedRatio A K x y : K) = 1 := by
  let v := (IsDiscreteValuationRing.maximalIdeal A).valuation K
  rw [signedRatio_apply]
  simp only [Units.val_mul, div_eq_mul_inv, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val]
  simp only [Valuation.map_mul, map_inv₀, map_zpow₀]
  have hneg : v ((-1 : Kˣ) : K) = 1 := by
    change v (-1 : K) = 1
    rw [Valuation.map_neg, Valuation.map_one]
  rw [hneg, one_zpow, one_mul]
  let q := v (x : K) ^ ord A K y / v (y : K) ^ ord A K x
  have hxv : v (x : K) ≠ 0 := by
    intro h
    apply Units.ne_zero x
    exact MonoidWithZeroHom.map_eq_zero_iff.mp h
  have hyv : v (y : K) ≠ 0 := by
    intro h
    apply Units.ne_zero y
    exact MonoidWithZeroHom.map_eq_zero_iff.mp h
  have hq : q ≠ 0 := by
    dsimp [q]
    exact div_ne_zero (zpow_ne_zero (ord A K y) hxv) (zpow_ne_zero (ord A K x) hyv)
  have hlog : WithZero.log q = 0 := by
    dsimp [q]
    rw [WithZero.log_div (zpow_ne_zero (ord A K y) hxv)
      (zpow_ne_zero (ord A K x) hyv),
      WithZero.log_zpow, WithZero.log_zpow]
    simp [q, ord]
    ring
  have hq_one : q = 1 := by
    calc
      q = WithZero.exp (WithZero.log q) := (WithZero.exp_log hq).symm
      _ = 1 := by rw [hlog, WithZero.exp_zero]
  simpa [q, v, div_eq_mul_inv] using hq_one

/-- The signed ratio belongs to the unit group of the maximal-ideal valuation subring. -/
theorem signedRatio_mem_unitGroup (x y : Kˣ) :
    signedRatio A K x y ∈
      ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup := by
  rw [Valuation.mem_unitGroup_iff]
  exact signedRatio_valuation A K x y

/-- The canonical equivalence from the DVR to its maximal-ideal valuation subring. -/
noncomputable def valuationSubringEquiv :
    A ≃+* ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring

/-- Reduction from the unit group of the maximal-ideal valuation subring to the residue-field
units of `A`. -/
noncomputable def residueUnit :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup →*
      (IsLocalRing.ResidueField A)ˣ :=
  (Units.map
    (IsLocalRing.ResidueField.mapEquiv
      (valuationSubringEquiv A K)).symm.toMonoidHom).comp
      (((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
        |>.unitGroupToResidueFieldUnits)

/-- Transporting a reduced unit forward to the valuation subring recovers its canonical residue. -/
theorem residueUnit_apply
    (z : ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup) :
    Units.map
        (IsLocalRing.ResidueField.mapEquiv
          (valuationSubringEquiv A K)).toMonoidHom
        (residueUnit A K z) =
      (((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
        |>.unitGroupToResidueFieldUnits) z := by
  let e := IsLocalRing.ResidueField.mapEquiv (valuationSubringEquiv A K)
  let g := (((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
    |>.unitGroupToResidueFieldUnits)
  change Units.map e.toMonoidHom (Units.map e.symm.toMonoidHom (g z)) = g z
  apply Units.ext
  change e (e.symm (g z : IsLocalRing.ResidueField
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring)) =
    (g z : IsLocalRing.ResidueField
      ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring)
  simp

/-- The signed ratio, packaged as a unit of the maximal-ideal valuation subring. -/
noncomputable def signedRatioUnit (x y : Kˣ) :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup :=
  ⟨signedRatio A K x y, signedRatio_mem_unitGroup A K x y⟩

/-- Forgetting the valuation-subring membership of `signedRatioUnit` gives `signedRatio`. -/
theorem coe_signedRatioUnit (x y : Kˣ) :
    (signedRatioUnit A K x y : Kˣ) = signedRatio A K x y := rfl

/-- The residue of the signed valuation-zero ratio. -/
noncomputable def rawValue (x y : Kˣ) : (IsLocalRing.ResidueField A)ˣ :=
  residueUnit A K (signedRatioUnit A K x y)

/-- The raw tame-symbol value is multiplicative in its first argument. -/
theorem rawValue_mul_left (x₁ x₂ y : Kˣ) :
    rawValue A K (x₁ * x₂) y = rawValue A K x₁ y * rawValue A K x₂ y := by
  change residueUnit A K (signedRatioUnit A K (x₁ * x₂) y) =
    residueUnit A K (signedRatioUnit A K x₁ y) * residueUnit A K (signedRatioUnit A K x₂ y)
  have hs : signedRatioUnit A K (x₁ * x₂) y =
      signedRatioUnit A K x₁ y * signedRatioUnit A K x₂ y := by
    apply Subtype.ext
    change signedRatio A K (x₁ * x₂) y =
      signedRatio A K x₁ y * signedRatio A K x₂ y
    simp [signedRatio, ord_mul, div_eq_mul_inv, zpow_add, mul_zpow,
      mul_assoc, mul_comm, mul_left_comm]
    rw [add_mul, zpow_add]
  rw [hs, map_mul]

/-- The raw tame-symbol value sends one in its first argument to one. -/
theorem rawValue_one_left (y : Kˣ) : rawValue A K 1 y = 1 := by
  change residueUnit A K (signedRatioUnit A K 1 y) = 1
  have h : signedRatioUnit A K 1 y = (1 : _) := by
    apply Subtype.ext
    change signedRatio A K 1 y = 1
    unfold signedRatio
    simp [ord]
  rw [h]
  exact map_one _

/-- The raw tame-symbol value is multiplicative in its second argument. -/
theorem rawValue_mul_right (x y₁ y₂ : Kˣ) :
    rawValue A K x (y₁ * y₂) = rawValue A K x y₁ * rawValue A K x y₂ := by
  change residueUnit A K (signedRatioUnit A K x (y₁ * y₂)) =
    residueUnit A K (signedRatioUnit A K x y₁) * residueUnit A K (signedRatioUnit A K x y₂)
  have hs : signedRatioUnit A K x (y₁ * y₂) =
      signedRatioUnit A K x y₁ * signedRatioUnit A K x y₂ := by
    apply Subtype.ext
    change signedRatio A K x (y₁ * y₂) =
      signedRatio A K x y₁ * signedRatio A K x y₂
    simp [signedRatio, ord_mul, div_eq_mul_inv, zpow_add, mul_zpow,
      mul_assoc, mul_comm, mul_left_comm]
    try rw [mul_add]
    have hsign : (-1 : Kˣ) ^
        (ord A K x * ord A K y₁ + ord A K x * ord A K y₂) =
        (-1 : Kˣ) ^ (ord A K x * ord A K y₁) *
          (-1 : Kˣ) ^ (ord A K x * ord A K y₂) := by
      rw [zpow_add]
    calc
      _ = x ^ ord A K y₂ *
          ((-1 : Kˣ) ^ (ord A K x * ord A K y₁) *
            (-1 : Kˣ) ^ (ord A K x * ord A K y₂)) := by
        exact congrArg (fun t : Kˣ ↦ x ^ ord A K y₂ * t) hsign
      _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]
  rw [hs, map_mul]

/-- The raw tame-symbol value sends one in its second argument to one. -/
theorem rawValue_one_right (x : Kˣ) : rawValue A K x 1 = 1 := by
  change residueUnit A K (signedRatioUnit A K x 1) = 1
  have h : signedRatioUnit A K x 1 = (1 : _) := by
    apply Subtype.ext
    change signedRatio A K x 1 = 1
    unfold signedRatio
    simp [ord]
  rw [h]
  exact map_one _

/-- For fixed first argument, the tame symbol is a homomorphism in the second argument. -/
noncomputable def valueRight (x : Kˣ) : Kˣ →* (IsLocalRing.ResidueField A)ˣ where
  toFun := rawValue A K x
  map_one' := rawValue_one_right A K x
  map_mul' := rawValue_mul_right A K x

/-- At first argument one, `valueRight` is the trivial homomorphism. -/
theorem valueRight_one : valueRight A K 1 = 1 := by
  apply MonoidHom.ext
  intro y
  exact rawValue_one_left A K y

/-- The family `valueRight` is multiplicative in its first argument. -/
theorem valueRight_mul (x₁ x₂ : Kˣ) :
    valueRight A K (x₁ * x₂) = valueRight A K x₁ * valueRight A K x₂ := by
  apply MonoidHom.ext
  intro y
  exact rawValue_mul_left A K x₁ x₂ y

/-- The usual tame symbol of a discrete valuation ring, as a bimultiplicative map. -/
noncomputable def value : Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) where
  toFun := valueRight A K
  map_one' := valueRight_one A K
  map_mul' := valueRight_mul A K

/-- The tame symbol evaluates to the residue of the signed valuation-zero ratio. -/
theorem value_apply (x y : Kˣ) : value A K x y = rawValue A K x y := rfl

end DVR.TameSymbol
