module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.MonoidLocalization.Maps
public import Mathlib.RingTheory.Localization.FractionRing
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Multiplicativity
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Subtraction
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Swap
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.UnitAction
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization.Independence

@[expose] public section

/-!
# Tame symbols on total fraction rings from integral factorizations

The scalar-quotient determinant on nonzerodivisors is extended in each variable along the
group localization presenting the units of a total fraction ring.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace TameSymbol.Total

/-- A unit of a commutative ring, regarded as a nonzerodivisor. -/
def unitNonzero (A : Type u) [CommRing A] : Aˣ →* A⁰ where
  toFun u := ⟨u, u.isUnit.mem_nonZeroDivisors⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The element underlying a unit regarded as a nonzerodivisor is the original unit. -/
theorem coe_unitNonzero_apply (A : Type u) [CommRing A] (u : Aˣ) :
    (unitNonzero A u : A) = u := rfl

variable (A : Type u) (K : Type v) [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]

/-- The algebra map sends each nonzerodivisor to its canonical unit in a total fraction ring. -/
noncomputable def mapNonzero : A⁰ →* Kˣ :=
  IsUnit.liftRight ((algebraMap A K).toMonoidHom.restrict A⁰) fun a ↦
    IsLocalization.map_units K a

/-- The element underlying the image of a nonzerodivisor is its image under the algebra map. -/
theorem coe_mapNonzero_apply (a : A⁰) :
    (mapNonzero A K a : K) = algebraMap A K a := by
  exact IsUnit.coe_liftRight _ _ _

/-- The canonical map from nonzerodivisors to fraction-ring units is a group localization. -/
theorem mapNonzero_isLocalizationMap :
    (⊤ : Submonoid A⁰).IsLocalizationMap (mapNonzero A K) := by
  refine ⟨fun _ ↦ Group.isUnit _, ?_, ?_⟩
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj A⁰ (z : K)
    have ha : a ∈ A⁰ := mem_nonZeroDivisors_of_injective
      (IsFractionRing.injective A K)
      (hab ▸ mul_mem z.isUnit.mem_nonZeroDivisors
        (IsLocalization.map_units K b).mem_nonZeroDivisors)
    refine ⟨(⟨a, ha⟩, ⟨b, trivial⟩), ?_⟩
    apply Units.ext
    simpa only [Units.val_mul, coe_mapNonzero_apply] using hab
  · intro x y h
    have hxy : x = y := Subtype.ext (IsFractionRing.injective A K (by
      simpa only [coe_mapNonzero_apply] using congrArg Units.val h))
    exact ⟨1, by simp [hxy]⟩

/-- The units of a total fraction ring as the group localization of the nonzerodivisors. -/
noncomputable def fractionUnits : (⊤ : Submonoid A⁰).LocalizationMap Kˣ where
  __ := mapNonzero A K
  isLocalizationMap := mapNonzero_isLocalizationMap A K

/-- The monoid homomorphism underlying the fraction-unit localization is the canonical map. -/
theorem fractionUnits_toMonoidHom :
    (fractionUnits A K).toMonoidHom = mapNonzero A K := rfl

/-- The integral scalar-quotient determinant is one when its second argument is one. -/
theorem integral_one_right (a : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      (a : A) 1 a.property (one_mem A⁰) hdim = 1 := by
  let d := CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
    (a : A) 1 a.property (one_mem A⁰) hdim
  have h : d = d * d := by
    simpa only [d, one_mul,
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant,
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant] using
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_mul_right
      A (a : A) 1 1
      (isRegular_iff_mem_nonZeroDivisors.mpr a.property).left.isSMulRegular
      (IsSMulRegular.one A) (IsSMulRegular.one A)
      (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)
  exact (mul_left_cancel (show d * 1 = d * d by simpa using h)).symm

/-- The integral scalar-quotient determinant is multiplicative in its second argument. -/
theorem integral_mul_right (a b c : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b * c : A) a.property (b * c).property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim := by
  exact CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_mul_right
    A (a : A) (b : A) (c : A)
    (isRegular_iff_mem_nonZeroDivisors.mpr a.property).left.isSMulRegular
    (isRegular_iff_mem_nonZeroDivisors.mpr b.property).left.isSMulRegular
    (isRegular_iff_mem_nonZeroDivisors.mpr c.property).left.isSMulRegular
    (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)

/-- The integral scalar-quotient determinant is one when its first argument is one. -/
theorem integral_one_left (b : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      1 (b : A) (one_mem A⁰) b.property hdim = 1 := by
  simpa using
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant_unit_left
      (1 : Aˣ) (b : A) b.property hdim

/-- The integral scalar-quotient determinant is multiplicative in its first argument. -/
theorem integral_mul_left (a b c : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a * b : A) (c : A) (a * b).property c.property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (b : A) (c : A) b.property c.property hdim := by
  let d (x y : A⁰) := CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
    (x : A) (y : A) x.property y.property hdim
  have hs (x y : A⁰) : d x y = (d y x)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    exact CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_mul_swap
      A (x : A) (y : A)
      (isRegular_iff_mem_nonZeroDivisors.mpr x.property).left.isSMulRegular
      (isRegular_iff_mem_nonZeroDivisors.mpr y.property).left.isSMulRegular
      (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)
  change d (a * b) c = d a c * d b c
  rw [hs (a * b) c, show d c (a * b) = d c a * d c b from
    integral_mul_right A c a b hdim, hs a c, hs b c]
  exact mul_inv_rev (d c a) (d c b) |>.trans (mul_comm _ _)

/-- With an integral first argument fixed, the scalar-quotient determinant is a homomorphism
in the second nonzerodivisor. -/
noncomputable def integralRight (hdim : ringKrullDim A = 1) (a : A⁰) :
    A⁰ →* (IsLocalRing.ResidueField A)ˣ where
  toFun b := CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
    (a : A) (b : A) a.property b.property hdim
  map_one' := integral_one_right A a hdim
  map_mul' b c := integral_mul_right A a b c hdim

/-- Evaluating the integral right homomorphism gives the scalar-quotient determinant. -/
theorem integralRight_apply (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralRight A hdim a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim := rfl

/-- At first argument one, the integral right homomorphism is trivial. -/
theorem integralRight_one (hdim : ringKrullDim A = 1) :
    integralRight A hdim 1 = 1 := by
  apply MonoidHom.ext
  intro b
  exact integral_one_left A b hdim

/-- Integral right homomorphisms multiply with their first arguments. -/
theorem integralRight_mul (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralRight A hdim (a * b) = integralRight A hdim a * integralRight A hdim b := by
  apply MonoidHom.ext
  intro c
  exact integral_mul_left A a b c hdim

/-- The scalar-quotient determinant as a bimultiplicative map on nonzerodivisors. -/
noncomputable def integralValue (hdim : ringKrullDim A = 1) :
    A⁰ →* (A⁰ →* (IsLocalRing.ResidueField A)ˣ) where
  toFun := integralRight A hdim
  map_one' := integralRight_one A hdim
  map_mul' := integralRight_mul A hdim

/-- Evaluating the integral tame symbol gives the scalar-quotient determinant. -/
theorem integralValue_apply (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralValue A hdim a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim := rfl

/-- The integral tame symbol is multiplicative in its first argument. -/
theorem integralValue_mul_left (hdim : ringKrullDim A = 1) (a b c : A⁰) :
    integralValue A hdim (a * b) c =
      integralValue A hdim a c * integralValue A hdim b c := by
  exact congrArg (fun f ↦ f c) (map_mul (integralValue A hdim) a b)

/-- The integral tame symbol is multiplicative in its second argument. -/
theorem integralValue_mul_right (hdim : ringKrullDim A = 1) (a b c : A⁰) :
    integralValue A hdim a (b * c) =
      integralValue A hdim a b * integralValue A hdim a c := by
  exact map_mul (integralValue A hdim a) b c

/-- On the diagonal, the integral tame symbol is the parity sign of the principal quotient
length. -/
theorem integralValue_same (hdim : ringKrullDim A = 1) (a : A⁰) :
    integralValue A hdim a a =
      (-1 : (IsLocalRing.ResidueField A)ˣ) ^
        (Module.length A (QuotSMulTop (a : A) A)).toNat := by
  exact CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_same
    A (a : A) (isRegular_iff_mem_nonZeroDivisors.mpr a.property).left.isSMulRegular
    (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)

/-- With a unit in the first argument, the integral tame symbol is its residue raised to the
order of the second argument. -/
theorem integralValue_unit (hdim : ringKrullDim A = 1) (u : Aˣ) (b : A⁰) :
    integralValue A hdim (unitNonzero A u) b =
      Units.map (IsLocalRing.residue A).toMonoidHom u ^ (Ring.ord A (b : A)).toNat := by
  exact CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant_unit_left
    u (b : A) b.property hdim

/-- For nonzerodivisors `a`, `b`, and `c = b - a`, the integral tame symbols satisfy the
subtraction cross-product identity. -/
theorem integralValue_sub (hdim : ringKrullDim A = 1) (a b c : A⁰)
    (hc : (c : A) = (b : A) - (a : A)) :
    integralValue A hdim a c * integralValue A hdim b b =
      integralValue A hdim b c * integralValue A hdim a b := by
  have hreg : IsSMulRegular A ((b : A) - (a : A)) := hc ▸
    (isRegular_iff_mem_nonZeroDivisors.mpr c.property).left.isSMulRegular
  simpa only [integralValue_apply, hc,
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant,
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant] using
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_sub_mul_same
      A (a : A) (b : A)
      (isRegular_iff_mem_nonZeroDivisors.mpr a.property).left.isSMulRegular
      (isRegular_iff_mem_nonZeroDivisors.mpr b.property).left.isSMulRegular hreg
      (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)

/-- Extension of the integral tame symbol in its second variable to fraction-ring units. -/
noncomputable def extendRight (hdim : ringKrullDim A = 1) (a : A⁰) :
    Kˣ →* (IsLocalRing.ResidueField A)ˣ :=
  (fractionUnits A K).lift fun b : (⊤ : Submonoid A⁰) ↦
    Group.isUnit (integralValue A hdim a b)

/-- The right extension agrees with the integral tame symbol on nonzerodivisors. -/
theorem extendRight_mapNonzero (hdim : ringKrullDim A = 1) (a b : A⁰) :
    extendRight A K hdim a (mapNonzero A K b) = integralValue A hdim a b := by
  exact (fractionUnits A K).lift_eq _ b

/-- At integral first argument one, the right extension is trivial. -/
theorem extendRight_one (hdim : ringKrullDim A = 1) :
    extendRight A K hdim 1 = 1 := by
  apply (fractionUnits A K).lift_unique
  intro b
  exact (congrArg (fun f ↦ f b) (map_one (integralValue A hdim))).symm

/-- Right extensions multiply with their integral first arguments. -/
theorem extendRight_mul (hdim : ringKrullDim A = 1) (a b : A⁰) :
    extendRight A K hdim (a * b) = extendRight A K hdim a * extendRight A K hdim b := by
  apply (fractionUnits A K).lift_unique
  intro c
  change extendRight A K hdim a (mapNonzero A K c) *
    extendRight A K hdim b (mapNonzero A K c) = _
  rw [extendRight_mapNonzero, extendRight_mapNonzero, integralValue_mul_left]

/-- The right-extended determinant as a homomorphism in its integral first argument. -/
noncomputable def integralExtension (hdim : ringKrullDim A = 1) :
    A⁰ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) where
  toFun := extendRight A K hdim
  map_one' := extendRight_one A K hdim
  map_mul' := extendRight_mul A K hdim

/-- Evaluating the integral extension in its first argument gives the right extension. -/
theorem integralExtension_apply (hdim : ringKrullDim A = 1) (a : A⁰) :
    integralExtension A K hdim a = extendRight A K hdim a := rfl

/-- The tame symbol, obtained by extending the integral determinant multiplicatively in both
variables to the units of a total fraction ring. -/
noncomputable def value (hdim : ringKrullDim A = 1) :
    Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) :=
  (fractionUnits A K).lift fun a : (⊤ : Submonoid A⁰) ↦
    Group.isUnit (integralExtension A K hdim a)

/-- The total tame symbol agrees with the integral tame symbol on nonzerodivisors. -/
theorem value_mapNonzero (hdim : ringKrullDim A = 1) (a b : A⁰) :
    value A K hdim (mapNonzero A K a) (mapNonzero A K b) =
      integralValue A hdim a b := by
  have h : value A K hdim (mapNonzero A K a) = integralExtension A K hdim a :=
    (fractionUnits A K).lift_eq _ a
  rw [h]
  exact extendRight_mapNonzero A K hdim a b

/-- The value on two fractions is the alternating product of the four integral values of
their numerators and denominators. -/
theorem value_fraction (hdim : ringKrullDim A = 1) (x y : Kˣ)
    (a₁ a₂ b₁ b₂ : A⁰)
    (hx : x * mapNonzero A K a₂ = mapNonzero A K a₁)
    (hy : y * mapNonzero A K b₂ = mapNonzero A K b₁) :
    value A K hdim x y =
      integralValue A hdim a₁ b₁ * (integralValue A hdim a₁ b₂)⁻¹ *
        (integralValue A hdim a₂ b₁)⁻¹ * integralValue A hdim a₂ b₂ := by
  have hx' : x = mapNonzero A K a₁ * (mapNonzero A K a₂)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr hx
  have hy' : y = mapNonzero A K b₁ * (mapNonzero A K b₂)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr hy
  rw [hx', hy']
  simp only [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
    value_mapNonzero, mul_inv_rev, inv_inv]
  ac_rfl

/-- A bimultiplicative map agreeing with the integral scalar-quotient determinant is the
total tame symbol. -/
theorem value_unique (hdim : ringKrullDim A = 1)
    (f : Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ))
    (hf : ∀ a b : A⁰,
      f (mapNonzero A K a) (mapNonzero A K b) =
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim) :
    f = value A K hdim := by
  apply ((fractionUnits A K).lift_unique (fun a ↦
    Group.isUnit (integralExtension A K hdim a)) ?_).symm
  intro a
  apply ((fractionUnits A K).lift_unique (fun b ↦
    Group.isUnit (integralValue A hdim a b)) ?_).symm
  intro b
  exact hf a b

end TameSymbol.Total
