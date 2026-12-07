module

public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing.Factorization

@[expose] public section

/-!
# The tame symbol of a one-dimensional Noetherian local domain

The integral determinant is extended in each variable from the nonzerodivisors of the
domain to the units of an arbitrary chosen fraction field. This compatibility API
specializes `TameSymbol.Total`; the total-fraction-ring construction is the owner.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A] [IsLocalRing A]
  [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The algebra map sends nonzerodivisors of `A` canonically to units of its fraction field
`K`. -/
noncomputable abbrev mapNonzero (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] : A⁰ →* Kˣ :=
  Total.mapNonzero A K

/-- The underlying element of `mapNonzero A K a` is the image of `a` in `K`. -/
theorem coe_mapNonzero_apply (a : A⁰) :
    (mapNonzero A K a : K) = algebraMap A K a :=
  Total.coe_mapNonzero_apply A K a

/-- The map from the nonzerodivisors of `A` to `Kˣ` exhibits the latter as their group
localization. -/
theorem mapNonzero_isLocalizationMap :
    (⊤ : Submonoid A⁰).IsLocalizationMap (mapNonzero A K) :=
  Total.mapNonzero_isLocalizationMap A K

/-- The group-localization map from the nonzerodivisors of `A` to the units of `K`. -/
noncomputable abbrev fractionUnits (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K] : (⊤ : Submonoid A⁰).LocalizationMap Kˣ :=
  Total.fractionUnits A K

/-- The monoid homomorphism underlying `fractionUnits A K` is `mapNonzero A K`. -/
theorem fractionUnits_toMonoidHom :
    (fractionUnits A K).toMonoidHom = mapNonzero A K :=
  Total.fractionUnits_toMonoidHom A K

/-- The integral determinant has value one when its second argument is one. -/
theorem integral_one_right (a : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      (a : A) 1 a.property (one_mem A⁰) hdim = 1 :=
  Total.integral_one_right A a hdim

/-- The integral determinant is multiplicative in its second argument. -/
theorem integral_mul_right (a b c : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b * c : A) a.property (b * c).property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim :=
  Total.integral_mul_right A a b c hdim

/-- The integral determinant has value one when its first argument is one. -/
theorem integral_one_left (b : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      1 (b : A) (one_mem A⁰) b.property hdim = 1 :=
  Total.integral_one_left A b hdim

/-- The integral determinant is multiplicative in its first argument. -/
theorem integral_mul_left (a b c : A⁰) (hdim : ringKrullDim A = 1) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a * b : A) (c : A) (a * b).property c.property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (b : A) (c : A) b.property c.property hdim :=
  Total.integral_mul_left A a b c hdim

/-- For an integral first argument, the integral determinant as a homomorphism in its second
argument. -/
noncomputable abbrev integralRight (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (hdim : ringKrullDim A = 1) (a : A⁰) :
    A⁰ →* (IsLocalRing.ResidueField A)ˣ :=
  Total.integralRight A hdim a

/-- Evaluating `integralRight` recovers the integral scalar-quotient determinant. -/
theorem integralRight_apply (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralRight A hdim a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  Total.integralRight_apply A hdim a b

/-- At first argument one, `integralRight` is the trivial homomorphism. -/
theorem integralRight_one (hdim : ringKrullDim A = 1) :
    integralRight A hdim 1 = 1 :=
  Total.integralRight_one A hdim

/-- The family `integralRight` is multiplicative in its integral first argument. -/
theorem integralRight_mul (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralRight A hdim (a * b) =
      integralRight A hdim a * integralRight A hdim b :=
  Total.integralRight_mul A hdim a b

/-- The scalar-quotient determinant as a bimultiplicative map on the nonzerodivisors of `A`. -/
noncomputable abbrev integralValue (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (hdim : ringKrullDim A = 1) :
    A⁰ →* (A⁰ →* (IsLocalRing.ResidueField A)ˣ) :=
  Total.integralValue A hdim

/-- Evaluating `integralValue` recovers the integral scalar-quotient determinant. -/
theorem integralValue_apply (hdim : ringKrullDim A = 1) (a b : A⁰) :
    integralValue A hdim a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  Total.integralValue_apply A hdim a b

/-- Extension of the integral determinant in the second variable to `Kˣ`. -/
noncomputable abbrev extendRight (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K] (hdim : ringKrullDim A = 1) (a : A⁰) :
    Kˣ →* (IsLocalRing.ResidueField A)ˣ :=
  Total.extendRight A K hdim a

/-- The right extension agrees with the integral determinant on nonzerodivisors. -/
theorem extendRight_mapNonzero (hdim : ringKrullDim A = 1) (a b : A⁰) :
    extendRight A K hdim a (mapNonzero A K b) =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  Total.extendRight_mapNonzero A K hdim a b

/-- At integral first argument one, the right extension is the trivial homomorphism. -/
theorem extendRight_one (hdim : ringKrullDim A = 1) :
    extendRight A K hdim 1 = 1 :=
  Total.extendRight_one A K hdim

/-- The right extensions are multiplicative in their integral first argument. -/
theorem extendRight_mul (hdim : ringKrullDim A = 1) (a b : A⁰) :
    extendRight A K hdim (a * b) =
      extendRight A K hdim a * extendRight A K hdim b :=
  Total.extendRight_mul A K hdim a b

/-- The right-extended determinant as a homomorphism in its integral first argument. -/
noncomputable abbrev integralExtension (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K] (hdim : ringKrullDim A = 1) :
    A⁰ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) :=
  Total.integralExtension A K hdim

/-- Evaluating `integralExtension` in its first argument gives `extendRight`. -/
theorem integralExtension_apply (hdim : ringKrullDim A = 1) (a : A⁰) :
    integralExtension A K hdim a = extendRight A K hdim a :=
  Total.integralExtension_apply A K hdim a

/-- The tame symbol, obtained by extending the integral determinant multiplicatively in both
variables to the units of `K`. -/
noncomputable abbrev value (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K] (hdim : ringKrullDim A = 1) :
    Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) :=
  Total.value A K hdim

/-- The tame symbol agrees with the scalar-quotient determinant on integral nonzerodivisors. -/
theorem value_mapNonzero (hdim : ringKrullDim A = 1) (a b : A⁰) :
    value A K hdim (mapNonzero A K a) (mapNonzero A K b) =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  Total.value_mapNonzero A K hdim a b

/-- A bimultiplicative map on `Kˣ` that agrees with the integral determinant on all
nonzerodivisors is the tame symbol. -/
theorem value_unique (hdim : ringKrullDim A = 1)
    (f : Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ))
    (hf : ∀ a b : A⁰,
      f (mapNonzero A K a) (mapNonzero A K b) =
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim) :
    f = value A K hdim :=
  Total.value_unique A K hdim f hf

end TameSymbol
