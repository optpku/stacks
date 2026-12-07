module

public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant
public import ReasLib.RingTheory.LocalRing.TameSymbol.DiscreteValuationRing.Formula

@[expose] public section

/-!
# Determinant construction of the tame symbol of a discrete valuation ring

The determinant construction is the DVR specialization of the total-fraction-ring
construction.  The signed valuation formula remains the DVR-specific comparison theorem.
-/

noncomputable section

open scoped nonZeroDivisors Pointwise

universe u v

namespace DVR.TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]

local notation "hdim" => IsDiscreteValuationRing.ringKrullDim_eq_one A

private theorem mapNonzero_eq_total :
    mapNonzero A K = TameSymbol.Total.mapNonzero A K := by
  apply MonoidHom.ext
  intro a
  apply Units.ext
  exact (coe_mapNonzero_apply A K a).trans
    (TameSymbol.Total.coe_mapNonzero_apply A K a).symm

/-- The DVR algebra map is a group localization at the nonzerodivisors. -/
theorem mapNonzero_isLocalizationMap :
    (⊤ : Submonoid A⁰).IsLocalizationMap (mapNonzero A K) := by
  rw [mapNonzero_eq_total]
  exact TameSymbol.Total.mapNonzero_isLocalizationMap A K

noncomputable abbrev fractionUnits : (⊤ : Submonoid A⁰).LocalizationMap Kˣ :=
  TameSymbol.Total.fractionUnits A K

theorem fractionUnits_toMonoidHom :
    (fractionUnits A K).toMonoidHom = mapNonzero A K := rfl

theorem integral_one_right (a : A⁰) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      (a : A) 1 a.property (one_mem A⁰) hdim = 1 :=
  TameSymbol.Total.integral_one_right A a hdim

theorem integral_mul_right (a b c : A⁰) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b * c : A) a.property (b * c).property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim :=
  TameSymbol.Total.integral_mul_right A a b c hdim

theorem integral_one_left (b : A⁰) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
      1 (b : A) (one_mem A⁰) b.property hdim = 1 :=
  TameSymbol.Total.integral_one_left A b hdim

theorem integral_mul_left (a b c : A⁰) :
    CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a * b : A) (c : A) (a * b).property c.property hdim =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (c : A) a.property c.property hdim *
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (b : A) (c : A) b.property c.property hdim :=
  TameSymbol.Total.integral_mul_left A a b c hdim

noncomputable abbrev integralRight (a : A⁰) : A⁰ →* (IsLocalRing.ResidueField A)ˣ :=
  TameSymbol.Total.integralRight A hdim a

theorem integralRight_apply (a b : A⁰) :
    integralRight A a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  TameSymbol.Total.integralRight_apply A hdim a b

theorem integralRight_one : integralRight A 1 = 1 :=
  TameSymbol.Total.integralRight_one A hdim

theorem integralRight_mul (a b : A⁰) :
    integralRight A (a * b) = integralRight A a * integralRight A b :=
  TameSymbol.Total.integralRight_mul A hdim a b

noncomputable abbrev integralValue :
    A⁰ →* (A⁰ →* (IsLocalRing.ResidueField A)ˣ) :=
  TameSymbol.Total.integralValue A hdim

theorem integralValue_apply (a b : A⁰) :
    integralValue A a b =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim :=
  TameSymbol.Total.integralValue_apply A hdim a b

noncomputable abbrev extendRight (a : A⁰) : Kˣ →* (IsLocalRing.ResidueField A)ˣ :=
  TameSymbol.Total.extendRight A K hdim a

theorem extendRight_mapNonzero (a b : A⁰) :
    extendRight A K a (mapNonzero A K b) = integralValue A a b := by
  rw [mapNonzero_eq_total]
  exact TameSymbol.Total.extendRight_mapNonzero A K hdim a b

theorem extendRight_one : extendRight A K 1 = 1 :=
  TameSymbol.Total.extendRight_one A K hdim

theorem extendRight_mul (a b : A⁰) :
    extendRight A K (a * b) = extendRight A K a * extendRight A K b :=
  TameSymbol.Total.extendRight_mul A K hdim a b

noncomputable abbrev integralExtension :
    A⁰ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) :=
  TameSymbol.Total.integralExtension A K hdim

theorem integralExtension_apply (a : A⁰) :
    integralExtension A K a = extendRight A K a :=
  TameSymbol.Total.integralExtension_apply A K hdim a

noncomputable abbrev determinantValue :
    Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ) :=
  TameSymbol.Total.value A K hdim

theorem determinantValue_mapNonzero (a b : A⁰) :
    determinantValue A K (mapNonzero A K a) (mapNonzero A K b) =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim := by
  rw [mapNonzero_eq_total]
  exact TameSymbol.Total.value_mapNonzero A K hdim a b

theorem determinantValue_unique
    (f : Kˣ →* (Kˣ →* (IsLocalRing.ResidueField A)ˣ))
    (hf : ∀ a b : A⁰,
      f (mapNonzero A K a) (mapNonzero A K b) =
        CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
          (a : A) (b : A) a.property b.property hdim) :
    f = determinantValue A K := by
  apply TameSymbol.Total.value_unique A K hdim f
  intro a b
  rw [mapNonzero_eq_total] at hf
  exact hf a b

/-- On an integral element written using a uniformizer, the fraction-field order
is the exponent of the uniformizer. -/
theorem ord_mapNonzero_unit_mul_pow (t : A) (ht : Irreducible t)
    (u : Aˣ) (n : ℕ) (a : A⁰) (ha : (a : A) = (u : A) * t ^ n) :
    ord A K (mapNonzero A K a) = (n : ℤ) := by
  unfold ord
  change -WithZero.log (((IsDiscreteValuationRing.maximalIdeal A).valuation K)
    (algebraMap A K (a : A))) = _
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDiscreteValuationRing.intValuation_maximalIdeal,
    IsDiscreteValuationRing.addVal_def (a : A) u ht n ha]
  simp
  rfl

/-- Reduction of a valuation-subring unit which comes from an original ring unit. -/
theorem residueUnit_of_unit (z :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup)
    (u : Aˣ) (hu : (z : Kˣ) = Units.map (algebraMap A K).toMonoidHom u) :
    residueUnit A K z = Units.map (IsLocalRing.residue A).toMonoidHom u := by
  let V := ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
  let e := valuationSubringEquiv A K
  have hz : V.unitGroupMulEquiv z = Units.map e.toMonoidHom u := by
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun w : Kˣ ↦ (w : K)) hu
  change Units.map (IsLocalRing.ResidueField.mapEquiv e).symm.toMonoidHom
    (Units.map (IsLocalRing.residue V).toMonoidHom (V.unitGroupMulEquiv z)) = _
  rw [hz]
  apply Units.ext
  change (IsLocalRing.ResidueField.mapEquiv e).symm
    (IsLocalRing.residue V (e (u : A))) = IsLocalRing.residue A (u : A)
  letI : IsLocalHom e.toRingHom :=
    isLocalHom_of_leftInverse e.symm.toRingHom e.symm_apply_apply
  have hr := IsLocalRing.ResidueField.map_residue e.toRingHom (u : A)
  change (IsLocalRing.ResidueField.mapEquiv e) (IsLocalRing.residue A (u : A)) =
    IsLocalRing.residue V (e (u : A)) at hr
  rw [← hr]
  exact (IsLocalRing.ResidueField.mapEquiv e).symm_apply_apply _

set_option maxHeartbeats 800000 in
theorem value_mapNonzero (a b : A⁰) :
    value A K (mapNonzero A K a) (mapNonzero A K b) =
      CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientSelfDeterminant
        (a : A) (b : A) a.property b.property hdim := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨m, u, ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero a.property) ht
  obtain ⟨n, v, hb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero b.property) ht
  let t' : A⁰ := ⟨t, mem_nonZeroDivisors_iff_ne_zero.mpr ht.ne_zero⟩
  let R : Aˣ →* (IsLocalRing.ResidueField A)ˣ :=
    Units.map (IsLocalRing.residue A).toMonoidHom
  have ha' : a = TameSymbol.Total.unitNonzero A u * t' ^ m := Subtype.ext ha
  have hb' : b = TameSymbol.Total.unitNonzero A v * t' ^ n := Subtype.ext hb
  have hut (w : Aˣ) : integralValue A (TameSymbol.Total.unitNonzero A w) t' = R w := by
    simpa [integralValue, R, t', Ring.ord_of_irreducible ht] using
      TameSymbol.Total.integralValue_unit A hdim w t'
  have huv : integralValue A (TameSymbol.Total.unitNonzero A u)
      (TameSymbol.Total.unitNonzero A v) = 1 := by
    have h := TameSymbol.Total.integralValue_unit A hdim u (TameSymbol.Total.unitNonzero A v)
    change integralValue A (TameSymbol.Total.unitNonzero A u)
      (TameSymbol.Total.unitNonzero A v) = R u ^ (Ring.ord A (v : A)).toNat at h
    simpa only [Ring.ord_of_isUnit v.isUnit, ENat.toNat_zero, pow_zero] using h
  have htv : integralValue A t' (TameSymbol.Total.unitNonzero A v) = (R v)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← hut v]
    exact CategoryTheory.TwoPeriodicEndomorphism.scalarQuotientDeterminant_mul_swap
      A t (v : A)
      (isRegular_iff_mem_nonZeroDivisors.mpr t'.property).left.isSMulRegular
      (isRegular_iff_mem_nonZeroDivisors.mpr v.isUnit.mem_nonZeroDivisors).left.isSMulRegular
      (by simpa only [Module.supportDim_self_eq_ringKrullDim] using hdim)
  have hspan : t • (⊤ : Submodule A A) = Ideal.span {t} := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, smul_eq_mul, dvd_def]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  have htt : integralValue A t' t' = (-1 : (IsLocalRing.ResidueField A)ˣ) := by
    rw [integralValue, TameSymbol.Total.integralValue_same]
    change (-1 : (IsLocalRing.ResidueField A)ˣ) ^
      (Module.length A (A ⧸ t • (⊤ : Submodule A A))).toNat = _
    rw [hspan]
    change (-1 : (IsLocalRing.ResidueField A)ˣ) ^ (Ring.ord A t).toNat = _
    simp [Ring.ord_of_irreducible ht]
  have hd : integralValue A a b = R ((-1 : Aˣ) ^ (m * n) * u ^ n / v ^ m) := by
    have hR : R (-1) = -1 := by
      apply Units.ext
      change (IsLocalRing.residue A) (-1) = -1
      simp only [map_neg, map_one]
    rw [ha', hb']
    simp only [map_mul, map_pow, map_div, MonoidHom.mul_apply, MonoidHom.pow_apply]
    rw [huv, hut u, htv, htt, hR]
    simp only [one_pow, one_mul, mul_pow, inv_pow, div_eq_mul_inv, ← pow_mul,
      Nat.mul_comm n m]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have ho_a := ord_mapNonzero_unit_mul_pow A K t ht u m a ha
  have ho_b := ord_mapNonzero_unit_mul_pow A K t ht v n b hb
  have hs : signedRatio A K (mapNonzero A K a) (mapNonzero A K b) =
      Units.map (algebraMap A K).toMonoidHom
        ((-1 : Aˣ) ^ (m * n) * u ^ n / v ^ m) := by
    unfold signedRatio
    rw [ho_a, ho_b, ← Nat.cast_mul]
    have hneg : Units.map (algebraMap A K).toMonoidHom (-1) = -1 := by
      apply Units.ext
      change (algebraMap A K) (-1) = -1
      simp only [map_neg, map_one]
    simp only [zpow_natCast, map_mul, map_div, map_pow, hneg]
    have hau : mapNonzero A K (TameSymbol.Total.unitNonzero A u) =
        Units.map (algebraMap A K).toMonoidHom u := by apply Units.ext; rfl
    have hbv : mapNonzero A K (TameSymbol.Total.unitNonzero A v) =
        Units.map (algebraMap A K).toMonoidHom v := by apply Units.ext; rfl
    rw [ha', hb', map_mul, map_mul, map_pow, map_pow, hau, hbv]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm n m]
    rw [mul_div_assoc, mul_div_mul_comm]
    simp only [div_self', mul_one, mul_div_assoc]
  rw [← integralValue_apply, hd]
  exact residueUnit_of_unit A K _ _ hs

theorem determinant_eq_value (x y : Kˣ) :
    determinantValue A K x y = value A K x y := by
  have h := determinantValue_unique A K (value A K) (value_mapNonzero A K)
  exact (congrArg (fun f ↦ f x y) h).symm

end DVR.TameSymbol
