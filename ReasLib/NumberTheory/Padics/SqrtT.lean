module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.LocalRing.Integral
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.Polynomial.Local

/-!
# A mixed-characteristic quadratic extension with inseparable residue field

Adjoining a square root of `t` to `ℤ_[2][t]_{(2)}` gives a quadratic Galois
extension whose wild inertia does not act trivially modulo the square of the
maximal ideal. The sign automorphism displaces the root by twice that root.
-/

@[expose] public section

noncomputable section

open Polynomial Ideal

namespace PadicInt.SqrtT

/-- The discrete valuation ring `A = ℤ_[2][t]_{(2)}`. -/
abbrev base : Type := Polynomial.Local.atMaximal ℤ_[2]

/-- `base` is an integral domain. -/
instance instIsDomain_base : IsDomain base := inferInstanceAs
  (IsDomain (Localization.AtPrime (Polynomial.Local.maximalIdealExtension ℤ_[2])))

/-- The canonical localization embedding preserves characteristic zero. -/
theorem charZero_base : CharZero base :=
  charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (Polynomial ℤ_[2]) base)

/-- The uniformizer of the polynomial localization is still `2`. -/
theorem maximalIdeal_base_eq_span_two :
    IsLocalRing.maximalIdeal base = Ideal.span {(2 : base)} := by
  calc
    IsLocalRing.maximalIdeal base =
        Ideal.map (algebraMap (Polynomial ℤ_[2]) base)
          (Polynomial.Local.maximalIdealExtension ℤ_[2]) :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    _ = Ideal.span {(2 : base)} := by
      simp [Polynomial.Local.maximalIdealExtension, PadicInt.maximalIdeal_eq_span_p,
        Ideal.map_span, map_ofNat]

/-- `base` is a discrete valuation ring. -/
instance instIsDiscreteValuationRing_base : IsDiscreteValuationRing base := by
  letI := charZero_base
  have hprincipal : (IsLocalRing.maximalIdeal base).IsPrincipal := by
    rw [maximalIdeal_base_eq_span_two]
    infer_instance
  letI : IsPrincipalIdealRing base :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain base).out 4 0).mp hprincipal
  refine { not_a_field' := ?_ }
  intro h
  have hmem : (2 : base) ∈ IsLocalRing.maximalIdeal base := by
    rw [maximalIdeal_base_eq_span_two]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (two_ne_zero : (2 : base) ≠ 0) (Ideal.mem_bot.mp (h ▸ hmem))

/-- The residue field of `A` has characteristic `2`. -/
instance instCharP_residue_base : CharP (IsLocalRing.ResidueField base) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  have hmem : (2 : base) ∈ IsLocalRing.maximalIdeal base := by
    rw [maximalIdeal_base_eq_span_two]
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_ofNat, Nat.cast_ofNat] using
    (IsLocalRing.residue_eq_zero_iff (2 : base)).mpr hmem

/-- The image of the indeterminate `t` in `A`. -/
def indet : base := algebraMap (Polynomial ℤ_[2]) base X

/-- The monic polynomial `X ^ 2 - t` over `A`. -/
def polynomial : Polynomial base := X ^ 2 - C indet

/-- The quadratic quotient ring `B = A[x] / (x ^ 2 - t)`. -/
abbrev rootRing : Type := AdjoinRoot polynomial

/-- The distinguished root `x` in `B`. -/
def root : rootRing := AdjoinRoot.root polynomial

/-- The distinguished root squares to `t`. -/
theorem root_sq : root ^ 2 = algebraMap base rootRing indet := by
  have h := AdjoinRoot.eval₂_root polynomial
  change polynomial.eval₂ (algebraMap base rootRing) root = 0 at h
  simpa only [polynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h

/-- The fraction field `K = Frac(A)`. -/
abbrev baseField : Type := FractionRing base

/-- The polynomial `X ^ 2 - t` after base change to `K`. -/
def fractionPolynomial : Polynomial baseField :=
  polynomial.map (algebraMap base baseField)

/-- `X ^ 2 - t` is irreducible over `K`. -/
instance instIrreducible_fractionPolynomial : Fact (Irreducible fractionPolynomial) := by
  let q : Polynomial (Polynomial ℤ_[2]) := X ^ 2 - C X
  have hq : Irreducible q := by
    apply (MulEquiv.irreducible_iff (Polynomial.Bivariate.swap (R := ℤ_[2]))).mp
    have hlin := Polynomial.irreducible_X_sub_C ((X : Polynomial ℤ_[2]) ^ 2)
    have hneg := (Associated.refl (X - C ((X : Polynomial ℤ_[2]) ^ 2))).neg_right.irreducible hlin
    simpa only [q, map_sub, map_pow, Polynomial.Bivariate.swap_Y,
      Polynomial.Bivariate.swap_X, neg_sub] using hneg
  have hm : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  let F := FractionRing (Polynomial ℤ_[2])
  have hqF : Irreducible (q.map (algebraMap (Polynomial ℤ_[2]) F)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hq
  let e : baseField ≃ₐ[base] F := IsLocalization.algEquiv (nonZeroDivisors base) baseField F
  have hmap : fractionPolynomial.map e.toRingHom =
      q.map (algebraMap (Polynomial ℤ_[2]) F) := by
    simp only [fractionPolynomial, polynomial, q, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    change X ^ 2 - C (e (algebraMap base baseField indet)) =
      X ^ 2 - C (algebraMap (Polynomial ℤ_[2]) F X)
    rw [e.commutes, indet, ← IsScalarTower.algebraMap_apply (Polynomial ℤ_[2]) base F]
  refine ⟨(MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mp ?_⟩
  change Irreducible (fractionPolynomial.map e.toRingHom)
  exact hmap.symm ▸ hqF

/-- The quadratic extension `L = K(x)` with `x ^ 2 = t`. -/
abbrev rootExtension : Type := AdjoinRoot fractionPolynomial

/-- The distinguished root of `X ^ 2 - t` in `L`. -/
def gen : rootExtension := AdjoinRoot.root fractionPolynomial

/-- The distinguished generator of `L` squares to `t`. -/
theorem gen_sq : gen ^ 2 = algebraMap base rootExtension indet := by
  have h := AdjoinRoot.eval₂_root fractionPolynomial
  change fractionPolynomial.eval₂ (algebraMap baseField rootExtension) gen = 0 at h
  simpa only [fractionPolynomial, polynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    ← IsScalarTower.algebraMap_apply base baseField rootExtension, sub_eq_zero] using h

/-- The quadratic `L / K` is finite-dimensional. -/
instance instFiniteDimensional : FiniteDimensional baseField rootExtension := by
  apply Polynomial.Monic.finite_adjoinRoot
  exact (Polynomial.monic_X_pow_sub_C indet (by decide : (2 : ℕ) ≠ 0)).map _

/-- The quadratic `L / K` is Galois. -/
instance instIsGalois : IsGalois baseField rootExtension := by
  letI := charZero_base
  have hm : fractionPolynomial.Monic :=
    (Polynomial.monic_X_pow_sub_C indet (by decide : (2 : ℕ) ≠ 0)).map _
  have hdim : Module.finrank baseField rootExtension = fractionPolynomial.natDegree :=
    (AdjoinRoot.powerBasis' hm).finrank
  have hdeg : fractionPolynomial.natDegree = 2 := by
    simp [fractionPolynomial, polynomial]
  letI : Algebra.IsQuadraticExtension baseField rootExtension := ⟨hdim.trans hdeg⟩
  infer_instance

/-- Evaluation of `X ^ 2 - t` at `-x` vanishes in `L`. -/
theorem eval_neg_gen :
    fractionPolynomial.eval₂ (Algebra.ofId baseField rootExtension) (-gen) = 0 := by
  change fractionPolynomial.eval₂ (algebraMap baseField rootExtension) (-gen) = 0
  simp only [fractionPolynomial, polynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq, gen_sq,
    ← IsScalarTower.algebraMap_apply base baseField rootExtension]
  exact sub_self _

/-- The `K`-algebra map `L → L` sending the distinguished root to its negative. -/
def galHom : rootExtension →ₐ[baseField] rootExtension :=
  AdjoinRoot.liftAlgHom fractionPolynomial (Algebra.ofId baseField rootExtension) (-gen)
    eval_neg_gen

/-- The involution `galHom` is its own inverse. -/
theorem galHom_comp_self :
    galHom.comp galHom = AlgHom.id baseField rootExtension := by
  apply AdjoinRoot.algHom_ext
  simp [galHom, gen]

/-- The Galois automorphism `σ` sending `x` to `-x`. -/
def gal : Gal(rootExtension/baseField) :=
  AlgEquiv.ofAlgHom galHom galHom galHom_comp_self galHom_comp_self

/-- `galHom` sends the distinguished root to its negative. -/
theorem galHom_gen : galHom gen = -gen := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The Galois automorphism sends the distinguished root to its negative. -/
theorem gal_gen : gal gen = -gen := galHom_gen

/-- The displacement of the distinguished root under the sign automorphism is `-2 * x`. -/
theorem gal_gen_eq_sub : gal gen = gen - 2 * gen := by
  rw [gal_gen, two_mul, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- The canonical `A`-algebra map from the quadratic quotient ring to `L`. -/
def rootRingMap : rootRing →ₐ[base] rootExtension :=
  AdjoinRoot.mapAlgHom (Algebra.ofId base baseField) polynomial fractionPolynomial dvd_rfl

/-- The canonical `B`-algebra structure on `L` induced by `rootRingMap`. -/
instance instAlgebra_rootRing_rootExtension : Algebra rootRing rootExtension :=
  rootRingMap.toRingHom.toAlgebra

/-- The scalar tower `A → B → L`. -/
instance instIsScalarTower_base_rootRing_rootExtension :
    IsScalarTower base rootRing rootExtension :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (rootRingMap.commutes r).symm

/-- The algebra map `B → L` sends the distinguished root of `B` to the generator of `L`. -/
theorem algebraMap_root : algebraMap rootRing rootExtension root = gen := by
  change rootRingMap root = gen
  simp only [rootRingMap, AdjoinRoot.coe_mapAlgHom, root, gen, AdjoinRoot.map_root]

/-- Base change of a polynomial representative commutes with the comparison to `L`. -/
theorem rootRingMap_mk (p : Polynomial base) :
    rootRingMap (AdjoinRoot.mk polynomial p) =
      AdjoinRoot.mk fractionPolynomial (p.map (algebraMap base baseField)) := by
  have h : rootRingMap.toRingHom.comp (AdjoinRoot.mk polynomial) =
      (AdjoinRoot.mk fractionPolynomial).comp
        (Polynomial.mapRingHom (algebraMap base baseField)) := by
    ext <;> simp [rootRingMap, AdjoinRoot.mapAlgHom, AdjoinRoot.map,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  exact DFunLike.congr_fun h p

/-- The monic quotient embeds into its fraction-field base change. -/
theorem rootRingMap_injective : Function.Injective rootRingMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rootRingMap_mk, AdjoinRoot.mk_eq_zero] at hx
  apply AdjoinRoot.mk_eq_zero.mpr
  exact (Polynomial.map_dvd_map (algebraMap base baseField)
    (IsFractionRing.injective base baseField)
    (Polynomial.monic_X_pow_sub_C indet (by decide))).mp hx

/-- The distinguished generator of `L` is integral over `A`. -/
theorem isIntegral_gen : IsIntegral base gen := by
  refine ⟨polynomial, Polynomial.monic_X_pow_sub_C indet (by decide), ?_⟩
  simp [polynomial, gen_sq]

/-- The distinguished generator of `L` as an element of the integral closure of `A`. -/
def genIntegral : integralClosure base rootExtension := ⟨gen, isIntegral_gen⟩

/-- `genIntegral` is the distinguished generator of `L`. -/
theorem genIntegral_coe : (genIntegral : rootExtension) = gen := rfl

/-- The defining polynomial vanishes at the integral-closure generator. -/
theorem eval_genIntegral :
    polynomial.eval₂ (Algebra.ofId base (integralClosure base rootExtension)) genIntegral = 0 := by
  apply (show Function.Injective
    (fun z : integralClosure base rootExtension ↦ (z : rootExtension)) from Subtype.val_injective)
  simp [polynomial, genIntegral_coe, gen_sq]

/-- Evaluation at the integral generator maps the quadratic quotient to the integral closure. -/
def rootRingToIntegralClosure : rootRing →ₐ[base] integralClosure base rootExtension :=
  AdjoinRoot.liftAlgHom polynomial (Algebra.ofId base (integralClosure base rootExtension))
    genIntegral eval_genIntegral

/-- The comparison map sends the distinguished quotient root to the integral generator. -/
theorem rootRingToIntegralClosure_root :
    rootRingToIntegralClosure root = genIntegral := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The reduction of `X ^ 2 - t` is irreducible over the residue field of `A`. -/
theorem irreducible_residuePolynomial : Irreducible (polynomial.map (IsLocalRing.residue base)) := by
  let I := IsLocalRing.maximalIdeal ℤ_[2]
  let J := Polynomial.Local.maximalIdealExtension ℤ_[2]
  letI : J.LiesOver I := ⟨by
    ext x
    change x ∈ I ↔ Polynomial.C x ∈ Ideal.map Polynomial.C I
    simp only [Ideal.mem_map_C_iff, Polynomial.coeff_C]
    constructor
    · intro hx n
      split_ifs <;> simp_all
    · intro hx
      simpa using hx 0⟩
  letI : Algebra (Localization.AtPrime I) (Localization.AtPrime J) :=
    Localization.AtPrime.algebraOfLiesOver I J
  letI : Localization.AtPrime.IsLiesOverAlgebra I J := ⟨rfl⟩
  let e : IsLocalRing.ResidueField base ≃+* RatFunc I.ResidueField :=
    (Polynomial.residueFieldMapCAlgEquiv I J rfl).toRingEquiv
  let q : Polynomial (Polynomial I.ResidueField) := X ^ 2 - C X
  have hq : Irreducible q := by
    apply (MulEquiv.irreducible_iff (Polynomial.Bivariate.swap (R := I.ResidueField))).mp
    have hlin := Polynomial.irreducible_X_sub_C ((X : Polynomial I.ResidueField) ^ 2)
    have hneg := (Associated.refl (X - C ((X : Polynomial I.ResidueField) ^ 2))).neg_right.irreducible hlin
    simpa only [q, map_sub, map_pow, Polynomial.Bivariate.swap_Y,
      Polynomial.Bivariate.swap_X, neg_sub] using hneg
  have hm : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hqF : Irreducible (q.map (algebraMap (Polynomial I.ResidueField) (RatFunc I.ResidueField))) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc I.ResidueField)).mp hq
  have he : e (IsLocalRing.residue base indet) =
      algebraMap (Polynomial I.ResidueField) (RatFunc I.ResidueField) X := by
    change Polynomial.residueFieldMapCAlgEquiv I J rfl
      (algebraMap (Polynomial ℤ_[2]) J.ResidueField X) = _
    simp
  have hmap : (polynomial.map (IsLocalRing.residue base)).map e.toRingHom =
      q.map (algebraMap (Polynomial I.ResidueField) (RatFunc I.ResidueField)) := by
    simp only [polynomial, q, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    change X ^ 2 - C (e (IsLocalRing.residue base indet)) = _
    rw [he]
  apply (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mp
  change Irreducible ((polynomial.map (IsLocalRing.residue base)).map e.toRingHom)
  exact hmap.symm ▸ hqF

/-- The closed fiber of the quadratic model is a field. -/
theorem isMaximal_rootRing_branch :
    (Ideal.map (AdjoinRoot.of polynomial) (IsLocalRing.maximalIdeal base)).IsMaximal := by
  let I := IsLocalRing.maximalIdeal base
  letI : Field (base ⧸ I) := Ideal.Quotient.field I
  letI : Fact (Irreducible (polynomial.map (Ideal.Quotient.mk I))) := ⟨irreducible_residuePolynomial⟩
  apply Ideal.Quotient.maximal_of_isField
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot (polynomial.map (Ideal.Quotient.mk I))))
    (AdjoinRoot.quotEquivQuotMap polynomial I).toRingEquiv.toMulEquiv

/-- The quadratic model is integrally closed: it is Noetherian and local with principal maximal ideal. -/
theorem isIntegrallyClosed_rootRing : IsIntegrallyClosed rootRing := by
  have hmax := isMaximal_rootRing_branch
  have hm : polynomial.Monic := Polynomial.monic_X_pow_sub_C indet (by decide)
  letI : IsDomain rootRing := rootRingMap_injective.isDomain rootRingMap.toRingHom
  letI : Module.Finite base rootRing := Polynomial.Monic.finite_adjoinRoot hm
  letI : IsNoetherianRing rootRing := IsNoetherianRing.of_finite base rootRing
  let P := Ideal.map (AdjoinRoot.of polynomial) (IsLocalRing.maximalIdeal base)
  letI : IsLocalRing rootRing := IsLocalRing.of_unique_max_ideal ⟨P, hmax, by
    intro Q hQ
    letI := hQ
    have hc : Q.comap (algebraMap base rootRing) = IsLocalRing.maximalIdeal base :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q)
    exact (hmax.eq_of_le hQ.ne_top (Ideal.map_le_iff_le_comap.mpr hc.ge)).symm⟩
  have hp : (IsLocalRing.maximalIdeal rootRing).IsPrincipal := by
    rw [← IsLocalRing.eq_maximalIdeal hmax, maximalIdeal_base_eq_span_two]
    simp only [Ideal.map_span, Set.image_singleton, map_ofNat]
    infer_instance
  letI : IsPrincipalIdealRing rootRing :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain rootRing).out 4 0).mp hp
  infer_instance

/-- The quadratic field is the fraction field of the integral quadratic model. -/
theorem isFractionRing_rootRing : IsFractionRing rootRing rootExtension := by
  letI : FaithfulSMul rootRing rootExtension :=
    (faithfulSMul_iff_algebraMap_injective rootRing rootExtension).mpr rootRingMap_injective
  letI : Algebra (Polynomial base) (Polynomial baseField) := Polynomial.algebra base baseField
  letI : IsLocalization ((nonZeroDivisors base).map Polynomial.C) (Polynomial baseField) :=
    Polynomial.isLocalization (nonZeroDivisors base) baseField
  apply IsFractionRing.of_field
  intro z
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj ((nonZeroDivisors base).map Polynomial.C) q
  obtain ⟨a, ha, he⟩ := s.2
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have hinj : Function.Injective (algebraMap base rootExtension) := by
    rw [IsScalarTower.algebraMap_eq base baseField rootExtension]
    exact (algebraMap baseField rootExtension).injective.comp
      (IsFractionRing.injective base baseField)
  have haL : algebraMap base rootExtension a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0
  refine ⟨AdjoinRoot.mk polynomial p, algebraMap base rootRing a, ?_⟩
  rw [← IsScalarTower.algebraMap_apply base rootRing rootExtension]
  apply (eq_div_iff haL).mpr
  change q * Polynomial.map (algebraMap base baseField) s.1 =
    Polynomial.map (algebraMap base baseField) p at hs
  rw [← he, Polynomial.map_C] at hs
  have h := congrArg (AdjoinRoot.mk fractionPolynomial) hs
  rw [map_mul, ← rootRingMap_mk] at h
  change AdjoinRoot.mk fractionPolynomial q *
    algebraMap baseField rootExtension (algebraMap base baseField a) =
      rootRingMap (AdjoinRoot.mk polynomial p) at h
  rw [← IsScalarTower.algebraMap_apply base baseField rootExtension] at h
  exact h

/-- The quadratic quotient ring is identified with the integral closure by the comparison map. -/
theorem rootRingToIntegralClosure_bijective :
    Function.Bijective rootRingToIntegralClosure := by
  letI := isIntegrallyClosed_rootRing
  letI := isFractionRing_rootRing
  have hcomp : (integralClosure base rootExtension).val.comp rootRingToIntegralClosure =
      rootRingMap := by
    apply AdjoinRoot.algHom_ext
    change (rootRingToIntegralClosure root : rootExtension) = rootRingMap root
    rw [rootRingToIntegralClosure_root, genIntegral_coe]
    exact algebraMap_root.symm
  have hc (y : rootRing) : (rootRingToIntegralClosure y : rootExtension) = rootRingMap y :=
    DFunLike.congr_fun hcomp y
  constructor
  · intro x y hxy
    apply rootRingMap_injective
    rw [← hc, ← hc, hxy]
  · intro x
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := rootRing)).mp x.2.tower_top
    refine ⟨y, ?_⟩
    apply Subtype.ext
    exact (hc y).trans hy

/-- The branch `m` obtained by extending the maximal ideal of `A` to the integral closure. -/
def branch : Ideal (integralClosure base rootExtension) :=
  Ideal.map (algebraMap base (integralClosure base rootExtension))
    (IsLocalRing.maximalIdeal base)

/-- The extended maximal ideal is generated by `2` in the integral closure. -/
theorem branch_eq_span_two :
    branch = Ideal.span {(2 : integralClosure base rootExtension)} := by
  simp [branch, maximalIdeal_base_eq_span_two, Ideal.map_span, map_ofNat]

/-- The extended maximal ideal is maximal on the integral closure. -/
instance instIsMaximal_branch : branch.IsMaximal := by
  let I := IsLocalRing.maximalIdeal base
  have hI := isMaximal_rootRing_branch
  have hmap : Ideal.map rootRingToIntegralClosure.toRingHom
      (Ideal.map (AdjoinRoot.of polynomial) I) = branch := by
    rw [Ideal.map_map]
    change Ideal.map _ I = Ideal.map (algebraMap base (integralClosure base rootExtension)) I
    congr 1
    ext x
    exact congrArg Subtype.val (rootRingToIntegralClosure.commutes x)
  rw [← hmap]
  exact Ideal.IsMaximal.map_bijective rootRingToIntegralClosure.toRingHom
    rootRingToIntegralClosure_bijective hI

/-- The branch contracts to the maximal ideal of the local base. -/
instance instLiesOver_branch : branch.LiesOver (IsLocalRing.maximalIdeal base) where
  over := (IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal branch)).symm

/-- The canonical residue-field algebra `κ_A → κ(m)` induced by lying over. -/
instance instResidueAlgebra :
    Algebra (IsLocalRing.maximalIdeal base).ResidueField branch.ResidueField :=
  Ideal.ResidueField.algebraOfLiesOver (IsLocalRing.maximalIdeal base) branch

/-- The residue extension `κ(m) / κ_A` is not separable. -/
theorem not_isSeparable_residue :
    ¬ Algebra.IsSeparable (IsLocalRing.maximalIdeal base).ResidueField branch.ResidueField := by
  let k := (IsLocalRing.maximalIdeal base).ResidueField
  let e := IsLocalRing.ResidueField.maximalIdealAlgEquiv base
  let q : Polynomial k := X ^ 2 - C (algebraMap base k indet)
  have he : q.map e.symm.toRingHom = polynomial.map (IsLocalRing.residue base) := by
    simp only [q, polynomial, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    congr 2
    change (IsLocalRing.ResidueField.maximalIdealAlgEquiv base).symm
      (algebraMap base (IsLocalRing.maximalIdeal base).ResidueField indet) = _
    exact IsLocalRing.ResidueField.maximalIdealAlgEquiv_symm_apply_algebraMap base indet
  have hq : Irreducible q := by
    apply (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm.toRingEquiv)).mp
    change Irreducible (q.map e.symm.toRingHom)
    exact he.symm ▸ irreducible_residuePolynomial
  have htwo : (2 : k) = 0 := by
    apply e.symm.injective
    simp only [map_ofNat, map_zero]
    exact CharP.cast_eq_zero _ 2
  let z : branch.ResidueField :=
    algebraMap (integralClosure base rootExtension) branch.ResidueField genIntegral
  have hcomm (a : base) : algebraMap k branch.ResidueField (algebraMap base k a) =
      algebraMap (integralClosure base rootExtension) branch.ResidueField
        (algebraMap base (integralClosure base rootExtension) a) := by
    change Ideal.ResidueField.map (IsLocalRing.maximalIdeal base) branch
      (algebraMap base (integralClosure base rootExtension)) _
      (algebraMap base k a) = _
    dsimp only [k]
    rw [Ideal.ResidueField.map_algebraMap]
  have hsq : genIntegral ^ 2 = algebraMap base (integralClosure base rootExtension) indet := by
    apply Subtype.ext
    exact gen_sq
  have hz : Polynomial.aeval z q = 0 := by
    simp only [q, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rw [hcomm]
    exact (map_pow _ _ _).symm.trans (congrArg
      (algebraMap (integralClosure base rootExtension) branch.ResidueField) hsq)
  intro hsep
  letI := hsep
  have hmin : minpoly k z = q :=
    (minpoly.eq_of_irreducible_of_monic hq hz (Polynomial.monic_X_pow_sub_C _ (by decide))).symm
  have hs : q.Separable := hmin ▸ Algebra.IsSeparable.isSeparable k z
  apply (Polynomial.separable_iff_derivative_ne_zero hq).mp hs
  simp [q]
  simpa only [map_ofNat, map_zero, one_add_one_eq_two] using
    congrArg (Polynomial.C : k →+* Polynomial k) htwo

/-- Twice the distinguished quotient root does not lie in the square of the ideal `(2)`. -/
theorem two_mul_root_notMem_sq :
    (2 : rootRing) * root ∉ (Ideal.span {(2 : rootRing)}) ^ 2 := by
  letI := charZero_base
  have hm : polynomial.Monic := Polynomial.monic_X_pow_sub_C indet (by decide)
  let c : rootRing →ₗ[base] base :=
    (Polynomial.lcoeff base 1).comp (AdjoinRoot.modByMonicHom hm)
  have hroot : c root = 1 := by
    change ((X : Polynomial base) %ₘ polynomial).coeff 1 = 1
    rw [Polynomial.modByMonic_eq_self_iff hm |>.mpr]
    · exact Polynomial.coeff_X_one
    · simp [polynomial, Polynomial.degree_X_pow_sub_C]
  intro h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have hy' : (2 : base) • root = (2 : base) ^ 2 • y := by
    simpa only [Algebra.smul_def, map_pow, map_ofNat] using hy
  have heq : (2 : base) * 1 = 2 * (2 * c y) := by
    simpa only [map_smul, smul_eq_mul, hroot, pow_two, mul_assoc] using congrArg c hy'
  have hone : (1 : base) = 2 * c y := mul_left_cancel₀ (two_ne_zero : (2 : base) ≠ 0) heq
  have hmem : (2 : base) ∈ IsLocalRing.maximalIdeal base := by
    rw [maximalIdeal_base_eq_span_two]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem (isUnit_of_dvd_one ⟨c y, hone⟩)

/-- The sign automorphism negates the distinguished integral-closure generator. -/
theorem gal_smul_genIntegral : gal • genIntegral = -genIntegral := by
  apply Subtype.ext
  exact gal_gen

/-- Twice the integral-closure generator does not lie in the square of the branch ideal. -/
theorem two_mul_genIntegral_notMem_sq :
    (2 : integralClosure base rootExtension) * genIntegral ∉ branch ^ 2 := by
  intro h
  have hmap :
      Ideal.map rootRingToIntegralClosure ((Ideal.span {(2 : rootRing)}) ^ 2) =
        branch ^ 2 := by
    simp [Ideal.map_pow, Ideal.map_span, branch_eq_span_two, map_ofNat]
  have hmem : (2 : rootRing) * root ∈
      (Ideal.map rootRingToIntegralClosure
        ((Ideal.span {(2 : rootRing)}) ^ 2)).comap rootRingToIntegralClosure := by
    simpa only [Ideal.mem_comap, hmap, map_mul, map_ofNat,
      rootRingToIntegralClosure_root] using h
  rw [Ideal.comap_map_of_bijective _ rootRingToIntegralClosure_bijective] at hmem
  exact two_mul_root_notMem_sq hmem

/-- The automorphism `σ` lies in wild inertia at `m`. -/
theorem gal_mem_wildInertia :
    gal ∈ branch.wildInertia Gal(rootExtension/baseField) := by
  have htwo : (2 : integralClosure base rootExtension) ∈ branch := by
    rw [branch_eq_span_two]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hcomp :
      ((Ideal.Quotient.mkₐ base branch).comp
        (MulSemiringAction.toAlgHom base (integralClosure base rootExtension) gal)).comp
          rootRingToIntegralClosure =
      (Ideal.Quotient.mkₐ base branch).comp rootRingToIntegralClosure := by
    apply AdjoinRoot.algHom_ext
    change Ideal.Quotient.mk branch (gal • (rootRingToIntegralClosure root)) =
      Ideal.Quotient.mk branch (rootRingToIntegralClosure root)
    rw [rootRingToIntegralClosure_root, gal_smul_genIntegral, Ideal.Quotient.eq]
    have h := branch.neg_mem (branch.mul_mem_right genIntegral htwo)
    simpa [two_mul, sub_eq_add_neg] using h
  have hinertia : ∀ z : integralClosure base rootExtension, gal • z - z ∈ branch := by
    intro z
    obtain ⟨y, rfl⟩ := rootRingToIntegralClosure_bijective.2 z
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hcomp y)
  refine ⟨(Ideal.mem_inertia_iff branch gal).mpr hinertia, ?_⟩
  intro x
  have hx : (x : integralClosure base rootExtension) ∈
      Ideal.span {(2 : integralClosure base rootExtension)} :=
    (le_of_eq branch_eq_span_two) x.2
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  change gal • (x : integralClosure base rootExtension) - x ∈ branch ^ 2
  rw [hy]
  have hsmul_two : gal • (2 : integralClosure base rootExtension) = 2 :=
    map_ofNat (MulSemiringAction.toRingHom _ _ gal) 2
  simpa only [pow_two, smul_mul', hsmul_two, mul_sub] using
    Ideal.mul_mem_mul htwo (hinertia y)

/-- The automorphism `σ` does not act as the identity on the integral closure modulo `m ^ 2`. -/
theorem gal_notMem_modSquareInertia :
    gal ∉ branch.modSquareInertia Gal(rootExtension/baseField) := by
  intro h
  have hgen := (Ideal.mem_modSquareInertia_iff branch gal).mp h genIntegral
  apply two_mul_genIntegral_notMem_sq
  simpa [gal_smul_genIntegral, sub_eq_add_neg, two_mul] using (branch ^ 2).neg_mem hgen

/-- Mod-square inertia differs from wild inertia in the mixed-characteristic quadratic extension. -/
theorem modSquareInertia_ne_wildInertia :
    branch.modSquareInertia Gal(rootExtension/baseField) ≠
      branch.wildInertia Gal(rootExtension/baseField) := by
  intro h
  exact gal_notMem_modSquareInertia (h.symm ▸ gal_mem_wildInertia)

end PadicInt.SqrtT
