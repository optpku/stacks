module

public import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.IntegralClosure
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Kummer root extensions of discrete valuation rings

This file owns the canonical model obtained by adjoining a `p`th root of an element of a DVR.
When the residue class of the element is not a `p`th power, the explicit root ring is the
normalization, is again a DVR, and is weakly unramified over the source.

The concrete polynomial, extension, distinguished root, and generated subalgebra are definitions;
their properties below identify this model with the normalization.

@stack 09EX
-/

open Polynomial IsLocalRing
open IsExtensionOfDiscreteValuationRings

universe u

namespace DVR.Kummer

section Model

variable {A : Type u} [CommRing A]

/-- The polynomial defining the canonical `p`th-root extension of `FractionRing A`. -/
@[stacks 09EX "Kummer root polynomial"]
noncomputable def polynomial (p : ℕ) (a : A) : Polynomial (FractionRing A) :=
  X ^ p - C (algebraMap A (FractionRing A) a)

/-- The canonical extension obtained by adjoining a root of `X ^ p - a`. -/
@[stacks 09EX "Kummer root extension"]
noncomputable abbrev RootExtension (p : ℕ) (a : A) :=
  AdjoinRoot (polynomial p a)

/-- The distinguished `p`th root in the canonical root extension. -/
@[stacks 09EX "distinguished Kummer root"]
noncomputable def root (p : ℕ) (a : A) : RootExtension p a :=
  AdjoinRoot.root (polynomial p a)

/-- The explicit `A`-subalgebra `A[a^{1/p}]` inside the canonical root extension. -/
@[stacks 09EX "Kummer root ring"]
noncomputable def RootRing (p : ℕ) (a : A) : Subalgebra A (RootExtension p a) :=
  Algebra.adjoin A ({root p a} : Set (RootExtension p a))

/-- The distinguished root satisfies its defining `p`th-power equation. -/
@[stacks 09EX "Kummer root equation"]
theorem root_pow (p : ℕ) (a : A) :
    root p a ^ p = algebraMap A (RootExtension p a) a := by
  have h : eval₂ (AdjoinRoot.of (polynomial p a)) (root p a)
      (X ^ p - C (algebraMap A (FractionRing A) a)) = 0 := by
    simpa only [polynomial, root] using (AdjoinRoot.eval₂_root (polynomial p a))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have hp := sub_eq_zero.mp h
  change root p a ^ p = (AdjoinRoot.of (polynomial p a)) ((algebraMap A (FractionRing A)) a)
  exact hp
-- Proof strategy: unfold `root` and `polynomial`, apply `AdjoinRoot.eval₂_root`, and rewrite the
-- resulting evaluation of `X ^ p - C a` with `sub_eq_zero`.

/-- The distinguished root belongs to the explicit root ring. -/
@[stacks 09EX "distinguished root membership"]
theorem root_mem_rootRing (p : ℕ) (a : A) : root p a ∈ RootRing p a := by
  exact Algebra.subset_adjoin (Set.mem_singleton (root p a))
-- Proof strategy: unfold `RootRing` and use the singleton generator inclusion
-- `Algebra.subset_adjoin`.

end Model

section Residue

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The residue class of `a` does not lie in the range of the `p`th-power map. -/
@[stacks 09EX "residue nonpower condition"]
def IsResidueNonpower (p : ℕ) (a : A) : Prop :=
  residue A a ∉ Set.range (fun x : ResidueField A ↦ x ^ p)

/-- The residue nonpower condition in pointwise form. -/
@[stacks 09EX "pointwise residue nonpower condition"]
theorem isResidueNonpower_iff (p : ℕ) (a : A) :
    IsResidueNonpower p a ↔ ∀ x : ResidueField A, x ^ p ≠ residue A a := by
  simp [IsResidueNonpower, Set.mem_range]
-- Proof strategy: unfold `IsResidueNonpower` and `Set.range`; push negation through the
-- existential and rewrite equality orientation pointwise.

end Residue

section DVR

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p]

/-- A residue nonpower stays outside the `p`th-power range in the fraction field. -/
@[stacks 09EX "fraction-field nonpower criterion"]
theorem not_mem_powerRange (a : A) (h : IsResidueNonpower p a) :
    algebraMap A (FractionRing A) a ∉
      Set.range (fun x : FractionRing A ↦ x ^ p) := by
  -- Preserve the residue-characteristic parameter of the existing interface.
  letI : CharP (ResidueField A) p := inferInstance
  rintro ⟨x, hx⟩
  change x ^ p = algebraMap A (FractionRing A) a at hx
  have hxint : IsIntegral A (x ^ p) := by
    rw [hx]
    exact isIntegral_algebraMap
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hxint.of_pow (Fact.out : p.Prime).pos)
  have hy : y ^ p = a := IsFractionRing.injective A (FractionRing A)
    (by simpa only [map_pow] using hx)
  apply h
  exact ⟨residue A y, by simpa only [map_pow] using congrArg (residue A) hy⟩
-- Proof strategy: a hypothetical `p`th root has integral `p`th power, hence is integral by
-- `IsIntegral.of_pow`.  Use integrally closedness of the DVR to write it as `algebraMap A _ y`,
-- pull the power equality back through `IsFractionRing.injective`, and reduce it with `residue A`
-- to contradict `h`.

/-- Pointwise form of the fraction-field nonpower criterion. -/
@[stacks 09EX "pointwise fraction-field nonpower criterion"]
theorem pow_ne (a : A) (h : IsResidueNonpower p a) (x : FractionRing A) :
    x ^ p ≠ algebraMap A (FractionRing A) a := by
  intro hx
  exact not_mem_powerRange a h (Set.mem_range.mpr ⟨x, hx⟩)
-- Proof strategy: an equality supplies the witness `x` forbidden by `not_mem_powerRange a h`.

/-- The root polynomial is irreducible when the residue class is not a `p`th power. -/
@[stacks 09EX "irreducible Kummer root polynomial"]
theorem polynomial_irreducible (a : A) (h : IsResidueNonpower p a) :
    Irreducible (polynomial p a) := by
  apply X_pow_sub_C_irreducible_of_prime (K := FractionRing A) (Fact.out : p.Prime)
  exact pow_ne a h
-- Proof strategy: unfold `polynomial` and apply `X_pow_sub_C_irreducible_of_prime` with
-- `Fact.out`; discharge its pointwise nonpower condition with `pow_ne a h`.

/-- A residue nonpower supplies the irreducibility fact used by Mathlib's `AdjoinRoot` field
instance. -/
@[stacks 09EX "Kummer root irreducibility instance"]
instance polynomialIrreducible (a : A) [Fact (IsResidueNonpower p a)] :
    Fact (Irreducible (polynomial p a)) := ⟨polynomial_irreducible a Fact.out⟩
-- Proof strategy: package `polynomial_irreducible a Fact.out` as the required `Fact`.

/-- The explicit root ring is integral over the source DVR. -/
@[stacks 09EX "integrality of the Kummer root ring"]
instance rootRingIsIntegral (a : A) [Fact (IsResidueNonpower p a)] :
    Algebra.IsIntegral A (RootRing p a) := by
  apply Algebra.IsIntegral.adjoin
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  apply IsIntegral.of_pow ((Fact.out : p.Prime).pos)
  rw [root_pow]
  exact isIntegral_algebraMap
-- Proof strategy: derive integrality of `root p a` from `root_pow` with `IsIntegral.of_pow`, then
-- use the standard integrality theorem for a subalgebra generated by integral elements.

/-- The canonical root extension is the fraction field of the explicit root ring. -/
@[stacks 09EX "fraction field of the Kummer root ring"]
instance rootRingIsFractionRing (a : A) [Fact (IsResidueNonpower p a)] :
    IsFractionRing (RootRing p a) (RootExtension p a) := by
  apply IsFractionRing.of_field
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
    let q' := IsLocalization.integerNormalization (nonZeroDivisors A) q
    let x : RootRing p a := aeval (⟨root p a, root_mem_rootRing p a⟩ : RootRing p a) q'
    let y : RootRing p a := algebraMap A (RootRing p a) b
    refine ⟨x, y, ?_⟩
    have hb' : algebraMap A (RootExtension p a) b ≠ 0 := by
      change algebraMap (FractionRing A) (RootExtension p a)
        (algebraMap A (FractionRing A) b) ≠ 0
      simpa only [map_zero] using (algebraMap (FractionRing A) (RootExtension p a)).injective.ne
        ((IsFractionRing.injective A (FractionRing A)).ne (nonZeroDivisors.ne_zero hb))
    apply (eq_div_iff hb').mpr
    change AdjoinRoot.mk (polynomial p a) q * algebraMap A (RootExtension p a) b =
      (x : RootExtension p a)
    have hx : (x : RootExtension p a) = aeval (root p a) q' :=
      coe_aeval_mk_apply (root p a) (root_mem_rootRing p a)
    rw [hx, aeval_eq_aeval_map (IsScalarTower.algebraMap_eq A (FractionRing A)
      (RootExtension p a)).symm q' (root p a), hq]
    let φ : (FractionRing A)[X] →ₐ[A] RootExtension p a :=
      (aeval (root p a) : (FractionRing A)[X] →ₐ[FractionRing A]
        RootExtension p a).restrictScalars A
    simpa only [φ, AlgHom.toLinearMap_apply, Algebra.smul_def,
      AlgHom.restrictScalars_apply, root, AdjoinRoot.aeval_eq, mul_comm]
      using (φ.toLinearMap.map_smul b q).symm
-- Proof strategy: use `polynomialIrreducible` to install the field structure on `RootExtension`.
-- Represent each element by a polynomial in `root p a`, clear the finitely many denominators of
-- its `FractionRing A` coefficients to obtain a numerator and nonzero denominator in `RootRing`,
-- and apply `IsFractionRing.of_field`.

private theorem root_isIntegral (a : A) [Fact (IsResidueNonpower p a)] :
    IsIntegral A (root p a) := by
  exact (Algebra.IsIntegral.isIntegral
    (⟨root p a, root_mem_rootRing p a⟩ : RootRing p a)).map (RootRing p a).val

private theorem root_minpoly (a : A) [Fact (IsResidueNonpower p a)] :
    minpoly A (root p a) = X ^ p - C a := by
  apply Polynomial.map_injective (algebraMap A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A))
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing A) (root_isIntegral a)]
  have hmonic : (polynomial p a).Monic :=
    monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  rw [root, AdjoinRoot.minpoly_root hmonic.ne_zero, hmonic.leadingCoeff]
  simp [polynomial]

private theorem rootRing_fiber_isField (a : A) [Fact (IsResidueNonpower p a)] :
    IsField (RootRing p a ⧸ (maximalIdeal A).map (algebraMap A (RootRing p a))) := by
  letI : Module.IsTorsionFree A (RootExtension p a) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      rw [IsScalarTower.algebraMap_eq A (FractionRing A) (RootExtension p a)]
      exact (algebraMap (FractionRing A) (RootExtension p a)).injective.comp
        (IsFractionRing.injective A (FractionRing A)))
  let pb : PowerBasis A (RootRing p a) := Algebra.adjoin.powerBasis' (root_isIntegral a)
  have hmin : minpoly A pb.gen = X ^ p - C a := by
    calc
      minpoly A pb.gen = minpoly A (algebraMap (RootRing p a) (RootExtension p a) pb.gen) :=
        (minpoly.algebraMap_eq (show Function.Injective
          (algebraMap (RootRing p a) (RootExtension p a)) from Subtype.val_injective) pb.gen).symm
      _ = minpoly A (root p a) := by simp [pb, Algebra.adjoin.powerBasis'_gen]
      _ = X ^ p - C a := root_minpoly a
  let q : (ResidueField A)[X] := X ^ p - C (residue A a)
  have hq : (minpoly A pb.gen).map (Ideal.Quotient.mk (maximalIdeal A)) = q := by
    simp only [q, hmin, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, residue]
    rfl
  have hirr : Irreducible q := by
    apply X_pow_sub_C_irreducible_of_prime (K := ResidueField A) (Fact.out : p.Prime)
    intro x hx
    exact (Fact.out : IsResidueNonpower p a) ⟨x, hx⟩
  letI : Fact (Irreducible q) := ⟨hirr⟩
  have hfield : IsField (AdjoinRoot ((minpoly A pb.gen).map
      (Ideal.Quotient.mk (maximalIdeal A)))) :=
    (congrArg (fun r : (ResidueField A)[X] ↦ IsField (AdjoinRoot r)) hq).mpr
      (Field.toIsField (AdjoinRoot q))
  exact MulEquiv.isField hfield
    (pb.quotientEquivQuotientMinpolyMap (maximalIdeal A)).toRingEquiv.toMulEquiv

private theorem rootRing_algebraMap_injective (a : A) [Fact (IsResidueNonpower p a)] :
    Function.Injective (algebraMap A (RootRing p a)) := by
  intro x y hxy
  apply IsFractionRing.injective A (FractionRing A)
  apply (algebraMap (FractionRing A) (RootExtension p a)).injective
  exact congrArg (algebraMap (RootRing p a) (RootExtension p a)) hxy

private theorem rootRing_dvr (a : A) [Fact (IsResidueNonpower p a)] :
    IsDiscreteValuationRing (RootRing p a) := by
  let B := RootRing p a
  let J := (maximalIdeal A).map (algebraMap A B)
  letI : Module.Finite A B := Algebra.finite_adjoin_simple_of_isIntegral (root_isIntegral a)
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have hJ : J.IsMaximal := Ideal.Quotient.maximal_of_isField J (rootRing_fiber_isField a)
  letI : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨J, hJ, by
    intro M hM
    letI : M.IsMaximal := hM
    have hcomap : M.comap (algebraMap A B) = maximalIdeal A :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) M)
    exact (hJ.eq_of_le hM.ne_top (Ideal.map_le_iff_le_comap.mpr hcomap.ge)).symm⟩
  have hJ_eq : J = maximalIdeal B := eq_maximalIdeal hJ
  have hne : maximalIdeal B ≠ ⊥ := by
    rw [← hJ_eq]
    exact (Ideal.map_eq_bot_iff_of_injective (rootRing_algebraMap_injective a)).not.mpr
      (IsDiscreteValuationRing.not_a_field A)
  have hprincipal : (maximalIdeal B).IsPrincipal := by
    rw [← hJ_eq]
    exact Submodule.IsPrincipal.map_ringHom (algebraMap A B)
      (inferInstance : (maximalIdeal A).IsPrincipal)
  exact ((IsDiscreteValuationRing.TFAE B
    (IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hne)).out 4 0).mp hprincipal

/-- The explicit root ring is the integral closure of the source DVR in the root extension. -/
@[stacks 09EX "Kummer root ring as integral closure"]
instance rootRingIsIntegralClosure (a : A) [Fact (IsResidueNonpower p a)] :
    IsIntegralClosure (RootRing p a) A (RootExtension p a) := by
  letI : IsFractionRing (RootRing p a) (RootExtension p a) := rootRingIsFractionRing a
  letI : IsDiscreteValuationRing (RootRing p a) := rootRing_dvr a
  letI : IsNoetherianRing (RootRing p a) := PrincipalIdealRing.isNoetherianRing
  have hclosed : IsIntegrallyClosed (RootRing p a) ∧
      ∃! P : Ideal (RootRing p a), P ≠ ⊥ ∧ P.IsPrime :=
    ((IsDiscreteValuationRing.TFAE (RootRing p a)
      (IsDiscreteValuationRing.not_isField (RootRing p a))).out 0 3).mp (rootRing_dvr a)
  letI : IsIntegrallyClosed (RootRing p a) := hclosed.1
  exact IsIntegralClosure.of_isIntegrallyClosed (RootRing p a) A (RootExtension p a)
-- Proof strategy: first factor the special-fiber argument used by `rootRingIsDVR` into a private
-- lemma preceding both declarations.  Its DVR conclusion makes `RootRing` integrally closed;
-- combine that with `rootRingIsIntegral`, `rootRingIsFractionRing`, and
-- `IsIntegralClosure.of_isIntegrallyClosed`.

/-- The canonical normalization is the explicit root ring `A[a^{1/p}]`. -/
@[stacks 09EX "normalization of a residue-nonpower root extension"]
theorem normalization_eq_rootRing (a : A) (h : IsResidueNonpower p a) :
    integralClosure A (RootExtension p a) = RootRing p a := by
  letI : Fact (IsResidueNonpower p a) := ⟨h⟩
  ext x
  change IsIntegral A x ↔ x ∈ RootRing p a
  rw [IsIntegralClosure.isIntegral_iff (A := RootRing p a)]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
-- Proof strategy: install `Fact h` and `rootRingIsIntegralClosure`.  The inclusion from the root
-- ring to the normalization follows from integrality of the distinguished root; for the reverse
-- inclusion, use `IsIntegralClosure.isIntegral_iff` elementwise and extensionality of subalgebras.

/-- The explicit root ring is a discrete valuation ring. -/
@[stacks 09EX "Kummer root ring is a DVR"]
instance rootRingIsDVR (a : A) [Fact (IsResidueNonpower p a)] :
    IsDiscreteValuationRing (RootRing p a) := rootRing_dvr a
-- Proof strategy: identify the special fiber of `A[root p a]` with
-- `AdjoinRoot (X ^ p - C (residue A a))`; residue nonpower makes this quotient a field, so the
-- mapped source maximal ideal is maximal.  Use finiteness and integrality to obtain Noetherianity
-- and locality, show that maximal ideal is the image of the principal source maximal ideal, and
-- conclude with the principal-maximal-ideal clause of `IsDiscreteValuationRing.TFAE`.

/-- The map from the source DVR to the explicit root ring is a DVR extension. -/
@[stacks 09EX "Kummer root ring DVR extension"]
instance rootRingIsExtension (a : A) [Fact (IsResidueNonpower p a)] :
    IsExtensionOfDiscreteValuationRings A (RootRing p a) := by
  have hinj := rootRing_algebraMap_injective a
  letI : FaithfulSMul A (RootRing p a) :=
    (faithfulSMul_iff_algebraMap_injective A (RootRing p a)).mpr hinj
  exact { algebraMap_injective := hinj }
-- Proof strategy: use `rootRingIsIntegral` for locality of the algebra map and injectivity of the
-- inclusion into the domain `RootExtension`; package these as
-- `IsExtensionOfDiscreteValuationRings` using `rootRingIsDVR`.

/-- The explicit root-ring extension is weakly unramified. -/
@[stacks 09EX "Kummer root ring is weakly unramified"]
instance rootRingWeaklyUnramified (a : A) [Fact (IsResidueNonpower p a)] :
    WeaklyUnramified A (RootRing p a) := by
  let B := RootRing p a
  letI : IsDiscreteValuationRing B := rootRingIsDVR a
  letI : IsLocalHom (algebraMap A B) := (rootRingIsExtension a).toIsLocalHom
  have hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
    eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ (rootRing_fiber_isField a))
  have hunder : (maximalIdeal B).under A = maximalIdeal A :=
    IsLocalRing.maximalIdeal_comap (algebraMap A B)
  constructor
  change (maximalIdeal B).ramificationIdx A = 1
  rw [Ideal.ramificationIdx_def, hunder,
    IsScalarTower.algebraMap_eq A B (Localization.AtPrime (maximalIdeal B)),
    ← Ideal.map_map, hmap, Localization.AtPrime.map_eq_maximalIdeal,
    ENat.toNat_eq_iff_eq_coe, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  exact maximalIdeal.isMaximal _
-- Proof strategy: the special-fiber calculation in `rootRingIsDVR` identifies the target maximal
-- ideal with `Ideal.map (algebraMap A _) (maximalIdeal A)`.  After localization this makes the
-- quotient in `Ideal.ramificationIdx_def` a residue field, whose module length is one.

/-- The canonical normalization is a discrete valuation ring. -/
@[stacks 09EX "Kummer root normalization is a DVR"]
instance normalizationIsDVR (a : A) [Fact (IsResidueNonpower p a)] :
    IsDiscreteValuationRing (integralClosure A (RootExtension p a)) := by
  exact (congrArg (fun S : Subalgebra A (RootExtension p a) ↦
    IsDiscreteValuationRing S) (normalization_eq_rootRing a Fact.out)).mpr (rootRingIsDVR a)
-- Proof strategy: specialize `normalization_eq_rootRing a Fact.out` and transport
-- `rootRingIsDVR` across this subalgebra equality, using proof irrelevance for the domain witness.

/-- The canonical normalization map is a DVR extension.  This remains a named theorem rather than
an instance, matching `ofFractionField` and avoiding a second global normalization-extension
owner. -/
@[stacks 09EX "Kummer root normalization DVR extension"]
theorem normalizationExtension (a : A) [Fact (IsResidueNonpower p a)] :
    IsExtensionOfDiscreteValuationRings A (integralClosure A (RootExtension p a)) := by
  have transport (S : Subalgebra A (RootExtension p a)) [IsDiscreteValuationRing S]
      (heq : S = RootRing p a) : IsExtensionOfDiscreteValuationRings A S := by
    subst S
    exact rootRingIsExtension a
  exact transport _ (normalization_eq_rootRing a Fact.out)
-- Proof strategy: install the field structure from `polynomialIrreducible`, the canonical domain
-- structure on the integral closure, and `normalizationIsDVR`; then use the canonical
-- integral-closure extension-of-DVR instance (or transport `rootRingIsExtension` across
-- `normalization_eq_rootRing`).

/-- Explicit-hypothesis view of the DVR structure on the root ring. -/
@[stacks 09EX "Kummer root ring DVR criterion"]
theorem rootRing_isDVR (a : A) (h : IsResidueNonpower p a) :
    -- Local instance justification (proof-local temporary data): expose the source nonpower
    -- hypothesis to the canonical root-extension instance chain for this statement only.
    let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
    IsDiscreteValuationRing (RootRing p a) := by
  let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
  exact rootRingIsDVR a
-- Proof strategy: introduce the displayed `Fact h` and return `rootRingIsDVR a` by typeclass
-- inference.

/-- Explicit-hypothesis view of weak unramifiedness of the root-ring extension. -/
@[stacks 09EX "Kummer root ring weakly-unramified criterion"]
theorem rootRing_weaklyUnramified (a : A) (h : IsResidueNonpower p a) :
    -- Local instance justification (proof-local temporary data): expose the source nonpower
    -- hypothesis to the canonical root-extension instance chain for this statement only.
    let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
    WeaklyUnramified A (RootRing p a) := by
  let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
  exact rootRingWeaklyUnramified a
-- Proof strategy: introduce the displayed `Fact h` and return `rootRingWeaklyUnramified a`.

/-- Explicit-hypothesis view of the DVR structure on the canonical normalization. -/
@[stacks 09EX "Kummer root normalization DVR criterion"]
theorem normalization_isDVR (a : A) (h : IsResidueNonpower p a) :
    -- Local instance justification (proof-local temporary data): expose the source nonpower
    -- hypothesis to the canonical normalization instance chain for this statement only.
    let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
    IsDiscreteValuationRing (integralClosure A (RootExtension p a)) := by
  let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
  exact normalizationIsDVR a
-- Proof strategy: introduce the displayed `Fact h` and return `normalizationIsDVR a`.

/-- Explicit-hypothesis view of the canonical normalization map as a DVR extension. -/
@[stacks 09EX "Kummer root normalization DVR-extension criterion"]
theorem normalization_isExtension (a : A) (h : IsResidueNonpower p a) :
    -- Local instance justification (proof-local temporary data): expose the source nonpower
    -- hypothesis to the canonical normalization instance chain for this statement only.
    let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
    IsExtensionOfDiscreteValuationRings A (integralClosure A (RootExtension p a)) := by
  let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
  exact normalizationExtension a
-- Proof strategy: introduce the displayed `Fact h` and apply `normalizationExtension a`.

/-- Explicit-hypothesis view of weak unramifiedness of the canonical normalization. -/
@[stacks 09EX "Kummer root normalization weakly-unramified criterion"]
theorem normalization_weaklyUnramified (a : A) (h : IsResidueNonpower p a) :
    -- Local instance justification (proof-local temporary data): expose the source nonpower
    -- hypothesis to the canonical normalization instance chain for this statement only.
    let _ : Fact (IsResidueNonpower p a) := ⟨h⟩
    -- Local instance justification (instance diamond): choose the named fraction-field
    -- normalization extension without registering a competing global instance.
    let _ : IsExtensionOfDiscreteValuationRings A (integralClosure A (RootExtension p a)) :=
      normalizationExtension a
    WeaklyUnramified A (integralClosure A (RootExtension p a)) := by
  letI : Fact (IsResidueNonpower p a) := ⟨h⟩
  letI : IsExtensionOfDiscreteValuationRings A (integralClosure A (RootExtension p a)) :=
    normalizationExtension a
  have transport (S : Subalgebra A (RootExtension p a)) [IsDiscreteValuationRing S]
      [IsExtensionOfDiscreteValuationRings A S] (heq : S = RootRing p a) :
      WeaklyUnramified A S := by
    subst S
    exact rootRingWeaklyUnramified a
  exact transport _ (normalization_eq_rootRing a h)
-- Proof strategy: install the two displayed local instances, transport
-- `rootRingWeaklyUnramified a` across `normalization_eq_rootRing a h`, and use proof irrelevance to
-- align the domain, DVR, and extension witnesses in the class-valued target.

end DVR

end DVR.Kummer
