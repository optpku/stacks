module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.Etale.StandardEtale
public import ReasLib.RingTheory.Etale.Point
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale points realizing finite separable residue extensions

The construction uses a scaled primitive element and a monic coefficient lift.
Its standard etale algebra, kernel prime, and both residue maps are exposed in
`PrimeSpectrum.EtalePoint.FiniteSeparableRealization`.

@stack 00UD
-/

@[expose] public section

universe u v

open Polynomial
open scoped Polynomial

namespace PrimeSpectrum.EtalePoint

namespace FiniteSeparableRealization

variable {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (L : Type v) [Field L] [Algebra p.asIdeal.ResidueField L]
    [FiniteDimensional p.asIdeal.ResidueField L]
    [Algebra.IsSeparable p.asIdeal.ResidueField L]

local notation "k" => p.asIdeal.ResidueField
local notation "D" => R ⧸ p.asIdeal

/-- The native finite separable power basis. -/
noncomputable def powerBasis : PowerBasis k L := Field.powerBasisOfFiniteOfSeparable k L

/-- A common denominator of the coefficients of the primitive element's minimal polynomial. -/
noncomputable def denominator : nonZeroDivisors D :=
  let h := minpoly k (powerBasis p L).gen
  IsLocalization.commonDenom (nonZeroDivisors D) h.support h.coeff

/-- The nonzero scalar used to clear denominators. -/
noncomputable def scalar : k := algebraMap D k (denominator p L)

theorem scalar_ne_zero : scalar p L ≠ 0 :=
  isUnit_iff_ne_zero.mp (IsLocalization.map_units k (denominator p L))

/-- The polynomial with the scaled primitive element as root. -/
noncomputable def scaledPolynomial : k[X] :=
  (minpoly k (powerBasis p L).gen).scaleRoots (scalar p L)

theorem scaledPolynomial_monic : (scaledPolynomial p L).Monic :=
  (Polynomial.monic_scaleRoots_iff _).2 (minpoly.monic (powerBasis p L).isIntegral_gen)

theorem scaledPolynomial_mem_lifts : scaledPolynomial p L ∈ Polynomial.lifts (algebraMap D k) :=
  IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors D)
    (minpoly k (powerBasis p L).gen)
    ⟨1, by simp [(minpoly.monic (powerBasis p L).isIntegral_gen).leadingCoeff]⟩

/-- A native monic lift to the quotient by the base prime. -/
noncomputable def quotientPolynomial : D[X] :=
  (Polynomial.lifts_and_natDegree_eq_and_monic
    (scaledPolynomial_mem_lifts p L) (scaledPolynomial_monic p L)).choose

theorem quotientPolynomial_spec :
    (quotientPolynomial p L).map (algebraMap D k) = scaledPolynomial p L ∧
      (quotientPolynomial p L).natDegree = (scaledPolynomial p L).natDegree ∧
      (quotientPolynomial p L).Monic :=
  (Polynomial.lifts_and_natDegree_eq_and_monic
    (scaledPolynomial_mem_lifts p L) (scaledPolynomial_monic p L)).choose_spec

/-- A native monic lift to the base ring. -/
noncomputable def polynomial : R[X] :=
  (Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective
      (f := Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective (quotientPolynomial p L))
    (quotientPolynomial_spec p L).2.2).choose

theorem polynomial_spec :
    (polynomial p L).map (Ideal.Quotient.mk p.asIdeal) = quotientPolynomial p L ∧
      (polynomial p L).natDegree = (quotientPolynomial p L).natDegree ∧
      (polynomial p L).Monic :=
  (Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective
      (f := Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective (quotientPolynomial p L))
    (quotientPolynomial_spec p L).2.2).choose_spec

theorem polynomial_map : (polynomial p L).map (algebraMap R k) = scaledPolynomial p L := by
  rw [IsScalarTower.algebraMap_eq R D k, ← Polynomial.map_map]
  change ((polynomial p L).map (Ideal.Quotient.mk p.asIdeal)).map (algebraMap D k) = _
  rw [(polynomial_spec p L).1, (quotientPolynomial_spec p L).1]

theorem polynomial_coeff (index : ℕ) :
    algebraMap R k ((polynomial p L).coeff index) =
      (minpoly k (powerBasis p L).gen).coeff index *
        scalar p L ^ ((minpoly k (powerBasis p L).gen).natDegree - index) := by
  simpa [scaledPolynomial] using congrArg (fun h : k[X] => h.coeff index) (polynomial_map p L)

/-- Scaling the native basis by explicit powers of a nonzero scalar. -/
noncomputable def scaledPowerBasis : PowerBasis k L where
  gen := scalar p L • (powerBasis p L).gen
  dim := (powerBasis p L).dim
  basis := (powerBasis p L).basis.unitsSMul
    (fun index => (Units.mk0 (scalar p L) (scalar_ne_zero p L)) ^ (index : ℕ))
  basis_eq_pow index := by
    rw [Module.Basis.unitsSMul_apply, (powerBasis p L).basis_eq_pow]
    simp [Units.smul_def, smul_pow]

theorem polynomial_aeval_eq_zero :
    aeval (scaledPowerBasis p L).gen ((polynomial p L).map (algebraMap R k)) = 0 := by
  rw [polynomial_map]
  simpa only [scaledPowerBasis, scaledPolynomial, Algebra.smul_def] using
    (Polynomial.scaleRoots_aeval_eq_zero (r := scalar p L)
      (minpoly.aeval k (powerBasis p L).gen))

theorem scaledPolynomial_eq_minpoly :
    scaledPolynomial p L = minpoly k (scaledPowerBasis p L).gen := by
  apply minpoly.unique' k _ (scaledPolynomial_monic p L)
  · simpa only [polynomial_map] using polynomial_aeval_eq_zero p L
  · intro h degree_lt
    apply or_iff_not_imp_left.mpr
    intro nonzero root
    have bound := (scaledPowerBasis p L).dim_le_degree_of_root nonzero root
    have degree_eq : (scaledPolynomial p L).degree = (scaledPowerBasis p L).dim := by
      simp [scaledPolynomial, scaledPowerBasis]
    exact (degree_lt.trans_le (degree_eq.trans_le bound)).false

theorem polynomial_derivative_aeval_ne_zero :
    aeval (scaledPowerBasis p L).gen
      ((polynomial p L).derivative.map (algebraMap R k)) ≠ 0 := by
  rw [← Polynomial.derivative_map, polynomial_map, scaledPolynomial_eq_minpoly]
  exact (Algebra.IsSeparable.isSeparable k (scaledPowerBasis p L).gen).aeval_derivative_ne_zero
    (minpoly.aeval k (scaledPowerBasis p L).gen)

/-- The standard etale pair obtained by inverting the lifted polynomial's derivative. -/
noncomputable def standardPair : StandardEtalePair R where
  f := polynomial p L
  monic_f := (polynomial_spec p L).2.2
  g := (polynomial p L).derivative
  cond := by
    refine ⟨1, 0, 1, ?_⟩
    simp

/-- Evaluation sends the two polynomial generators to the scaled primitive element
and the explicit inverse derivative, respectively. -/
noncomputable def evaluation : (standardPair p L).Ring →+* L := by
  letI : Algebra R L :=
    RingHom.toAlgebra ((algebraMap k L).comp (algebraMap R k))
  letI : IsScalarTower R k L := IsScalarTower.of_algebraMap_eq' rfl
  have root : aeval (scaledPowerBasis p L).gen (polynomial p L) = 0 := by
    simpa only [aeval_map_algebraMap] using polynomial_aeval_eq_zero p L
  have derivative_nonzero :
      aeval (scaledPowerBasis p L).gen (polynomial p L).derivative ≠ 0 := by
    simpa only [aeval_map_algebraMap] using polynomial_derivative_aeval_ne_zero p L
  exact (Ideal.Quotient.liftₐ _
    (aevalAeval (scaledPowerBasis p L).gen
      (aeval (scaledPowerBasis p L).gen (polynomial p L).derivative)⁻¹)
    (Ideal.span_le (I := RingHom.ker _).mpr (by
      simp [standardPair, Set.pair_subset_iff, root, derivative_nonzero]))).toRingHom

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_X : evaluation p L (standardPair p L).X = (scaledPowerBasis p L).gen := by
  simp [evaluation, StandardEtalePair.Ring, StandardEtalePair.X]

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_algebraMap (element : R) :
    evaluation p L (algebraMap R (standardPair p L).Ring element) =
      algebraMap k L (algebraMap R k element) := by
  simp [evaluation, StandardEtalePair.Ring]
  rfl

/-- The actual kernel prime of evaluation into the given extension field. -/
noncomputable def point : PrimeSpectrum (standardPair p L).Ring :=
  ⟨RingHom.ker (evaluation p L), RingHom.ker_isPrime _⟩

theorem point_over :
    p.asIdeal = Ideal.comap (algebraMap R (standardPair p L).Ring) (point p L).asIdeal := by
  ext element
  change element ∈ p.asIdeal ↔ evaluation p L (algebraMap R _ element) = 0
  rw [evaluation_algebraMap, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]

/-- The etale point realizing the given finite separable extension. -/
noncomputable def etalePoint : PrimeSpectrum.EtalePoint.{u, u} p :=
  PrimeSpectrum.EtalePoint.of (point p L) (point_over p L)

noncomputable local instance : Algebra k (etalePoint p L).point.asIdeal.ResidueField :=
  (etalePoint p L).residueFieldAlgebra

/-- The forward residue map is the localization lift of evaluation. -/
noncomputable def residueForwardRingHom : (etalePoint p L).point.asIdeal.ResidueField →+* L :=
  Ideal.ResidueField.lift (etalePoint p L).point.asIdeal (evaluation p L)
    (by intro element member; exact member)
    (by
      intro element outside
      change IsUnit (evaluation p L element)
      exact isUnit_iff_ne_zero.mpr outside)

theorem residueForward_commutes (element : k) :
    residueForwardRingHom p L
      (algebraMap k (etalePoint p L).point.asIdeal.ResidueField element) =
        algebraMap k L element := by
  have maps_equal :
      (residueForwardRingHom p L).comp (etalePoint p L).residueFieldMap = algebraMap k L := by
    apply Ideal.ResidueField.ringHom_ext
    ext base
    change residueForwardRingHom p L
      (Ideal.ResidueField.map p.asIdeal (etalePoint p L).point.asIdeal
        (algebraMap R (standardPair p L).Ring) (point_over p L) (algebraMap R k base)) = _
    rw [Ideal.ResidueField.map_algebraMap, residueForwardRingHom,
      Ideal.ResidueField.lift_algebraMap]
    exact evaluation_algebraMap p L base
  exact DFunLike.congr_fun maps_equal element

/-- The evaluation-induced residue algebra map. -/
noncomputable def residueForward : (etalePoint p L).point.asIdeal.ResidueField →ₐ[k] L where
  __ := residueForwardRingHom p L
  commutes' := residueForward_commutes p L

/-- The image of the polynomial generator in the constructed residue field. -/
noncomputable def residueGenerator : (etalePoint p L).point.asIdeal.ResidueField :=
  algebraMap (standardPair p L).Ring (point p L).asIdeal.ResidueField (standardPair p L).X

set_option backward.isDefEq.respectTransparency false in
theorem residueForward_generator :
    residueForward p L (residueGenerator p L) = (scaledPowerBasis p L).gen := by
  simp [residueForward, residueForwardRingHom, residueGenerator, etalePoint,
    PrimeSpectrum.EtalePoint.of, evaluation_X]

theorem residueGenerator_isRoot :
    aeval (residueGenerator p L) (minpoly k (scaledPowerBasis p L).gen) = 0 := by
  apply (residueForward p L).injective
  change residueForward p L
    (aeval (residueGenerator p L) (minpoly k (scaledPowerBasis p L).gen)) = residueForward p L 0
  rw [map_zero, ← aeval_algHom_apply (residueForward p L), residueForward_generator, minpoly.aeval]

/-- The backward map is evaluation on the explicit scaled power basis. -/
noncomputable def residueBackward : L →ₐ[k] (etalePoint p L).point.asIdeal.ResidueField :=
  (scaledPowerBasis p L).lift (residueGenerator p L) (residueGenerator_isRoot p L)

theorem residueBackward_generator :
    residueBackward p L (scaledPowerBasis p L).gen = residueGenerator p L :=
  (scaledPowerBasis p L).lift_gen _ _

theorem residueForward_comp_backward :
    (residueForward p L).comp (residueBackward p L) = AlgHom.id k L := by
  apply (scaledPowerBasis p L).algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply, residueBackward_generator,
    residueForward_generator]

theorem residueBackward_comp_forward :
    (residueBackward p L).comp (residueForward p L) =
      AlgHom.id k (etalePoint p L).point.asIdeal.ResidueField := by
  ext element
  apply (residueForward p L).injective
  exact DFunLike.congr_fun (residueForward_comp_backward p L) (residueForward p L element)

/-- The explicit residue-field equivalence, using the two constructed maps. -/
noncomputable def residueEquiv : (etalePoint p L).point.asIdeal.ResidueField ≃ₐ[k] L :=
  AlgEquiv.ofAlgHom (residueForward p L) (residueBackward p L)
    (residueForward_comp_backward p L) (residueBackward_comp_forward p L)

end FiniteSeparableRealization

/-- Every finite separable extension of the residue field at a prime is the
residue field of a point on an etale algebra over the base ring. -/
@[stacks 00UD "etale point realizing a finite separable residue extension"]
theorem exists_with_residueFieldEquiv
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (L : Type v) [Field L] [Algebra p.asIdeal.ResidueField L]
    [FiniteDimensional p.asIdeal.ResidueField L]
    [Algebra.IsSeparable p.asIdeal.ResidueField L] :
    ∃ U : PrimeSpectrum.EtalePoint.{u, u} p,
      letI : Algebra p.asIdeal.ResidueField U.point.asIdeal.ResidueField :=
        U.residueFieldAlgebra
      Nonempty (U.point.asIdeal.ResidueField ≃ₐ[p.asIdeal.ResidueField] L) :=
  ⟨FiniteSeparableRealization.etalePoint p L, ⟨FiniteSeparableRealization.residueEquiv p L⟩⟩

end PrimeSpectrum.EtalePoint
