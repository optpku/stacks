module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import ReasLib.NumberTheory.Padics.Localization
public import ReasLib.RingTheory.DividedPowers.Padic
public import ReasLib.RingTheory.DividedPowers.Prime.Characterization
public import ReasLib.RingTheory.DividedPowers.Thickening

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section

open DividedPowers Function

namespace Crystalline.SquaredOrigin

private theorem natCast_eq_zero_of_zmod_algebra (p : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod p) A] : (p : A) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (algebraMap (ZMod p) A) (ZMod.natCast_self p)

/-- Coordinates on `𝔽_p[x, y] / (x², xy, y²)`. -/
inductive Coord where
  | x
  | y
  deriving DecidableEq

/-- Coordinates on the witness algebra `B`, including the kernel generators `u` and `v`. -/
inductive WitnessVar where
  | x
  | y
  | u
  | v
  deriving DecidableEq

/-- The ideal `(x², xy, y²)` in `𝔽_p[x, y]`. -/
def coordinateIdeal (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial Coord (ZMod p)) :=
  Ideal.span
    ({MvPolynomial.X Coord.x ^ 2,
      MvPolynomial.X Coord.x * MvPolynomial.X Coord.y,
      MvPolynomial.X Coord.y ^ 2} : Set (MvPolynomial Coord (ZMod p)))

/-- The coordinate ring `C = 𝔽_p[x, y] / (x², xy, y²)`. -/
abbrev coordinateRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial Coord (ZMod p) ⧸ coordinateIdeal p

/-- The polynomial ring `P = ℤ_[p][x, y]`. -/
abbrev polynomialRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial Coord ℤ_[p]

/-- The divided-power ideal `(p) ⊂ ℤ_[p]`. -/
abbrev padicIdeal (p : ℕ) [Fact p.Prime] : Ideal ℤ_[p] :=
  Ideal.span {(p : ℤ_[p])}

/-- The presentation ideal `J = (x², xy, y², p) ⊂ P`. -/
def presentationIdeal (p : ℕ) [Fact p.Prime] : Ideal (polynomialRing p) :=
  Ideal.span
    ({MvPolynomial.X Coord.x ^ 2,
      MvPolynomial.X Coord.x * MvPolynomial.X Coord.y,
      MvPolynomial.X Coord.y ^ 2,
      (p : polynomialRing p)} : Set (polynomialRing p))

/-- The presentation `P → C`, reducing coefficients modulo `p` and quotienting by `(x², xy, y²)`. -/
def presentation (p : ℕ) [Fact p.Prime] : polynomialRing p →ₐ[ℤ_[p]] coordinateRing p :=
  (Ideal.Quotient.mkₐ ℤ_[p] (coordinateIdeal p)).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId ℤ_[p] (ZMod p)))

/-- The presentation sends a coordinate to its image in `C`. -/
theorem presentation_X (p : ℕ) [Fact p.Prime] (i : Coord) :
    presentation p (MvPolynomial.X i) =
      Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X i) := by
  simp [presentation]

/-- The presentation `P → C` is surjective. -/
theorem presentation_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (presentation p) := by
  exact Ideal.Quotient.mk_surjective.comp
    (MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _))

/-- The kernel of the presentation is `J = (x², xy, y², p)`. -/
theorem ker_presentation (p : ℕ) [Fact p.Prime] :
    RingHom.ker (presentation p).toRingHom = presentationIdeal p := by
  let φ : polynomialRing p →+* MvPolynomial Coord (ZMod p) := MvPolynomial.map PadicInt.toZMod
  have hφ : Function.Surjective φ :=
    MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)
  have hcoeff : ∀ a : ℤ_[p], PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
    intro a
    change a ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hker : RingHom.ker φ = Ideal.span {(p : polynomialRing p)} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact (MvPolynomial.C_dvd_iff_map_hom_eq_zero PadicInt.toZMod (p : ℤ_[p]) hcoeff f).symm
  have hmap : Ideal.map φ (presentationIdeal p) = coordinateIdeal p := by
    simp [φ, presentationIdeal, coordinateIdeal, Ideal.map_span,
      Set.image_insert_eq, Set.image_singleton, CharP.cast_eq_zero]
    simp only [Ideal.span_insert, Ideal.span_singleton_zero, sup_bot_eq]
  have hle : RingHom.ker φ ≤ presentationIdeal p := by
    rw [hker]
    apply Ideal.span_le.mpr
    intro f hf
    rcases Set.mem_singleton_iff.mp hf with rfl
    exact Ideal.subset_span (by simp)
  have hpres : (presentation p).toRingHom = (Ideal.Quotient.mk (coordinateIdeal p)).comp φ := rfl
  rw [hpres, ← RingHom.comap_ker, Ideal.mk_ker, ← hmap,
    Ideal.comap_map_of_surjective φ hφ]
  exact sup_eq_left.mpr hle

/-- The image of `(p) ⊂ ℤ_[p]` lies in `J`. -/
theorem primeMap_le (p : ℕ) [Fact p.Prime] :
    Ideal.map (algebraMap ℤ_[p] (polynomialRing p)) (padicIdeal p) ≤ presentationIdeal p := by
  rw [padicIdeal, Ideal.map_span, Set.image_singleton, map_natCast]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))

/-- The integer `p` is nilpotent on `C`. -/
theorem coordinate_p_nilpotent (p : ℕ) [Fact p.Prime] :
    IsNilpotent (p : coordinateRing p) := by
  have hp := natCast_eq_zero_of_zmod_algebra p (coordinateRing p)
  exact ⟨1, by simpa using hp⟩

/-- The image of `(p)` in `C` is zero. -/
theorem coordinate_prime_bot (p : ℕ) [Fact p.Prime] :
    Ideal.map (algebraMap ℤ_[p] (coordinateRing p)) (padicIdeal p) =
      (⊥ : Ideal (coordinateRing p)) := by
  rw [padicIdeal, Ideal.map_span, Set.image_singleton, map_natCast,
    natCast_eq_zero_of_zmod_algebra p (coordinateRing p), Ideal.span_singleton_zero]

/-- The ideal of relations defining the witness ring `B`. `uv` is not a relation. -/
def witnessIdeal (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial WitnessVar (ZMod p)) :=
  Ideal.span
    ({MvPolynomial.X WitnessVar.x ^ 3,
      MvPolynomial.X WitnessVar.x ^ 2 * MvPolynomial.X WitnessVar.y,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.y ^ 2,
      MvPolynomial.X WitnessVar.y ^ 3,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.u,
      MvPolynomial.X WitnessVar.y * MvPolynomial.X WitnessVar.u,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.v,
      MvPolynomial.X WitnessVar.y * MvPolynomial.X WitnessVar.v,
      MvPolynomial.X WitnessVar.u ^ 2,
      MvPolynomial.X WitnessVar.v ^ 2} : Set (MvPolynomial WitnessVar (ZMod p)))

/-- The witness ring `B = 𝔽_p[x, y, u, v] / (x³, x²y, xy², y³, xu, yu, xv, yv, u², v²)`. -/
abbrev witnessRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial WitnessVar (ZMod p) ⧸ witnessIdeal p

/-- The image of a witness coordinate in `B`. -/
def witnessGen (p : ℕ) [Fact p.Prime] (i : WitnessVar) : witnessRing p :=
  Ideal.Quotient.mk (witnessIdeal p) (MvPolynomial.X i)

/-- The product `uv` in `B`. -/
def witnessUv (p : ℕ) [Fact p.Prime] : witnessRing p :=
  witnessGen p WitnessVar.u * witnessGen p WitnessVar.v

/-- The relations do not change the coefficients used by the prime operation or that of `uv`. -/
private theorem witnessIdeal_coeff_eq_zero (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial WitnessVar (ZMod p)) (hf : f ∈ witnessIdeal p)
    (m : WitnessVar →₀ ℕ)
    (hm : m ∈ ({Finsupp.single WitnessVar.x 2, Finsupp.single WitnessVar.y 2,
      Finsupp.single WitnessVar.u 1, Finsupp.single WitnessVar.v 1,
      Finsupp.single WitnessVar.u 1 + Finsupp.single WitnessVar.v 1} : Set (WitnessVar →₀ ℕ))) :
    f.coeff m = 0 := by
  classical
  have hi : witnessIdeal p = Ideal.span ((fun n ↦ MvPolynomial.monomial n (1 : ZMod p)) ''
      ({Finsupp.single WitnessVar.x 3,
        Finsupp.single WitnessVar.x 2 + Finsupp.single WitnessVar.y 1,
        Finsupp.single WitnessVar.x 1 + Finsupp.single WitnessVar.y 2,
        Finsupp.single WitnessVar.y 3,
        Finsupp.single WitnessVar.x 1 + Finsupp.single WitnessVar.u 1,
        Finsupp.single WitnessVar.y 1 + Finsupp.single WitnessVar.u 1,
        Finsupp.single WitnessVar.x 1 + Finsupp.single WitnessVar.v 1,
        Finsupp.single WitnessVar.y 1 + Finsupp.single WitnessVar.v 1,
        Finsupp.single WitnessVar.u 2, Finsupp.single WitnessVar.v 2} : Set (WitnessVar →₀ ℕ))) := by
    simp only [witnessIdeal, Set.image_insert_eq, Set.image_singleton,
      MvPolynomial.X_pow_eq_monomial]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [hi] at hf
  by_contra hc
  obtain ⟨n, hn, hnm⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp hf m
    (MvPolynomial.mem_support_iff.mpr hc)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn hm
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    first
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm WitnessVar.x)
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm WitnessVar.y)
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm WitnessVar.u)
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm WitnessVar.v)

/-- The class of `uv` is nonzero in `B`. -/
theorem witnessUv_ne_zero (p : ℕ) [Fact p.Prime] : witnessUv p ≠ 0 := by
  intro h
  have hf : (MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v :
      MvPolynomial WitnessVar (ZMod p)) ∈ witnessIdeal p := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [witnessUv, witnessGen] using h
  have hc := witnessIdeal_coeff_eq_zero p _ hf
    (Finsupp.single WitnessVar.u 1 + Finsupp.single WitnessVar.v 1) (by simp)
  simpa [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial] using hc

/-- Images of the witness variables in `C`: `x` and `y` are preserved and `u`, `v` go to zero. -/
def witnessVarImage (p : ℕ) [Fact p.Prime] : WitnessVar → coordinateRing p
  | WitnessVar.x => Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x)
  | WitnessVar.y => Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y)
  | WitnessVar.u => 0
  | WitnessVar.v => 0

/-- The polynomial-level map `𝔽_p[x, y, u, v] → C` before quotienting by the relations of `B`. -/
def witnessPolynomialToCoordinate (p : ℕ) [Fact p.Prime] :
    MvPolynomial WitnessVar (ZMod p) →ₐ[ZMod p] coordinateRing p :=
  MvPolynomial.aeval (witnessVarImage p)

/-- On variables, `witnessPolynomialToCoordinate` is `witnessVarImage`. -/
theorem witnessPolynomialToCoordinate_X (p : ℕ) [Fact p.Prime] (i : WitnessVar) :
    witnessPolynomialToCoordinate p (MvPolynomial.X i) = witnessVarImage p i := by
  exact MvPolynomial.aeval_X _ _

/-- The kernel condition needed to descend `witnessPolynomialToCoordinate` to `B`. -/
theorem witnessPolynomialToCoordinate_mem_ideal (p : ℕ) [Fact p.Prime]
    (a : MvPolynomial WitnessVar (ZMod p)) (ha : a ∈ witnessIdeal p) :
    witnessPolynomialToCoordinate p a = 0 := by
  have hx : (Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hy : (Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hx3 : (Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x)) ^ 3 = 0 := by
    rw [pow_succ, hx, zero_mul]
  have hy3 : (Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y)) ^ 3 = 0 := by
    rw [pow_succ, hy, zero_mul]
  have hle : witnessIdeal p ≤ RingHom.ker (witnessPolynomialToCoordinate p).toRingHom := by
    rw [witnessIdeal, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [RingHom.mem_ker, witnessPolynomialToCoordinate, witnessVarImage, hx, hy, hx3, hy3]
  exact hle ha

/-- The surjection `B → C` sending `x, y` to themselves and `u, v` to zero. -/
def witnessToCoordinate (p : ℕ) [Fact p.Prime] : witnessRing p →+* coordinateRing p :=
  Ideal.Quotient.lift (witnessIdeal p) (witnessPolynomialToCoordinate p).toRingHom
    (witnessPolynomialToCoordinate_mem_ideal p)

/-- `witnessToCoordinate` descends `witnessPolynomialToCoordinate`. -/
theorem witnessToCoordinate_mk (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial WitnessVar (ZMod p)) :
    witnessToCoordinate p (Ideal.Quotient.mk (witnessIdeal p) f) =
      witnessPolynomialToCoordinate p f := rfl

/-- The surjection `B → C` is surjective. -/
theorem witnessToCoordinate_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (witnessToCoordinate p) := by
  let j : Coord → WitnessVar
    | .x => .x
    | .y => .y
  have hcomp : (witnessPolynomialToCoordinate p).comp (MvPolynomial.rename j) =
      Ideal.Quotient.mkₐ (ZMod p) (coordinateIdeal p) := by
    ext i
    cases i <;> simp [witnessPolynomialToCoordinate, witnessVarImage, j]
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk (witnessIdeal p) (MvPolynomial.rename j f), ?_⟩
  rw [witnessToCoordinate_mk]
  exact DFunLike.congr_fun hcomp f

/-- Inclusion of the two polynomial coordinates into the four witness variables. -/
def coordToWitness : Coord → WitnessVar
  | Coord.x => WitnessVar.x
  | Coord.y => WitnessVar.y

/-- The obvious map `P → B`, reducing coefficients modulo `p` and sending `x, y` to themselves. -/
def polynomialToWitness (p : ℕ) [Fact p.Prime] : polynomialRing p →+* witnessRing p :=
  (Ideal.Quotient.mk (witnessIdeal p)).comp
    ((MvPolynomial.rename coordToWitness).toRingHom.comp
      (MvPolynomial.map PadicInt.toZMod))

/-- `polynomialToWitness` sends a coordinate to its class in `B`. -/
theorem polynomialToWitness_X (p : ℕ) [Fact p.Prime] (i : Coord) :
    polynomialToWitness p (MvPolynomial.X i) = witnessGen p (coordToWitness i) := by
  simp [polynomialToWitness, witnessGen]

/-- The prime operation on representatives reads the quadratic coefficients and, at `p = 2`,
adds the product of the linear `u` and `v` coefficients times `uv`. -/
def preDpow (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial WitnessVar (ZMod p)) : MvPolynomial WitnessVar (ZMod p) :=
  MvPolynomial.C ((f.coeff (Finsupp.single WitnessVar.x 2)) ^ p) * MvPolynomial.X WitnessVar.u +
    MvPolynomial.C ((f.coeff (Finsupp.single WitnessVar.y 2)) ^ p) * MvPolynomial.X WitnessVar.v +
    if p = 2 then
      MvPolynomial.C (f.coeff (Finsupp.single WitnessVar.u 1) *
        f.coeff (Finsupp.single WitnessVar.v 1)) *
          MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v
    else 0

/-- The prime operation on polynomial representatives is independent of representatives
modulo the witness ideal. -/
theorem preDpow_quotient_eq (p : ℕ) [Fact p.Prime]
    (f g : MvPolynomial WitnessVar (ZMod p))
    (hfg : Ideal.Quotient.mk (witnessIdeal p) f = Ideal.Quotient.mk (witnessIdeal p) g) :
    Ideal.Quotient.mk (witnessIdeal p) (preDpow p f) =
      Ideal.Quotient.mk (witnessIdeal p) (preDpow p g) := by
  have hm := Ideal.Quotient.eq.mp hfg
  have hc : ∀ m ∈ ({Finsupp.single WitnessVar.x 2, Finsupp.single WitnessVar.y 2,
      Finsupp.single WitnessVar.u 1, Finsupp.single WitnessVar.v 1,
      Finsupp.single WitnessVar.u 1 + Finsupp.single WitnessVar.v 1} : Set (WitnessVar →₀ ℕ)),
      f.coeff m = g.coeff m := by
    intro m hmem
    have h := witnessIdeal_coeff_eq_zero p (f - g) hm m hmem
    exact sub_eq_zero.mp (by simpa using h)
  have hx := hc (Finsupp.single WitnessVar.x 2) (by simp)
  have hy := hc (Finsupp.single WitnessVar.y 2) (by simp)
  have hu := hc (Finsupp.single WitnessVar.u 1) (by simp)
  have hv := hc (Finsupp.single WitnessVar.v 1) (by simp)
  simp only [preDpow, hx, hy, hu, hv]

/-- The image of `preDpow` of a kernel representative remains in `ker(B → C)`. -/
theorem preDpow_mem_ker (p : ℕ) [Fact p.Prime]
    (z : RingHom.ker (witnessToCoordinate p)) :
    Ideal.Quotient.mk (witnessIdeal p)
        (preDpow p (Quotient.out (z : witnessRing p))) ∈
      RingHom.ker (witnessToCoordinate p) := by
  change witnessToCoordinate p _ = 0
  rw [witnessToCoordinate_mk]
  simp only [preDpow]
  split_ifs <;> simp [witnessPolynomialToCoordinate, witnessVarImage]

/-- The prime divided-power operation `δ_p` on `K = ker(B → C)`. -/
def witnessDpowPrime (p : ℕ) [Fact p.Prime]
    (z : RingHom.ker (witnessToCoordinate p)) : RingHom.ker (witnessToCoordinate p) :=
  ⟨Ideal.Quotient.mk (witnessIdeal p)
      (preDpow p (Quotient.out (z : witnessRing p))),
    preDpow_mem_ker p z⟩

/-- On `ax² + bxy + cy² + du + ev + fuv`, the prime operation is
`a^p u + c^p v`, with the additional term `de uv` exactly when `p = 2`. -/
theorem witnessDpowPrime_normalForm (p : ℕ) [Fact p.Prime]
    (a b c d e f : ZMod p) (z : RingHom.ker (witnessToCoordinate p))
    (hz : (z : witnessRing p) =
      Ideal.Quotient.mk (witnessIdeal p)
        (MvPolynomial.C a * MvPolynomial.X WitnessVar.x ^ 2 +
          MvPolynomial.C b * MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.y +
          MvPolynomial.C c * MvPolynomial.X WitnessVar.y ^ 2 +
          MvPolynomial.C d * MvPolynomial.X WitnessVar.u +
          MvPolynomial.C e * MvPolynomial.X WitnessVar.v +
          MvPolynomial.C f * MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v)) :
    (witnessDpowPrime p z : witnessRing p) =
      Ideal.Quotient.mk (witnessIdeal p)
        (MvPolynomial.C (a ^ p) * MvPolynomial.X WitnessVar.u +
          MvPolynomial.C (c ^ p) * MvPolynomial.X WitnessVar.v +
          if p = 2 then MvPolynomial.C (d * e) *
            MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v else 0) := by
  change Ideal.Quotient.mk (witnessIdeal p) (preDpow p (Quotient.out (z : witnessRing p))) = _
  rw [preDpow_quotient_eq p _ _ ((Ideal.Quotient.mk_out _).trans hz)]
  congr 1
  simp [preDpow, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_single_X_pow,
    ← Finsupp.single_tsub]

private theorem witness_relations (p : ℕ) [Fact p.Prime] :
    witnessGen p .x ^ 3 = 0 ∧
    witnessGen p .x ^ 2 * witnessGen p .y = 0 ∧
    witnessGen p .x * witnessGen p .y ^ 2 = 0 ∧
    witnessGen p .y ^ 3 = 0 ∧
    witnessGen p .x * witnessGen p .u = 0 ∧
    witnessGen p .y * witnessGen p .u = 0 ∧
    witnessGen p .x * witnessGen p .v = 0 ∧
    witnessGen p .y * witnessGen p .v = 0 ∧
    witnessGen p .u ^ 2 = 0 ∧ witnessGen p .v ^ 2 = 0 := by
  have h (f : MvPolynomial WitnessVar (ZMod p)) (hf : f ∈ witnessIdeal p) :
      Ideal.Quotient.mk (witnessIdeal p) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  repeat' constructor
  all_goals
    simp only [witnessGen, ← map_pow, ← map_mul]
    apply h
    apply Ideal.subset_span
    simp

private def witnessForm (p : ℕ) [Fact p.Prime] (a b c d e f g h i : ZMod p) :
    witnessRing p :=
  algebraMap (ZMod p) (witnessRing p) a +
  algebraMap (ZMod p) (witnessRing p) b * witnessGen p .x +
  algebraMap (ZMod p) (witnessRing p) c * witnessGen p .y +
  algebraMap (ZMod p) (witnessRing p) d * witnessGen p .x ^ 2 +
  algebraMap (ZMod p) (witnessRing p) e * witnessGen p .x * witnessGen p .y +
  algebraMap (ZMod p) (witnessRing p) f * witnessGen p .y ^ 2 +
  algebraMap (ZMod p) (witnessRing p) g * witnessGen p .u +
  algebraMap (ZMod p) (witnessRing p) h * witnessGen p .v +
  algebraMap (ZMod p) (witnessRing p) i * witnessGen p .u * witnessGen p .v

private theorem witnessForm_mul_x (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i * witnessGen p .x =
      witnessForm p 0 a 0 b c 0 0 0 0 := by
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  simp only [witnessForm, map_zero, zero_mul, add_zero, zero_add]
  linear_combination
    algebraMap (ZMod p) (witnessRing p) d * hx3 +
    algebraMap (ZMod p) (witnessRing p) e * hx2y +
    algebraMap (ZMod p) (witnessRing p) f * hxy2 +
    algebraMap (ZMod p) (witnessRing p) g * hxu +
    algebraMap (ZMod p) (witnessRing p) h * hxv +
    algebraMap (ZMod p) (witnessRing p) i * witnessGen p .v * hxu

private theorem witnessForm_mul_y (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i * witnessGen p .y =
      witnessForm p 0 0 a 0 b c 0 0 0 := by
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  simp only [witnessForm, map_zero, zero_mul, add_zero, zero_add]
  linear_combination
    algebraMap (ZMod p) (witnessRing p) d * hx2y +
    algebraMap (ZMod p) (witnessRing p) e * hxy2 +
    algebraMap (ZMod p) (witnessRing p) f * hy3 +
    algebraMap (ZMod p) (witnessRing p) g * hyu +
    algebraMap (ZMod p) (witnessRing p) h * hyv +
    algebraMap (ZMod p) (witnessRing p) i * witnessGen p .v * hyu

private theorem witnessForm_mul_u (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i * witnessGen p .u =
      witnessForm p 0 0 0 0 0 0 a 0 h := by
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  simp only [witnessForm, map_zero, zero_mul, add_zero, zero_add]
  linear_combination
    (algebraMap (ZMod p) (witnessRing p) b +
    algebraMap (ZMod p) (witnessRing p) d * witnessGen p .x +
    algebraMap (ZMod p) (witnessRing p) e * witnessGen p .y) * hxu +
    (algebraMap (ZMod p) (witnessRing p) c +
    algebraMap (ZMod p) (witnessRing p) f * witnessGen p .y) * hyu +
    (algebraMap (ZMod p) (witnessRing p) g +
    algebraMap (ZMod p) (witnessRing p) i * witnessGen p .v) * hu2

private theorem witnessForm_mul_v (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i * witnessGen p .v =
      witnessForm p 0 0 0 0 0 0 0 a g := by
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  simp only [witnessForm, map_zero, zero_mul, add_zero, zero_add]
  linear_combination
    (algebraMap (ZMod p) (witnessRing p) b +
    algebraMap (ZMod p) (witnessRing p) d * witnessGen p .x +
    algebraMap (ZMod p) (witnessRing p) e * witnessGen p .y) * hxv +
    (algebraMap (ZMod p) (witnessRing p) c +
    algebraMap (ZMod p) (witnessRing p) f * witnessGen p .y) * hyv +
    (algebraMap (ZMod p) (witnessRing p) h +
    algebraMap (ZMod p) (witnessRing p) i * witnessGen p .u) * hv2


private theorem witness_C (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    algebraMap (ZMod p) (witnessRing p) a =
      Ideal.Quotient.mk (witnessIdeal p) (MvPolynomial.C a) := rfl

private theorem witnessToCoordinate_C (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    witnessToCoordinate p (algebraMap (ZMod p) (witnessRing p) a) =
      Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.C a) := by
  rw [witness_C, witnessToCoordinate_mk]
  exact (witnessPolynomialToCoordinate p).commutes a

private theorem witnessToCoordinate_gen (p : ℕ) [Fact p.Prime] (i : WitnessVar) :
    witnessToCoordinate p (witnessGen p i) = witnessVarImage p i := by
  exact witnessPolynomialToCoordinate_X p i

private theorem witnessForm_exists (p : ℕ) [Fact p.Prime] (z : witnessRing p) :
    ∃ a b c d e f g h i, z = witnessForm p a b c d e f g h i := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction z using MvPolynomial.induction_on with
  | C a =>
    exact ⟨a, 0, 0, 0, 0, 0, 0, 0, 0, by simp [witnessForm, witness_C]⟩
  | add z w hz hw =>
    obtain ⟨a, b, c, d, e, f, g, h, i, hz⟩ := hz
    obtain ⟨a', b', c', d', e', f', g', h', i', hw⟩ := hw
    refine ⟨a+a', b+b', c+c', d+d', e+e', f+f', g+g', h+h', i+i', ?_⟩
    rw [map_add, hz, hw]
    simp only [witnessForm, map_add]
    ring
  | mul_X z n hz =>
    obtain ⟨a, b, c, d, e, f, g, h, i, hz⟩ := hz
    rw [map_mul, hz]
    change ∃ a' b' c' d' e' f' g' h' i',
      witnessForm p a b c d e f g h i * witnessGen p n =
        witnessForm p a' b' c' d' e' f' g' h' i'
    cases n with
    | x => exact ⟨0, a, 0, b, c, 0, 0, 0, 0, witnessForm_mul_x p a b c d e f g h i⟩
    | y => exact ⟨0, 0, a, 0, b, c, 0, 0, 0, witnessForm_mul_y p a b c d e f g h i⟩
    | u => exact ⟨0, 0, 0, 0, 0, 0, a, 0, h, witnessForm_mul_u p a b c d e f g h i⟩
    | v => exact ⟨0, 0, 0, 0, 0, 0, 0, a, g, witnessForm_mul_v p a b c d e f g h i⟩

private theorem coordinateIdeal_low_coeff (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial Coord (ZMod p)) (hf : f ∈ coordinateIdeal p)
    (m : Coord →₀ ℕ)
    (hm : m ∈ ({0, Finsupp.single Coord.x 1, Finsupp.single Coord.y 1} :
      Set (Coord →₀ ℕ))) : f.coeff m = 0 := by
  classical
  have hi : coordinateIdeal p = Ideal.span ((fun n ↦ MvPolynomial.monomial n (1 : ZMod p)) ''
      ({Finsupp.single Coord.x 2,
        Finsupp.single Coord.x 1 + Finsupp.single Coord.y 1,
        Finsupp.single Coord.y 2} : Set (Coord →₀ ℕ))) := by
    simp only [coordinateIdeal, Set.image_insert_eq, Set.image_singleton,
      MvPolynomial.X_pow_eq_monomial]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [hi] at hf
  by_contra hc
  obtain ⟨n, hn, hnm⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp hf m
    (MvPolynomial.mem_support_iff.mpr hc)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn hm
  rcases hn with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
    first
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm Coord.x)
    | simpa [Finsupp.single_apply] using (Finsupp.le_def.mp hnm Coord.y)

private theorem witnessForm_low_zero (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p)
    (hzero : witnessToCoordinate p (witnessForm p a b c d e f g h i) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx : Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hy : Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hxy : Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x) *
      Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hlow : Ideal.Quotient.mk (coordinateIdeal p)
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X Coord.x +
        MvPolynomial.C c * MvPolynomial.X Coord.y) = 0 := by
    simp only [witnessForm, map_add, map_mul, map_pow,
      witnessToCoordinate_C, witnessToCoordinate_gen, witnessVarImage] at hzero
    simpa [hx, hy, mul_assoc, hxy] using hzero
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hlow
  have ha := coordinateIdeal_low_coeff p _ hmem 0 (by simp)
  have hb := coordinateIdeal_low_coeff p _ hmem (Finsupp.single Coord.x 1) (by simp)
  have hc := coordinateIdeal_low_coeff p _ hmem (Finsupp.single Coord.y 1) (by simp)
  have hx0 : (0 : Coord →₀ ℕ) ≠ Finsupp.single Coord.x 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr (by decide))
  have hy0 : (0 : Coord →₀ ℕ) ≠ Finsupp.single Coord.y 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr (by decide))
  refine ⟨?_, ?_, ?_⟩
  · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hx0, hy0,
      Finsupp.single_eq_single_iff] using ha
  · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hx0, hy0,
      Finsupp.single_eq_single_iff] using hb
  · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hx0, hy0,
      Finsupp.single_eq_single_iff] using hc

private theorem witnessKernelForm_exists (p : ℕ) [Fact p.Prime]
    (z : RingHom.ker (witnessToCoordinate p)) :
    ∃ a b c d e f, (z : witnessRing p) = witnessForm p 0 0 0 a b c d e f := by
  obtain ⟨a, b, c, d, e, f, g, h, i, hz⟩ := witnessForm_exists p z
  have hzero := z.property
  change witnessToCoordinate p (z : witnessRing p) = 0 at hzero
  rw [hz] at hzero
  obtain ⟨ha, hb, hc⟩ := witnessForm_low_zero p a b c d e f g h i hzero
  rw [ha, hb, hc] at hz
  exact ⟨d, e, f, g, h, i, hz⟩

private theorem witnessKernelForm_mul (p : ℕ) [Fact p.Prime]
    (a b c d e f A B C D E F G H I : ZMod p) :
    witnessForm p 0 0 0 a b c d e f * witnessForm p A B C D E F G H I =
      witnessForm p 0 0 0 (a*A) (b*A) (c*A) (d*A) (e*A) (f*A+e*G+d*H) := by
  let z := witnessForm p 0 0 0 a b c d e f
  have hx : z * witnessGen p .x = 0 := by
    simpa [z, witnessForm] using witnessForm_mul_x p 0 0 0 a b c d e f
  have hy : z * witnessGen p .y = 0 := by
    simpa [z, witnessForm] using witnessForm_mul_y p 0 0 0 a b c d e f
  have hu : z * witnessGen p .u =
      algebraMap (ZMod p) (witnessRing p) e * witnessGen p .u * witnessGen p .v := by
    simpa [z, witnessForm] using witnessForm_mul_u p 0 0 0 a b c d e f
  have hv : z * witnessGen p .v =
      algebraMap (ZMod p) (witnessRing p) d * witnessGen p .u * witnessGen p .v := by
    simpa [z, witnessForm] using witnessForm_mul_v p 0 0 0 a b c d e f
  have huv : z * witnessGen p .u * witnessGen p .v = 0 := by
    rw [hu]
    obtain ⟨_, _, _, _, _, _, _, _, _, hv2⟩ := witness_relations p
    linear_combination algebraMap (ZMod p) (witnessRing p) e * witnessGen p .u * hv2
  have hxx : z * witnessGen p .x ^ 2 = 0 := by
    rw [pow_two, ← mul_assoc, hx, zero_mul]
  have hyy : z * witnessGen p .y ^ 2 = 0 := by
    rw [pow_two, ← mul_assoc, hy, zero_mul]
  have hxy : z * (witnessGen p .x * witnessGen p .y) = 0 := by
    rw [← mul_assoc, hx, zero_mul]
  have huv' : z * (witnessGen p .u * witnessGen p .v) = 0 := by
    simpa only [mul_assoc] using huv
  have hm (r : ZMod p) (q : witnessRing p) :
      z * (algebraMap (ZMod p) (witnessRing p) r * q) =
        algebraMap (ZMod p) (witnessRing p) r * (z*q) := by ring
  change z * witnessForm p A B C D E F G H I = _
  conv_lhs => arg 2; unfold witnessForm
  simp only [mul_add, mul_assoc, hm, hx, hy, hxx, hyy, hxy, hu, hv, huv', mul_zero]
  simp only [z, witnessForm, map_add, map_mul, map_zero, zero_mul, zero_add, add_zero]
  ring

private theorem witnessDpowPrime_form (p : ℕ) [Fact p.Prime]
    (a b c d e f : ZMod p) (z : RingHom.ker (witnessToCoordinate p))
    (hz : (z : witnessRing p) = witnessForm p 0 0 0 a b c d e f) :
    (witnessDpowPrime p z : witnessRing p) =
      witnessForm p 0 0 0 0 0 0 a c (if p = 2 then d*e else 0) := by
  have hz' : (z : witnessRing p) =
      Ideal.Quotient.mk (witnessIdeal p)
        (MvPolynomial.C a * MvPolynomial.X WitnessVar.x ^ 2 +
          MvPolynomial.C b * MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.y +
          MvPolynomial.C c * MvPolynomial.X WitnessVar.y ^ 2 +
          MvPolynomial.C d * MvPolynomial.X WitnessVar.u +
          MvPolynomial.C e * MvPolynomial.X WitnessVar.v +
          MvPolynomial.C f * MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v) := by
    simpa [witnessForm, witnessGen, witness_C] using hz
  simpa [witnessForm, witnessGen, witness_C, ZMod.pow_card, apply_ite] using
    witnessDpowPrime_normalForm p a b c d e f z hz'

private theorem witness_charP (p : ℕ) [Fact p.Prime] : CharP (witnessRing p) p := by
  letI := nontrivial_of_ne _ _ (witnessUv_ne_zero p)
  exact CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (witnessRing p)) p
    (Fact.out : p.Prime).ne_zero

private theorem pow_mul_zero {R : Type*} [CommRing R] {r s : R} (h : r * s = 0)
    {n : ℕ} (hn : 0 < n) : r ^ n * s = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ, mul_assoc, h, mul_zero]

private theorem witnessForm_pow_mul_u (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i ^ p * witnessGen p .u =
      algebraMap (ZMod p) (witnessRing p) a * witnessGen p .u := by
  letI := witness_charP p
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  have hp := (Fact.out : p.Prime).pos
  have hx := pow_mul_zero hxu hp
  have hy := pow_mul_zero hyu hp
  have hx2 := pow_mul_zero (show witnessGen p .x ^ 2 * witnessGen p .u = 0 by
    rw [pow_two, mul_assoc, hxu, mul_zero]) hp
  have hy2 := pow_mul_zero (show witnessGen p .y ^ 2 * witnessGen p .u = 0 by
    rw [pow_two, mul_assoc, hyu, mul_zero]) hp
  have hu := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hu2
  have hv := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hv2
  simp only [witnessForm, add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, add_mul]
  simp [mul_assoc, hx, hy, hx2, hy2, hu, hv]

private theorem witnessForm_pow_mul_v (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i : ZMod p) :
    witnessForm p a b c d e f g h i ^ p * witnessGen p .v =
      algebraMap (ZMod p) (witnessRing p) a * witnessGen p .v := by
  letI := witness_charP p
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  have hp := (Fact.out : p.Prime).pos
  have hx := pow_mul_zero hxv hp
  have hy := pow_mul_zero hyv hp
  have hx2 := pow_mul_zero (show witnessGen p .x ^ 2 * witnessGen p .v = 0 by
    rw [pow_two, mul_assoc, hxv, mul_zero]) hp
  have hy2 := pow_mul_zero (show witnessGen p .y ^ 2 * witnessGen p .v = 0 by
    rw [pow_two, mul_assoc, hyv, mul_zero]) hp
  have hu := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hu2
  have hv := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hv2
  simp only [witnessForm, add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, add_mul]
  simp [mul_assoc, hx, hy, hx2, hy2, hu, hv]

private theorem witnessKernel_pow (p : ℕ) [Fact p.Prime]
    (z : RingHom.ker (witnessToCoordinate p)) : (z : witnessRing p)^p = 0 := by
  letI := witness_charP p
  obtain ⟨a, b, c, d, e, f, hz⟩ := witnessKernelForm_exists p z
  obtain ⟨hx3, hx2y, hxy2, hy3, hxu, hyu, hxv, hyv, hu2, hv2⟩ := witness_relations p
  have hp := (Fact.out : p.Prime).two_le
  have hx2 : (witnessGen p .x ^ 2)^p = 0 := by
    apply pow_eq_zero_of_le hp
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by decide : 3 ≤ 2*2) hx3
  have hy2 : (witnessGen p .y ^ 2)^p = 0 := by
    apply pow_eq_zero_of_le hp
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by decide : 3 ≤ 2*2) hy3
  have hxy : witnessGen p .x ^ p * witnessGen p .y ^ p = 0 := by
    rw [← mul_pow]
    apply pow_eq_zero_of_le hp
    linear_combination witnessGen p .y * hx2y
  have hu := pow_eq_zero_of_le hp hu2
  have hv := pow_eq_zero_of_le hp hv2
  rw [hz]
  simp only [witnessForm, map_zero, zero_mul, zero_add]
  simp only [add_pow_char, mul_pow]
  simp [mul_assoc, hx2, hy2, hxy, hu, hv]

private theorem witnessKernel_triple (p : ℕ) [Fact p.Prime]
    (x y z : RingHom.ker (witnessToCoordinate p)) :
    (x : witnessRing p) * y * z = 0 := by
  obtain ⟨a, b, c, d, e, f, hx⟩ := witnessKernelForm_exists p x
  obtain ⟨a', b', c', d', e', f', hy⟩ := witnessKernelForm_exists p y
  obtain ⟨a'', b'', c'', d'', e'', f'', hz⟩ := witnessKernelForm_exists p z
  rw [hx, hy, hz, witnessKernelForm_mul, witnessKernelForm_mul]
  simp [witnessForm]

private theorem witness_correction (p : ℕ) [Fact p.Prime]
    (x y : RingHom.ker (witnessToCoordinate p)) :
    dpowPrimeAddCorrection p x y = if p = 2 then (x : witnessRing p) * y else 0 := by
  by_cases hp : p = 2
  · subst p
    norm_num [dpowPrimeAddCorrection, Finset.Nat.antidiagonal_succ,
      Finset.Nat.antidiagonal_zero]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    change (if 0 < i ∧ 0 < j then _ else _) = 0
    split_ifs with h
    · have hij := Finset.mem_antidiagonal.mp hij
      have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
      have hpow : (x : witnessRing p)^i * (y : witnessRing p)^j = 0 := by
        have hor : 2 ≤ i ∨ 2 ≤ j := by omega
        rcases hor with hi | hj
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
          obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h.2
          calc
            (x : witnessRing p)^(2+k) * (y : witnessRing p)^(1+l) =
                ((x : witnessRing p)*x*y) * ((x : witnessRing p)^k * (y : witnessRing p)^l) := by
              simp only [pow_add, pow_one, pow_two]; ring
            _ = 0 := by rw [witnessKernel_triple]; simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
          obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
          calc
            (x : witnessRing p)^(1+k) * (y : witnessRing p)^(2+l) =
                ((y : witnessRing p)*y*x) * ((x : witnessRing p)^k * (y : witnessRing p)^l) := by
              simp only [pow_add, pow_one, pow_two]; ring
            _ = 0 := by rw [witnessKernel_triple]; simp
      rw [mul_assoc, hpow, mul_zero]
    · rfl

private theorem witnessForm_add (p : ℕ) [Fact p.Prime]
    (a b c d e f g h i a' b' c' d' e' f' g' h' i' : ZMod p) :
    witnessForm p a b c d e f g h i + witnessForm p a' b' c' d' e' f' g' h' i' =
      witnessForm p (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') (g+g') (h+h') (i+i') := by
  simp only [witnessForm, map_add]
  ring

private theorem witness_prime_smul (p : ℕ) [Fact p.Prime]
    (w : witnessRing p) (z : RingHom.ker (witnessToCoordinate p)) :
    witnessDpowPrime p (w • z) = w^p • witnessDpowPrime p z := by
  obtain ⟨a, b, c, d, e, f, hz⟩ := witnessKernelForm_exists p z
  obtain ⟨A, B, C, D, E, F, G, H, I, hw⟩ := witnessForm_exists p w
  have hprod : ((w • z : RingHom.ker (witnessToCoordinate p)) : witnessRing p) =
      witnessForm p 0 0 0 (a*A) (b*A) (c*A) (d*A) (e*A) (f*A+e*G+d*H) := by
    change w * (z : witnessRing p) = _
    rw [hw, hz, mul_comm, witnessKernelForm_mul]
  apply Subtype.ext
  change (witnessDpowPrime p (w • z) : witnessRing p) =
    w^p * (witnessDpowPrime p z : witnessRing p)
  rw [witnessDpowPrime_form p _ _ _ _ _ _ _ hprod,
    witnessDpowPrime_form p _ _ _ _ _ _ _ hz, hw]
  have hu := witnessForm_pow_mul_u p A B C D E F G H I
  have hv := witnessForm_pow_mul_v p A B C D E F G H I
  by_cases hp : p = 2
  · have hA : A*A = A := by simpa only [hp, pow_two] using ZMod.pow_card A
    have hA' := congrArg (algebraMap (ZMod p) (witnessRing p)) hA
    simp only [map_mul] at hA'
    simp only [if_pos hp, witnessForm, map_zero, zero_mul, zero_add, add_zero, map_mul] at hu hv ⊢
    linear_combination
      -algebraMap (ZMod p) (witnessRing p) a * hu -
      algebraMap (ZMod p) (witnessRing p) c * hv -
      algebraMap (ZMod p) (witnessRing p) d * algebraMap (ZMod p) (witnessRing p) e * witnessGen p .v * hu +
      algebraMap (ZMod p) (witnessRing p) d * algebraMap (ZMod p) (witnessRing p) e * witnessGen p .u * witnessGen p .v * hA'
  · simp only [if_neg hp, witnessForm, map_zero, zero_mul, zero_add, add_zero, map_mul] at hu hv ⊢
    linear_combination
      -algebraMap (ZMod p) (witnessRing p) a * hu -
      algebraMap (ZMod p) (witnessRing p) c * hv

private theorem witness_prime_add (p : ℕ) [Fact p.Prime]
    (x y : RingHom.ker (witnessToCoordinate p)) :
    (witnessDpowPrime p (x+y) : witnessRing p) =
      (witnessDpowPrime p x : witnessRing p) + dpowPrimeAddCorrection p x y +
        (witnessDpowPrime p y : witnessRing p) := by
  obtain ⟨a, b, c, d, e, f, hx⟩ := witnessKernelForm_exists p x
  obtain ⟨a', b', c', d', e', f', hy⟩ := witnessKernelForm_exists p y
  have hsum : ((x+y : RingHom.ker (witnessToCoordinate p)) : witnessRing p) =
      witnessForm p 0 0 0 (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') := by
    change (x : witnessRing p) + (y : witnessRing p) = _
    rw [hx, hy, witnessForm_add]
    simp only [zero_add]
  rw [witnessDpowPrime_form p _ _ _ _ _ _ _ hsum,
    witnessDpowPrime_form p _ _ _ _ _ _ _ hx,
    witnessDpowPrime_form p _ _ _ _ _ _ _ hy, witness_correction]
  by_cases hp : p = 2
  · rw [if_pos hp, hx, hy, witnessKernelForm_mul]
    simp only [if_pos hp, witnessForm, map_add, map_mul, map_zero, zero_mul,
      mul_zero, zero_add, add_zero]
    ring
  · simp only [if_neg hp, witnessForm, map_add, map_zero, zero_mul, zero_add, add_zero]
    ring

/-- The corrected prime operation satisfies the factorial, scalar, and addition identities
for a prime divided-power operation. -/
theorem witnessDpowPrime_isDpowPrime (p : ℕ) [Fact p.Prime] :
    (witnessDpowPrime p).IsDpowPrime p := by
  refine ⟨?_, witness_prime_smul p, witness_prime_add p⟩
  intro z
  have hfac : (p.factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  have hfac' : (p.factorial : witnessRing p) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (algebraMap (ZMod p) (witnessRing p)) hfac
  rw [hfac', zero_mul, witnessKernel_pow]


/-- Integers not divisible by `p` are units in `B`. -/
theorem witness_primeToP_isUnit (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : witnessRing p) :=
  PadicInt.algebra_primeToP_isUnit n hn

/-- The endomorphism of `P` induced by `x ↦ x^p` and `y ↦ y^p`, fixing `ℤ_[p]`. -/
def polynomialFrobenius (p : ℕ) [Fact p.Prime] :
    polynomialRing p →ₐ[ℤ_[p]] polynomialRing p :=
  MvPolynomial.aeval fun i : Coord ↦ MvPolynomial.X i ^ p

/-- `polynomialFrobenius` raises coordinates to the `p`th power. -/
theorem polynomialFrobenius_X (p : ℕ) [Fact p.Prime] (i : Coord) :
    polynomialFrobenius p (MvPolynomial.X i) = MvPolynomial.X i ^ p := by
  exact MvPolynomial.aeval_X _ _

/-- The witness ring as a divided-power ring on `ker(B → C)`. -/
def witnessDPRing (p : ℕ) [Fact p.Prime]
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p))) :
    DividedPowerRing :=
  DividedPowerRing.of (witnessRing p) (RingHom.ker (witnessToCoordinate p)) δ

/-- `p` is nilpotent on the witness ring. -/
theorem witness_p_nilpotent (p : ℕ) [Fact p.Prime] :
    IsNilpotent (p : witnessRing p) := by
  exact ⟨1, by simpa using natCast_eq_zero_of_zmod_algebra p (witnessRing p)⟩

/-- The algebra map `ℤ_[p] → B` is a divided-power morphism onto `δ`. -/
theorem witnessBase_isDPMorphism (p : ℕ) [Fact p.Prime]
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    IsDPMorphism (PadicInt.dividedPowers p) δ (algebraMap ℤ_[p] (witnessRing p)) := by
  have hmap : Ideal.map (algebraMap ℤ_[p] (witnessRing p)) (padicIdeal p) = ⊥ := by
    rw [padicIdeal, Ideal.map_span, Set.image_singleton, map_natCast,
      natCast_eq_zero_of_zmod_algebra p (witnessRing p), Ideal.span_singleton_zero]
  have hzero : ∀ {a : ℤ_[p]}, a ∈ padicIdeal p →
      algebraMap ℤ_[p] (witnessRing p) a = 0 := by
    intro a ha
    apply Ideal.mem_bot.mp
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ ha
  refine ⟨by rw [show Ideal.span {(p : ℤ_[p])} = padicIdeal p from rfl, hmap]; exact bot_le, ?_⟩
  intro n a ha
  rw [hzero ha]
  by_cases hn : n = 0
  · rw [hn, δ.dpow_zero (Ideal.zero_mem _), (PadicInt.dividedPowers p).dpow_zero ha, map_one]
  · rw [δ.dpow_eval_zero hn, hzero ((PadicInt.dividedPowers p).dpow_mem hn ha)]

/-- The first-isomorphism inverse `C → B / ker(B → C)`. -/
def witnessQuotient (p : ℕ) [Fact p.Prime] :
    coordinateRing p →+* witnessRing p ⧸ RingHom.ker (witnessToCoordinate p) :=
  (RingHom.quotientKerEquivOfSurjective (witnessToCoordinate_surjective p)).symm.toRingHom

/-- The square relating `ℤ_[p] → B` and `ℤ_[p] → C` after quotienting by `ker(B → C)`. -/
theorem witnessQuotient_commutative (p : ℕ) [Fact p.Prime] :
    (Ideal.Quotient.mk (RingHom.ker (witnessToCoordinate p))).comp
        (algebraMap ℤ_[p] (witnessRing p)) =
      (witnessQuotient p).comp (algebraMap ℤ_[p] (coordinateRing p)) := by
  ext a
  apply (RingHom.quotientKerEquivOfSurjective (witnessToCoordinate_surjective p)).injective
  change (RingHom.quotientKerEquivOfSurjective (witnessToCoordinate_surjective p))
      (Ideal.Quotient.mk _ (algebraMap ℤ_[p] (witnessRing p) a)) =
    (RingHom.quotientKerEquivOfSurjective (witnessToCoordinate_surjective p))
      ((RingHom.quotientKerEquivOfSurjective (witnessToCoordinate_surjective p)).symm
        (algebraMap ℤ_[p] (coordinateRing p) a))
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk, RingEquiv.apply_symm_apply]
  change witnessPolynomialToCoordinate p (MvPolynomial.C (PadicInt.toZMod a)) =
    Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.C (PadicInt.toZMod a))
  exact (witnessPolynomialToCoordinate p).commutes (PadicInt.toZMod a)

/-- The object `(B → C, δ)` of `Cris(C / Spec(ℤ_[p]))`. -/
def witnessThickening (p : ℕ) [Fact p.Prime]
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    DividedPowerThickening p ℤ_[p] (padicIdeal p) (PadicInt.dividedPowers p)
      (coordinateRing p) (algebraMap ℤ_[p] (coordinateRing p))
      (coordinate_prime_bot p) (coordinate_p_nilpotent p) :=
  DividedPowerThickening.of (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (coordinateRing p)) (coordinate_prime_bot p)
    (coordinate_p_nilpotent p) (witnessDPRing p δ)
    (DPMorphism.mk' (witnessBase_isDPMorphism p δ hδ))
    (witness_p_nilpotent p) (witnessQuotient p)
    (witnessQuotient_commutative p)

/-- The underlying map of the witness thickening is `algebraMap ℤ_[p] B`. -/
theorem witnessThickening_toRingHom (p : ℕ) [Fact p.Prime]
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    (witnessThickening p δ hδ).base.toRingHom = algebraMap ℤ_[p] (witnessRing p) := rfl

end Crystalline.SquaredOrigin
