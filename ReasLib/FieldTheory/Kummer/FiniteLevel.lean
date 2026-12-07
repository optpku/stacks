module

public import ReasLib.RingTheory.RootsOfUnity.KummerArtinSchreier
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.CharP.MixedCharZero
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.FieldTheory.Kummer.Generator

/-!
@stack 09F4
@stack 09F5
-/

@[expose] public section

open Polynomial

namespace KummerArtinSchreier

universe u v w u' v' w'

namespace RootEquation

/-- A Kummer--Artin--Schreier root equation has finite level over a local coefficient ring
when `(1 - ζ) ^ p * ξ` is the image of an element of its maximal ideal.  This is the
uniformizer-free source definition; denominator coordinates are introduced separately in
`FiniteLevel.Equation`. -/
@[stacks 09F4 "source finite-level condition"]
def IsFiniteLevel
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : RootEquation B L M p) : Prop :=
  ∃ a : B,
    a ∈ IsLocalRing.maximalIdeal B ∧
      algebraMap B L a = algebraMap B L (1 - h.ζ) ^ p * h.ξ

namespace IsFiniteLevel

/-- The source finite-level predicate exposes its maximal-ideal witness without unfolding the
definition at downstream call sites. -/
@[stacks 09F4 "finite-level source condition specification"]
theorem spec
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    {h : RootEquation B L M p} (hh : h.IsFiniteLevel) :
    ∃ a : B,
      a ∈ IsLocalRing.maximalIdeal B ∧
        algebraMap B L a = algebraMap B L (1 - h.ζ) ^ p * h.ξ := hh
-- Proof strategy: unfold `RootEquation.IsFiniteLevel`; this is its defining existential.

end IsFiniteLevel

end RootEquation

namespace RootPresentation

/-- A generating root presentation has finite level when its underlying root equation does. -/
@[stacks 09F4 "finite-level condition on a generating root presentation"]
abbrev IsFiniteLevel
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : RootPresentation B L M p) : Prop :=
  h.toRootEquation.IsFiniteLevel

namespace IsFiniteLevel

/-- The generating presentation inherits the source witness specification from its root equation. -/
@[stacks 09F4 "root presentation finite-level specification"]
theorem spec
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    {h : RootPresentation B L M p} (hh : h.IsFiniteLevel) :
    ∃ a : B,
      a ∈ IsLocalRing.maximalIdeal B ∧
        algebraMap B L a = algebraMap B L (1 - h.ζ) ^ p * h.ξ :=
  RootEquation.IsFiniteLevel.spec hh
-- Proof strategy: unfold the `RootPresentation.IsFiniteLevel` abbreviation and apply the root
-- equation specification.

end IsFiniteLevel

end RootPresentation

namespace FiniteLevel

/-!
# Finite-level Kummer--Artin--Schreier extensions

The source condition is the uniformizer-free predicate `RootEquation.IsFiniteLevel`, inherited by
`RootPresentation.IsFiniteLevel`.
An `Equation` adds one denominator coordinate system, while a `Presentation` records a coordinate
system whose rational ratio is minimal for a fixed primitive root and polynomial.  Thus the root-theoretic definition, the
valuation computation, and the exact level invariant remain separate reusable layers.

@stack 09F4
@stack 09F5
-/

/-- The source setting for finite level: a mixed-characteristic `(0, p)` DVR and its fraction
field.  This proof-only support does not install noncanonical global instances. -/
structure IsSource
    (B : Type u) [CommRing B]
    (L : Type v) [Field L] [Algebra B L]
    (p : ℕ) [Fact p.Prime] : Prop where
  domain : IsDomain B
  dvr : @IsDiscreteValuationRing B _ domain
  fractionRing : IsFractionRing B L
  mixedCharacteristic : MixedCharZero B p

/-- One generating Kummer--Artin--Schreier equation with explicit, possibly unnormalized,
denominator data.  This reusable data layer does not assert the source DVR setting. -/
@[stacks 09F4 "Kummer--Artin--Schreier finite-level equation"]
structure Equation
    (B : Type u) [CommRing B]
    (L : Type v) [Field L] [Algebra B L]
    (M : Type w) [Field M] [Algebra L M]
    (p : ℕ) extends RootPresentation B L M p where
  /-- A denominator parameter in the coefficient ring. -/
  π : B
  /-- The exponent relating `1 - ζ` to the denominator parameter. -/
  e : ℕ
  /-- The denominator exponent of the right-hand side. -/
  n : ℕ
  /-- The root-of-unity exponent is positive. -/
  e_pos : 0 < e
  /-- The element `1 - ζ` is associated to `π ^ e`. -/
  associated : Associated (1 - ζ) (π ^ e)
  /-- The numerator of the right-hand side. -/
  a : B
  /-- The right-hand side is represented by the chosen denominator. -/
  denominator : ξ = algebraMap B L a / (algebraMap B L π) ^ n

/-- The underlying generating root presentation of a denominator equation. -/
@[stacks 09F4 "root presentation underlying a finite-level equation"]
abbrev Equation.root
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) : RootPresentation B L M p := h.toRootPresentation

/-- The rational denominator ratio attached to one equation. -/
@[stacks 09F5 "rational level of a finite-level equation"]
def Equation.level
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) : ℚ := (h.n : ℚ) / h.e

/-- A denominator equation is normalized when its numerator has no further uniformizer factor.  At
denominator exponent zero no unit condition is needed; the separate finite-level predicate owns
the assertion that `π` is a uniformizer. -/
@[stacks 09F5 "normalized finite-level denominator equation"]
def Equation.IsNormalized
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) : Prop :=
  h.n = 0 ∨ IsUnit h.a

/-- A uniformizer coordinate equation satisfies finite level exactly when its underlying root
equation satisfies the source maximal-ideal condition.  No normalization of the numerator is
imposed here. -/
@[stacks 09F4 "source finite-level condition in denominator coordinates"]
def Equation.IsFiniteLevel
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
  (h : Equation B L M p) : Prop :=
  Irreducible h.π ∧ h.root.IsFiniteLevel

/-- The displayed polynomial is the canonical quotient polynomial attached to `ζ`. -/
@[stacks 09F4 "canonical polynomial condition on a denominator equation"]
def Equation.IsCanonical
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) : Prop :=
  h.P = KummerArtinSchreier.polynomial p h.ζ

/-- A source finite-level presentation over a mixed-characteristic DVR.  Its rational ratio is
minimal among all uniformizer coordinate equations with the same primitive root and polynomial,
as in the source definition of level. -/
@[stacks 09F4 "Kummer--Artin--Schreier finite-level presentation"]
structure Presentation
    (B : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (L : Type v) [Field L] [Algebra B L] [IsFractionRing B L]
    (M : Type w) [Field M] [Algebra L M]
    (p : ℕ) [Fact p.Prime] extends Equation B L M p where
  /-- The source ring has mixed characteristic `(0, p)`. -/
  mixedCharacteristic : MixedCharZero B p
  /-- The chosen uniformizer equation satisfies the source finite-level condition. -/
  finiteLevel : toEquation.IsFiniteLevel
  /-- The displayed polynomial is the canonical quotient polynomial. -/
  canonical : toEquation.IsCanonical
  /-- The displayed root generates a degree-`p` extension. -/
  degreeP : Module.finrank L M = p
  /-- Only the generating root and denominator coordinates vary; `ζ` and `P` remain fixed.
  Candidates need not be normalized or separately satisfy finite level. -/
  minimal :
    ∀ Q : Equation B L M p,
      Q.ζ = ζ → Q.P = P → Irreducible Q.π → toEquation.level ≤ Q.level

/-- The level of a minimal finite-level presentation. -/
@[stacks 09F5 "level of a finite-level presentation"]
abbrev Presentation.level
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : ℚ := h.toEquation.level

/-- In the source DVR/fraction-field setting, a degree-`p` extension is of finite level when it
has a generating canonical root equation for which `(1 - ζ) ^ p * ξ` comes from the maximal
ideal.  The proof-only setting is part of the predicate, preserving the local-ring API. -/
@[stacks 09F4 "Kummer--Artin--Schreier finite-level extension"]
def IsExtension
    (B : Type u) [CommRing B] [IsLocalRing B]
    (L : Type v) [Field L] [Algebra B L]
    (M : Type w) [Field M] [Algebra L M]
    (p : ℕ) [Fact p.Prime] : Prop :=
  IsSource B L p ∧ ∃ h : RootPresentation B L M p,
    h.P = KummerArtinSchreier.polynomial p h.ζ ∧
      h.IsFiniteLevel ∧ Module.finrank L M = p

/-- A finite-level extension has exact level `l` when a finite-level presentation realizes the
minimal ratio `l`. -/
@[stacks 09F5 "Kummer--Artin--Schreier extension at a finite level"]
def IsAtLevel
    (B : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (L : Type v) [Field L] [Algebra B L] [IsFractionRing B L]
    (M : Type w) [Field M] [Algebra L M]
    (p : ℕ) (l : ℚ) [Fact p.Prime] : Prop :=
  ∃ h : Presentation B L M p, l = h.level

namespace Equation

namespace IsNormalized

/-- A normalized equation with positive denominator exponent has unit numerator. -/
@[stacks 09F5 "unit numerator of a normalized finite-level equation"]
theorem isUnit
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    {h : Equation B L M p} (hh : h.IsNormalized) (hn : 0 < h.n) : IsUnit h.a := by
  rcases hh with hzero | ha
  · exact False.elim ((Nat.ne_of_gt hn) hzero)
  · exact ha
-- Proof strategy: unfold `Equation.IsNormalized`; eliminate the `h.n = 0` branch using `hn` and
-- return the remaining unit assertion.

end IsNormalized

/-- The denominator field of an equation exposes the source equality for `ξ`. -/
@[stacks 09F4 "finite-level denominator equation"]
theorem denominator_eq
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) :
    h.ξ = algebraMap B L h.a / (algebraMap B L h.π) ^ h.n := h.denominator
-- Proof strategy: return the structure field `h.denominator`.

/-- The root equation can be read directly in terms of its numerator and denominator. -/
@[stacks 09F4 "evaluation of a finite-level denominator equation"]
theorem eval_eq_denominator
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) :
    aeval h.z (h.P.map (algebraMap B L)) =
      algebraMap L M (algebraMap B L h.a / (algebraMap B L h.π) ^ h.n) := by
  simpa [h.denominator] using h.eval_eq
-- Proof strategy: rewrite the stored root equation `h.eval_eq` by `h.denominator_eq`.

/-- The canonical polynomial satisfies the displayed denominator equation. -/
@[stacks 09F4 "canonical finite-level denominator equation"]
theorem canonical_eval_eq_denominator
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hc : h.IsCanonical) :
    aeval h.z ((KummerArtinSchreier.polynomial p h.ζ).map (algebraMap B L)) =
      algebraMap L M (algebraMap B L h.a / (algebraMap B L h.π) ^ h.n) := by
  rw [← hc]
  exact h.eval_eq_denominator
-- Proof strategy: unfold `Equation.IsCanonical`, rewrite the polynomial with `hc`, and apply
-- `h.eval_eq_denominator`.

/-- The finite-level condition exposes that `π` is a uniformizer. -/
@[stacks 09F4 "uniformizer in a finite-level equation"]
theorem irreducible
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hh : h.IsFiniteLevel) : Irreducible h.π := hh.1

/-- Only normalized finite-level coordinates satisfy the numerator-independent strict bound. -/
@[stacks 09F4 "strict finite-level denominator bound"]
theorem n_lt
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hh : h.IsFiniteLevel) (hnorm : h.IsNormalized) (hp : 0 < p) :
    h.n < p * h.e := by
  by_cases hn0 : h.n = 0
  · rw [hn0]
    exact Nat.zero_lt_of_lt (Nat.mul_pos hp h.e_pos)
  have hnpos : 0 < h.n := Nat.pos_of_ne_zero hn0
  have ha : IsUnit h.a := hnorm.isUnit hnpos
  have hπ : Irreducible h.π := hh.1
  rcases h.associated with ⟨u, hu⟩
  rcases RootEquation.IsFiniteLevel.spec hh.2 with ⟨c, hc, hceq⟩
  have ha0 : h.a ≠ 0 := ha.ne_zero
  have hd0 : (1 - h.ζ) ≠ 0 := by
    intro hd
    have hpow := hu
    rw [hd, zero_mul] at hpow
    exact (pow_ne_zero _ hπ.ne_zero) hpow.symm
  have haL : algebraMap B L h.a ≠ 0 := by
    intro hz
    apply ha0
    apply IsFractionRing.injective B L
    simpa using hz
  have hπL : algebraMap B L h.π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective B L
    simpa using hz
  have hdL : algebraMap B L (1 - h.root.ζ) ≠ 0 := by
    intro hz
    apply hd0
    apply IsFractionRing.injective B L
    simpa using hz
  have hξ0 : h.ξ ≠ 0 := by
    rw [h.denominator]
    exact div_ne_zero haL (pow_ne_zero _ hπL)
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hξ0
    have hprod : algebraMap B L (1 - h.root.ζ) ^ p * h.ξ = 0 := by
      rw [← hceq, hc0]
      simp
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hdL)
  rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hπ with ⟨k, v, hcv⟩
  have hk : 0 < k := by
    have hk0 : k ≠ 0 := by
      intro hk0
      subst k
      exact (IsLocalRing.mem_maximalIdeal c).mp hc (by
        rw [hcv]
        simpa using (Units.isUnit v))
    exact Nat.pos_of_ne_zero hk0
  have huL : algebraMap B L (↑u : B) ≠ 0 := by
    intro hz
    apply Units.ne_zero u
    apply IsFractionRing.injective B L
    simpa using hz
  have hfield : algebraMap B L c * (algebraMap B L h.π) ^ h.n *
      (algebraMap B L (↑u : B)) ^ p =
      algebraMap B L h.a * (algebraMap B L h.π) ^ (p * h.e) := by
    rw [hceq, h.denominator]
    have hrel : algebraMap B L (1 - h.ζ) * algebraMap B L (↑u : B) =
        algebraMap B L h.π ^ h.e := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap B L) hu
    field_simp [hπL]
    have hrelRoot : algebraMap B L (1 - h.root.ζ) * algebraMap B L (↑u : B) =
        algebraMap B L h.π ^ h.e := by
      simpa only [map_sub, map_one] using hrel
    have hdu : (algebraMap B L (1 - h.root.ζ)) ^ p *
        (algebraMap B L (↑u : B)) ^ p =
        (algebraMap B L h.π) ^ (p * h.e) := by
      rw [← mul_pow, hrelRoot, ← pow_mul, Nat.mul_comm]
    exact hdu
  have hbase : c * h.π ^ h.n * (↑u : B) ^ p = h.a * h.π ^ (p * h.e) := by
    apply IsFractionRing.injective B L
    simpa only [map_mul, map_pow] using hfield
  have hval := congrArg (IsDiscreteValuationRing.addVal B) hbase
  have hval' : (k : ℕ∞) + h.n = p * h.e := by
    simpa [hcv, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr ha,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit v,
      IsDiscreteValuationRing.addVal_uniformizer hπ, hk] using hval
  have hnat : k + h.n = p * h.e := by exact_mod_cast hval'
  omega
-- Proof strategy: for `n = 0`, use positivity of `p` and `e`.  Otherwise the numerator is a
-- unit, so the source witness has valuation `p * e - n > 0` in the fraction field.

/-- The strict denominator bound is sufficient even for unnormalized coordinates. -/
theorem isFiniteLevel_of_n_lt
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hπ : Irreducible h.π) (hn : h.n < p * h.e) :
    h.IsFiniteLevel := by
  let m : ℕ := p * h.e - h.n
  have hm : 0 < m := Nat.sub_pos_of_lt hn
  rcases h.associated with ⟨u, hu⟩
  let c : B := h.a * (↑(u⁻¹) : B) ^ p * h.π ^ m
  have hc : c ∈ IsLocalRing.maximalIdeal B := by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (dvd_pow_self h.π (Nat.ne_of_gt hm)) _
  refine ⟨hπ, ?_⟩
  refine ⟨c, hc, ?_⟩
  rw [h.denominator]
  have hπ0 : algebraMap B L h.π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective B L
    simpa using hz
  have hu0 : algebraMap B L (↑u : B) ≠ 0 := by
    intro hz
    apply Units.ne_zero u
    apply IsFractionRing.injective B L
    simpa using hz
  have huinv : algebraMap B L (↑(u⁻¹) : B) = (algebraMap B L (↑u : B))⁻¹ := by
    simp
  have hrel : algebraMap B L (1 - h.ζ) * algebraMap B L (↑u : B) =
      algebraMap B L h.π ^ h.e := by
    simpa only [map_mul, map_pow] using congrArg (algebraMap B L) hu
  dsimp [c, m]
  simp only [map_mul, map_pow, huinv]
  field_simp
  have hexp : p * h.e - h.n + h.n = p * h.e := Nat.sub_add_cancel (Nat.le_of_lt hn)
  have hgroup :
      algebraMap B L h.a * (1 / algebraMap B L (↑u : B)) ^ p *
          (algebraMap B L h.π) ^ (p * h.e - h.n) *
          (algebraMap B L h.π) ^ h.n =
        algebraMap B L h.a * (1 / algebraMap B L (↑u : B)) ^ p *
          ((algebraMap B L h.π) ^ (p * h.e - h.n) *
            (algebraMap B L h.π) ^ h.n) := by ring
  rw [hgroup, ← pow_add, hexp]
  have hxpow : (algebraMap B L h.π) ^ (p * h.e) =
      (algebraMap B L (1 - h.ζ) * algebraMap B L (↑u : B)) ^ p := by
    rw [Nat.mul_comm, pow_mul, ← hrel]
  rw [hxpow]
  simp only [map_sub, map_one]
  field_simp [hu0]
  rw [mul_pow]
  have hcancel : (1 / algebraMap B L (↑u : B)) ^ p *
      (algebraMap B L (↑u : B)) ^ p = 1 := by
    rw [← mul_pow]
    simp [hu0]
  rw [show algebraMap B L h.a * (1 / algebraMap B L (↑u : B)) ^ p *
      ((algebraMap B L (↑u : B)) ^ p * (1 - algebraMap B L h.ζ) ^ p) =
      algebraMap B L h.a * ((1 / algebraMap B L (↑u : B)) ^ p *
        (algebraMap B L (↑u : B)) ^ p) * (1 - algebraMap B L h.ζ) ^ p by ring,
    hcancel]
  ring
-- Proof strategy: cancellation in the fraction field leaves a positive power of the uniformizer
-- multiplying the numerator and a unit; this gives an explicit maximal-ideal witness.

/-- In normalized uniformizer coordinates, the source condition is equivalent to the strict bound. -/
theorem isFiniteLevel_iff_n_lt
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hπ : Irreducible h.π) (hnorm : h.IsNormalized) (hp : 0 < p) :
    h.IsFiniteLevel ↔ h.n < p * h.e :=
  ⟨fun hh => h.n_lt hh hnorm hp, h.isFiniteLevel_of_n_lt hπ⟩

/-- A finite-level denominator equation satisfies the uniformizer-free source condition. -/
@[stacks 09F4 "denominator equation to source finite-level condition"]
theorem root_isFiniteLevel
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hh : h.IsFiniteLevel) : h.root.IsFiniteLevel := hh.2

/-- A finite-level denominator equation gives the source finite-level extension property. -/
@[stacks 09F4 "denominator equation to finite-level extension"]
theorem isExtension
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime] [MixedCharZero B p]
    (h : Equation B L M p) (hc : h.IsCanonical) (hh : h.IsFiniteLevel)
    (hdeg : Module.finrank L M = p) :
    IsExtension B L M p :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, h.root, hc, hh.2, hdeg⟩

/-- Changing the uniformizer does not change the exponent of a fixed `1 - ζ`. -/
theorem exponent_eq_of_primitiveRoot_eq
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h Q : Equation B L M p) (hζ : h.ζ = Q.ζ)
    (hπ : Irreducible h.π) (hQπ : Irreducible Q.π) : h.e = Q.e := by
  have hv : (h.e : ℕ∞) = Q.e := by
    calc
      (h.e : ℕ∞) = IsDiscreteValuationRing.addVal B (h.π ^ h.e) :=
        (hπ.addVal_pow h.e).symm
      _ = IsDiscreteValuationRing.addVal B (1 - h.ζ) :=
        ((IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2 h.associated).symm
      _ = IsDiscreteValuationRing.addVal B (1 - Q.ζ) := by rw [hζ]
      _ = IsDiscreteValuationRing.addVal B (Q.π ^ Q.e) :=
        (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2 Q.associated
      _ = Q.e := hQπ.addVal_pow Q.e
  exact_mod_cast hv

/-- Denominator coordinates can be normalized without changing their generating root,
uniformizer, or root-of-unity exponent. -/
theorem exists_normalized
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) (hπ : Irreducible h.π) :
    ∃ Q : Equation B L M p,
      Q.root = h.root ∧ Q.π = h.π ∧ Q.e = h.e ∧ Q.IsNormalized := by
  classical
  let S : ℕ → Prop := fun n =>
    ∃ a : B, h.ξ = algebraMap B L a / (algebraMap B L h.π) ^ n
  have hex : ∃ n, S n := ⟨h.n, h.a, h.denominator⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  let Q : Equation B L M p :=
    { h with n := Nat.find hex, a := a, denominator := ha }
  refine ⟨Q, rfl, rfl, rfl, ?_⟩
  change Nat.find hex = 0 ∨ IsUnit a
  by_cases hn0 : Nat.find hex = 0
  · exact Or.inl hn0
  right
  by_contra hna
  have hnpos : 0 < Nat.find hex := Nat.pos_of_ne_zero hn0
  have ha_mem : a ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal a).2 hna
  have ha_dvd : h.π ∣ a := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
    exact ha_mem
  obtain ⟨b, hb⟩ := ha_dvd
  have hπL : algebraMap B L h.π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective B L
    simpa using hz
  have hden : h.ξ = algebraMap B L b / (algebraMap B L h.π) ^ (Nat.find hex - 1) := by
    rw [ha, hb]
    have hexp : Nat.find hex - 1 + 1 = Nat.find hex :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)
    field_simp [hπL]
    simp only [map_mul]
    calc
      algebraMap B L h.π * algebraMap B L b *
          (algebraMap B L h.π) ^ (Nat.find hex - 1) =
        (algebraMap B L h.π) ^ (Nat.find hex - 1) *
          algebraMap B L h.π * algebraMap B L b := by ring
      _ = (algebraMap B L h.π) ^ (Nat.find hex - 1 + 1) * algebraMap B L b := by
        rw [pow_succ]
      _ = (algebraMap B L h.π) ^ Nat.find hex * algebraMap B L b := by rw [hexp]
  have hmin : Nat.find hex ≤ Nat.find hex - 1 := Nat.find_min' hex ⟨b, hden⟩
  omega

/-- Changing the primitive root transports canonical coordinates without changing the uniformizer
or either exponent.  This is separate from the fixed-polynomial minimum. -/
theorem exists_changeRoot
    {B : Type u} [CommRing B] [IsDomain B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Equation B L M p) (hc : h.IsCanonical)
    (ζ : B) (hζ : IsPrimitiveRoot ζ p) :
    ∃ Q : Equation B L M p,
      Q.ζ = ζ ∧ Q.IsCanonical ∧ Q.π = h.π ∧ Q.e = h.e ∧ Q.n = h.n := by
  have hp : p.Prime := Fact.out
  have hassoc : Associated (1 - h.ζ) (1 - ζ) := by
    apply associated_of_dvd_dvd
    · obtain ⟨i, hi, hpow⟩ := h.isPrimitiveRoot.eq_pow_of_pow_eq_one hζ.pow_eq_one
      rw [← hpow]
      exact one_sub_dvd_one_sub_pow h.ζ i
    · obtain ⟨i, hi, hpow⟩ := hζ.eq_pow_of_pow_eq_one h.isPrimitiveRoot.pow_eq_one
      rw [← hpow]
      exact one_sub_dvd_one_sub_pow ζ i
  obtain ⟨u, hu⟩ := hassoc
  let c : L := algebraMap B L (↑(u⁻¹) : B)
  let z' : M := algebraMap L M c * h.z
  let ξ' : L := h.ξ * c ^ p
  have hunit : (1 - ζ) * (↑(u⁻¹) : B) = 1 - h.ζ := by
    rw [← hu, mul_assoc]
    simp
  have hrel : algebraMap L M (algebraMap B L (1 - ζ)) * algebraMap L M c =
      algebraMap L M (algebraMap B L (1 - h.ζ)) := by
    simpa only [c, map_mul] using congrArg (fun b => algebraMap L M (algebraMap B L b)) hunit
  have hquot := polynomial_spec (hζ.isRoot_cyclotomic hp.pos)
  have eval_identity (η : B) (P : B[X]) (hP : HasQuotientIdentity p η P) (z : M) :
      algebraMap L M (algebraMap B L (1 - η)) ^ p *
          aeval z (P.map (algebraMap B L)) =
        (1 + algebraMap L M (algebraMap B L (1 - η)) * z) ^ p - 1 := by
    have hEq := congrArg (fun f : B[X] => aeval z (f.map (algebraMap B L))) hP
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_C, Polynomial.map_X,
      map_mul, map_add, map_sub, map_pow, aeval_C, aeval_X, map_one] using hEq
  have heval : aeval z' ((KummerArtinSchreier.polynomial p ζ).map (algebraMap B L)) =
      algebraMap L M ξ' := by
    have hw0 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hζ.ne_one hp.one_lt))
    have hwL : algebraMap B L (1 - ζ) ≠ 0 := by
      intro hz
      apply hw0
      apply IsFractionRing.injective B L
      simpa using hz
    have hwM : algebraMap L M (algebraMap B L (1 - ζ)) ≠ 0 := by
      simpa only [map_zero] using (algebraMap L M).injective.ne hwL
    apply mul_left_cancel₀ (pow_ne_zero p hwM)
    calc
      _ = (1 + algebraMap L M (algebraMap B L (1 - ζ)) * z') ^ p - 1 :=
        eval_identity ζ _ hquot.2 z'
      _ = (1 + algebraMap L M (algebraMap B L (1 - h.ζ)) * h.z) ^ p - 1 := by
        dsimp [z']
        rw [← mul_assoc, hrel]
      _ = algebraMap L M (algebraMap B L (1 - h.ζ)) ^ p * algebraMap L M h.ξ := by
        rw [← eval_identity h.ζ h.P h.isQuotient.2 h.z, h.eval_eq]
      _ = algebraMap L M (algebraMap B L (1 - ζ)) ^ p * algebraMap L M ξ' := by
        dsimp [ξ']
        rw [map_mul, map_pow, ← hrel, mul_pow]
        ring
  have hgen : Algebra.adjoin L ({z'} : Set M) = ⊤ := by
    apply top_unique
    rw [← h.adjoin_eq_top]
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    have hz' : z' ∈ Algebra.adjoin L ({z'} : Set M) :=
      Algebra.subset_adjoin (Set.mem_singleton z')
    have hz := (Algebra.adjoin L ({z'} : Set M)).mul_mem
      ((Algebra.adjoin L ({z'} : Set M)).algebraMap_mem
        (algebraMap B L (↑u : B))) hz'
    simpa [z', c, ← mul_assoc, ← map_mul] using hz
  let Q : Equation B L M p :=
    { ζ := ζ
      P := KummerArtinSchreier.polynomial p ζ
      ξ := ξ'
      z := z'
      isPrimitiveRoot := hζ
      isQuotient := hquot
      eval_eq := heval
      adjoin_eq_top := hgen
      π := h.π
      e := h.e
      n := h.n
      e_pos := h.e_pos
      associated := (Associated.symm ⟨u, hu⟩).trans h.associated
      a := h.a * (↑(u⁻¹) : B) ^ p
      denominator := by
        dsimp [ξ', c]
        rw [h.denominator]
        simp only [map_mul, map_pow]
        ring }
  exact ⟨Q, rfl, rfl, rfl, rfl, rfl⟩
-- Proof strategy: primitive roots of prime order in a domain are powers of one another, so
-- `1 - ζ = u * (1 - h.ζ)` for a unit `u` of `B`.  Replace `z` by `u⁻¹ * z`, `ξ` and the
-- numerator by `u⁻ᵖ` times their old values.  The quotient identity identifies the new canonical
-- equation.  Scaling by a nonzero base-field scalar preserves the generated extension.

/-- The displayed polynomial of an equation is a quotient polynomial. -/
@[stacks 09F4 "finite-level equation quotient polynomial"]
theorem quotient
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ}
    (h : Equation B L M p) :
    KummerArtinSchreier.IsQuotient p h.ζ h.P := h.toRootPresentation.isQuotient
-- Proof strategy: return the quotient field of the underlying root equation.

/-- The canonical polynomial attached to an equation is a quotient polynomial. -/
@[stacks 09F4 "canonical finite-level equation quotient polynomial"]
theorem canonical_quotient
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Equation B L M p) (hc : h.IsCanonical) :
    KummerArtinSchreier.IsQuotient p h.ζ (KummerArtinSchreier.polynomial p h.ζ) := by
  rw [← hc]
  exact h.quotient
-- Proof strategy: rewrite the target by the canonical equality `hc` and apply `h.quotient`.

/-- A generating denominator equation makes the extension finite-dimensional. -/
@[stacks 09F4 "finite-dimensionality from a finite-level equation"]
theorem finiteDimensional
    {B : Type u} [CommRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Equation B L M p) : FiniteDimensional L M := h.root.finiteDimensional
-- Proof strategy: apply `RootPresentation.finiteDimensional` to `h.root`; primality is required to
-- make the normalized degree-`p` root equation algebraic.

end Equation

namespace Presentation

/-- A finite-level presentation exposes the source maximal-ideal condition in uniformizer coordinates. -/
@[stacks 09F4 "finite-level condition of a presentation"]
theorem isFiniteLevel
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : h.toEquation.IsFiniteLevel := h.finiteLevel

/-- Minimality forces a positive denominator presentation to have unit numerator. -/
@[stacks 09F5 "normalization of a minimal finite-level presentation"]
theorem isNormalized
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : h.toEquation.IsNormalized := by
  by_cases hn0 : h.n = 0
  · exact Or.inl hn0
  right
  by_contra ha
  have hnpos : 0 < h.n := Nat.pos_of_ne_zero hn0
  have hπ : Irreducible h.π := h.finiteLevel.1
  have ha_mem : h.a ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal h.a).2 ha
  have ha_dvd : h.π ∣ h.a := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
    exact ha_mem
  rcases ha_dvd with ⟨b, hb⟩
  have hπL : algebraMap B L h.π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective B L
    simpa using hz
  have hden : h.ξ = algebraMap B L b / (algebraMap B L h.π) ^ (h.n - 1) := by
    rw [h.denominator, hb]
    have hexp : h.n - 1 + 1 = h.n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)
    field_simp [hπL]
    simp only [map_mul]
    calc
      algebraMap B L h.π * algebraMap B L b * (algebraMap B L h.π) ^ (h.n - 1) =
          (algebraMap B L h.π) ^ (h.n - 1) * algebraMap B L h.π * algebraMap B L b := by ring
      _ = (algebraMap B L h.π) ^ (h.n - 1 + 1) * algebraMap B L b := by rw [pow_succ]
      _ = (algebraMap B L h.π) ^ h.n * algebraMap B L b := by rw [hexp]
  let Q : Equation B L M p :=
    { h.toEquation with
      n := h.n - 1
      a := b
      denominator := hden }
  have hle := h.minimal Q rfl rfl hπ
  have hlt : Q.level < h.level := by
    dsimp [Q, Equation.level, Presentation.level]
    have he : (0 : ℚ) < h.e := by exact_mod_cast h.e_pos
    apply (div_lt_div_iff_of_pos_right he).2
    exact_mod_cast (Nat.sub_lt hnpos (by omega))
  exact (not_lt_of_ge hle) hlt
-- Proof strategy: if `h.n = 0`, use the first normalization branch.  Otherwise, assume the
-- numerator is not a unit.  In the DVR factor it by the uniformizer `h.π`, decrease the denominator
-- exponent accordingly, and build another canonical finite-level equation with strictly smaller
-- rational level and the same `ζ` and `P`, contradicting `h.minimal`.

/-- A presentation canonically gives the corresponding finite-level extension property. -/
@[stacks 09F4 "presentation to finite-level extension"]
theorem isExtension
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : IsExtension B L M p :=
  ⟨⟨inferInstance, inferInstance, inferInstance, h.mixedCharacteristic⟩,
    h.toRootPresentation, h.canonical, h.finiteLevel.2, h.degreeP⟩

/-- A presentation realizes its own exact level. -/
@[stacks 09F5 "presentation at its rational level"]
theorem isAtLevel
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : IsAtLevel B L M p h.level := ⟨h, rfl⟩

/-- A presentation exposes the quotient-polynomial property of its displayed polynomial. -/
@[stacks 09F4 "finite-level presentation quotient polynomial"]
theorem quotient
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) :
    KummerArtinSchreier.IsQuotient p h.ζ h.P := h.toEquation.quotient
-- Proof strategy: apply `Equation.quotient h.toEquation`.

/-- The canonical polynomial attached to a presentation is a quotient polynomial. -/
@[stacks 09F4 "canonical finite-level presentation quotient polynomial"]
theorem canonical_quotient
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) :
    KummerArtinSchreier.IsQuotient p h.ζ (KummerArtinSchreier.polynomial p h.ζ) :=
  h.toEquation.canonical_quotient h.canonical
-- Proof strategy: apply `Equation.canonical_quotient h.toEquation h.canonical`.

/-- A presentation is minimal among uniformizer equations with the same primitive root and polynomial. -/
@[stacks 09F5 "minimality of a finite-level presentation"]
theorem level_le
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) (Q : Equation B L M p)
    (hζ : Q.ζ = h.ζ) (hP : Q.P = h.P) (hπ : Irreducible Q.π) : h.level ≤ Q.level :=
  h.minimal Q hζ hP hπ

/-- Any two minimal presentations have the same level.  Independence of the primitive root uses
the separate coordinate-transport theorem, rather than enlarging the minimum's candidate set. -/
@[stacks 09F5 "uniqueness of the finite level"]
theorem level_eq
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (P Q : Presentation B L M p) : P.level = Q.level := by
  have compare (P Q : Presentation B L M p) : P.level ≤ Q.level := by
    obtain ⟨R, hζ, hc, hπ, he, hn⟩ :=
      Q.toEquation.exists_changeRoot Q.canonical P.ζ P.isPrimitiveRoot
    have hRP : R.P = P.P := by
      calc
        R.P = KummerArtinSchreier.polynomial p R.ζ := hc
        _ = KummerArtinSchreier.polynomial p P.ζ := congrArg _ hζ
        _ = P.P := P.canonical.symm
    have hRπ : Irreducible R.π := hπ.symm ▸ Q.finiteLevel.1
    have hle := P.level_le R hζ hRP hRπ
    simpa only [Presentation.level, Equation.level, he, hn] using hle
  exact le_antisymm (compare P Q) (compare Q P)

/-- The level of a presentation is nonnegative. -/
@[stacks 09F5 "nonnegativity of a finite level"]
theorem level_nonneg
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : 0 ≤ h.level := by
  unfold Presentation.level Equation.level
  positivity
-- Proof strategy: unfold `Presentation.level` and `Equation.level`; the numerator `h.n` is
-- nonnegative and the denominator `h.e` is positive by `h.e_pos`, so rational division is
-- nonnegative.

/-- A finite level lies strictly below the prime degree. -/
@[stacks 09F5 "upper bound for a finite level"]
theorem level_lt
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : h.level < p := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hn : h.n < p * h.e := h.toEquation.n_lt h.finiteLevel h.isNormalized hp
  have he : (0 : ℚ) < h.e := by exact_mod_cast h.e_pos
  unfold Presentation.level Equation.level
  apply (div_lt_iff₀ he).2
  exact_mod_cast hn
-- Proof strategy: rewrite the rational inequality as `h.n < p * h.e` using positivity of `h.e`,
-- then apply the normalized bound `h.toEquation.n_lt`, using positivity of the prime, and cast
-- the resulting inequality to `ℚ`.

/-- A degree-`p` presentation supplies finite-dimensionality without requiring it as ambient input. -/
@[stacks 09F4 "finite-dimensionality from a finite-level presentation"]
theorem finiteDimensional
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : Presentation B L M p) : FiniteDimensional L M := h.toEquation.finiteDimensional
-- Proof strategy: apply `Equation.finiteDimensional h.toEquation`.

end Presentation

namespace IsExtension

/-- A finite-level extension carries the source DVR, fraction-field, and mixed-characteristic setting. -/
theorem source
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : IsSource B L p := h.1

/-- The generating root presentation chosen from a source finite-level extension. -/
@[stacks 09F4 "chosen root of a finite-level extension"]
noncomputable def root
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : RootPresentation B L M p :=
  Classical.choose h.2

/-- The chosen root uses the canonical polynomial attached to its primitive root. -/
@[stacks 09F4 "canonical polynomial of the chosen finite-level root"]
theorem root_canonical
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) :
    h.root.P = KummerArtinSchreier.polynomial p h.root.ζ := (Classical.choose_spec h.2).1

/-- The chosen root satisfies the uniformizer-free source finite-level condition. -/
@[stacks 09F4 "source condition of the chosen finite-level root"]
theorem root_isFiniteLevel
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : h.root.IsFiniteLevel := (Classical.choose_spec h.2).2.1

/-- The source finite-level owner exposes its complete canonical root specification. -/
@[stacks 09F4 "finite-level root specification"]
theorem exists_root
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) :
    ∃ Q : RootPresentation B L M p,
      Q.P = KummerArtinSchreier.polynomial p Q.ζ ∧
        Q.IsFiniteLevel ∧ Module.finrank L M = p := h.2

/-- A source finite-level extension admits a finite-level denominator coordinate equation. -/
@[stacks 09F4 "finite-level equation specification"]
theorem exists_equation
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) :
    ∃ Q : Equation B L M p, Q.IsCanonical ∧ Q.IsFiniteLevel := by
  have hp : p.Prime := Fact.out
  have hw0 : 1 - h.root.ζ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (h.root.isPrimitiveRoot.ne_one hp.one_lt))
  obtain ⟨I, hI, hIp⟩ := (MixedCharZero.reduce_to_maximal_ideal B hp).mp
    h.source.mixedCharacteristic.charP_quotient
  letI : I.IsMaximal := hI
  letI : CharP (B ⧸ I) p := hIp
  have hwmem : 1 - h.root.ζ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow,
      h.root.isPrimitiveRoot.pow_eq_one, map_one, sub_self]
  have hwnu : ¬ IsUnit (1 - h.root.ζ) := by
    intro hw
    exact hI.ne_top (I.eq_top_of_isUnit_mem hwmem hw)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e, u, hwe⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw0 hπ
  have he : 0 < e := by
    by_contra he
    have he0 : e = 0 := by omega
    apply hwnu
    simpa [hwe, he0] using u.isUnit
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective B h.root.ξ
  have hy0 : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  obtain ⟨n, v, hyv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hπ
  let Q : Equation B L M p :=
    { h.root with
      π := π
      e := e
      n := n
      e_pos := he
      associated := ⟨u⁻¹, by
        rw [hwe]
        calc
          (↑u * π ^ e) * ↑u⁻¹ = (↑u * ↑u⁻¹) * π ^ e := by ring
          _ = π ^ e := by simp⟩
      a := x * (↑(v⁻¹) : B)
      denominator := by
        rw [← hxy, hyv]
        simp [map_mul, map_pow, div_eq_mul_inv, mul_assoc, mul_comm] }
  exact ⟨Q, h.root_canonical, hπ, h.root_isFiniteLevel⟩
-- Proof strategy: in a characteristic-`p` residue field the image of `ζ` is `1`, so `1 - ζ`
-- is a nonunit.  Its primitive-root property makes it nonzero.  Factor it and a fraction-field
-- denominator as units times powers of a uniformizer, absorbing the denominator unit into the
-- numerator.  The root presentation and its source finite-level condition remain unchanged.

/-- A finite-level extension has degree `p`. -/
@[stacks 09F4 "finite-level degree bridge"]
theorem finrank_eq
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : Module.finrank L M = p := (Classical.choose_spec h.2).2.2

/-- A finite-level extension is finite-dimensional. -/
@[stacks 09F4 "finite-dimensionality of a finite-level extension"]
theorem finiteDimensional
    {B : Type u} [CommRing B] [IsLocalRing B]
    {L : Type v} [Field L] [Algebra B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : FiniteDimensional L M := h.root.finiteDimensional
-- Proof strategy: apply `RootPresentation.finiteDimensional h.root`; equivalently use positivity of
-- `h.finrank_eq` and the finite-rank criterion.

/-- Every source finite-level extension admits a minimal realized rational level. -/
@[stacks 09F5 "existence of the finite level"]
theorem exists_level
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} [Fact p.Prime]
    (h : IsExtension B L M p) : ∃ l : ℚ, IsAtLevel B L M p l := by
  classical
  obtain ⟨R, hcR, hfR⟩ := h.exists_equation
  obtain ⟨Q₀, hroot, hπ, he, hnorm⟩ := R.exists_normalized hfR.1
  have hζ₀ : Q₀.ζ = R.ζ := congrArg (fun Q => Q.ζ) hroot
  have hP₀ : Q₀.P = R.P := congrArg (fun Q => Q.P) hroot
  have hc₀ : Q₀.IsCanonical := by
    change Q₀.P = KummerArtinSchreier.polynomial p Q₀.ζ
    rw [hζ₀, hP₀]
    exact hcR
  have hf₀ : Q₀.IsFiniteLevel := ⟨hπ.symm ▸ hfR.1, hroot.symm ▸ hfR.2⟩
  have hn₀ : Q₀.n < p * Q₀.e := Q₀.n_lt hf₀ hnorm (Fact.out : p.Prime).pos
  let S : ℕ → Prop := fun n => ∃ Q : Equation B L M p,
    Q.ζ = Q₀.ζ ∧ Q.P = Q₀.P ∧ Irreducible Q.π ∧ Q.n = n
  have hex : ∃ n, S n := ⟨Q₀.n, Q₀, rfl, rfl, hf₀.1, rfl⟩
  obtain ⟨Q, hζ, hP, hQπ, hnQ⟩ := Nat.find_spec hex
  have heQ : Q.e = Q₀.e := Q.exponent_eq_of_primitiveRoot_eq Q₀ hζ hQπ hf₀.1
  have hmin (T : Equation B L M p) (hTζ : T.ζ = Q₀.ζ)
      (hTP : T.P = Q₀.P) (hTπ : Irreducible T.π) : Q.n ≤ T.n := by
    rw [hnQ]
    exact Nat.find_min' hex ⟨T, hTζ, hTP, hTπ, rfl⟩
  have hfQ : Q.IsFiniteLevel := by
    apply Q.isFiniteLevel_of_n_lt hQπ
    rw [heQ]
    exact lt_of_le_of_lt (hmin Q₀ rfl rfl hf₀.1) hn₀
  let P : Presentation B L M p :=
    { Q with
      mixedCharacteristic := h.source.mixedCharacteristic
      finiteLevel := hfQ
      canonical := by
        change Q.P = KummerArtinSchreier.polynomial p Q.ζ
        rw [hζ, hP]
        exact hc₀
      degreeP := h.finrank_eq
      minimal := by
        intro T hTζ hTP hTπ
        have heT : T.e = Q.e := T.exponent_eq_of_primitiveRoot_eq Q hTζ hTπ hQπ
        have hnT : Q.n ≤ T.n := hmin T (hTζ.trans hζ) (hTP.trans hP) hTπ
        change (Q.n : ℚ) / Q.e ≤ (T.n : ℚ) / T.e
        rw [heT]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnT) (by positivity) }
  exact ⟨P.level, P, rfl⟩
-- Proof strategy: normalize an equation from `h.exists_equation` to obtain `n < p * e`.
-- Minimize `n` over all uniformizer equations with its primitive root and polynomial.  The
-- valuation of `1 - ζ` shows that their exponents `e` agree.  Thus the minimizer still satisfies
-- the strict finite-level bound and minimizes the rational ratio; package it as a presentation.

/-- Compatible equivalences preserve finite-level extensions. -/
@[stacks 09F4 "equivalence invariance of finite-level extensions"]
theorem congr
    {B : Type u} [CommRing B] [IsLocalRing B]
    {B' : Type u'} [CommRing B'] [IsLocalRing B']
    {L : Type v} [Field L] [Algebra B L]
    {L' : Type v'} [Field L'] [Algebra B' L']
    {M : Type w} [Field M] [Algebra L M]
    {M' : Type w'} [Field M'] [Algebra L' M']
    {p : ℕ} [Fact p.Prime]
    (eB : B ≃+* B') (eL : L ≃+* L') (eM : M ≃+* M')
    (hBL : eL.toRingHom.comp (algebraMap B L) =
      (algebraMap B' L').comp eB.toRingHom)
    (hLM : eM.toRingHom.comp (algebraMap L M) =
      (algebraMap L' M').comp eL.toRingHom) :
    IsExtension B L M p ↔ IsExtension B' L' M' p := sorry
-- Proof strategy: transport a witnessing root presentation through `eB`, `eL`, and `eM`.  Use
-- `hBL` and `hLM` for the polynomial evaluation and generator equations, `map_polynomial` for
-- canonicity, equivalence invariance of maximal ideals for the source finite-level witness, and
-- linear-equivalence invariance of `Module.finrank`.  Apply the inverse equivalences for the reverse
-- implication.

end IsExtension

namespace IsAtLevel

/-- A realized finite level has a chosen minimal presentation available through a named
noncomputable accessor. -/
@[stacks 09F5 "chosen presentation at a finite level"]
noncomputable def presentation
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : Presentation B L M p :=
  Classical.choose h

/-- The chosen presentation realizes the requested rational level. -/
@[stacks 09F5 "level specification of the chosen presentation"]
theorem presentation_level
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : l = (h.presentation).level := Classical.choose_spec h
-- Proof strategy: unfold `presentation` and project `Classical.choose_spec h`.

/-- An exact-level owner exposes its normalized presentation and level equation. -/
@[stacks 09F5 "finite-level presentation specification"]
theorem exists_presentation
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) :
    ∃ P : Presentation B L M p, l = P.level := h
-- Proof strategy: return the existential statement `h` itself, or choose `h.presentation` together
-- with `h.presentation_level`.

/-- Forgetting the exact rational level gives the underlying finite-level extension. -/
@[stacks 09F5 "forgetting the finite level"]
theorem toExtension
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : IsExtension B L M p := h.presentation.isExtension
-- Proof strategy: apply `Presentation.isExtension h.presentation`.

/-- An extension at a finite level has degree `p`. -/
@[stacks 09F5 "finite-level degree bridge"]
theorem finrank_eq
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : Module.finrank L M = p := h.presentation.degreeP
-- Proof strategy: return the degree field of `h.presentation`.

/-- An extension at a finite level is finite-dimensional. -/
@[stacks 09F5 "finite-dimensionality at a finite level"]
theorem finiteDimensional
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : FiniteDimensional L M := h.presentation.finiteDimensional
-- Proof strategy: apply `Presentation.finiteDimensional h.presentation`.

/-- Every realized finite level is nonnegative. -/
@[stacks 09F5 "nonnegativity of a realized finite level"]
theorem nonneg
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : 0 ≤ l := by
  rw [h.presentation_level]
  exact h.presentation.level_nonneg
-- Proof strategy: rewrite `l` with `h.presentation_level` and apply
-- `Presentation.level_nonneg h.presentation`.

/-- Every realized finite level is strictly below `p`. -/
@[stacks 09F5 "upper bound for a realized finite level"]
theorem lt_prime
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (h : IsAtLevel B L M p l) : l < p := by
  rw [h.presentation_level]
  exact h.presentation.level_lt
-- Proof strategy: rewrite `l` with `h.presentation_level` and apply
-- `Presentation.level_lt h.presentation`.

/-- Exact finite levels are unique for a fixed extension. -/
@[stacks 09F5 "uniqueness of an exact finite level"]
theorem unique
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {M : Type w} [Field M] [Algebra L M]
    {p : ℕ} {l l' : ℚ} [Fact p.Prime]
    (hl : IsAtLevel B L M p l) (hl' : IsAtLevel B L M p l') : l = l' := by
  calc
    l = hl.presentation.level := hl.presentation_level
    _ = hl'.presentation.level := Presentation.level_eq _ _
    _ = l' := hl'.presentation_level.symm
-- Proof strategy: rewrite both levels using their chosen presentations and apply
-- `Presentation.level_eq`.

/-- Compatible equivalences preserve an exact finite level. -/
@[stacks 09F5 "equivalence invariance at a finite level"]
theorem congr
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {B' : Type u'} [CommRing B'] [IsDomain B'] [IsDiscreteValuationRing B']
    {L : Type v} [Field L] [Algebra B L] [IsFractionRing B L]
    {L' : Type v'} [Field L'] [Algebra B' L'] [IsFractionRing B' L']
    {M : Type w} [Field M] [Algebra L M]
    {M' : Type w'} [Field M'] [Algebra L' M']
    {p : ℕ} {l : ℚ} [Fact p.Prime]
    (eB : B ≃+* B') (eL : L ≃+* L') (eM : M ≃+* M')
    (hBL : eL.toRingHom.comp (algebraMap B L) =
      (algebraMap B' L').comp eB.toRingHom)
    (hLM : eM.toRingHom.comp (algebraMap L M) =
      (algebraMap L' M').comp eL.toRingHom) :
    IsAtLevel B L M p l ↔ IsAtLevel B' L' M' p l := sorry
-- Proof strategy: transport the chosen minimal presentation across the three compatible
-- equivalences as in `IsExtension.congr`.  The denominator exponents and therefore the rational
-- level are unchanged; transport the minimality inequality in both directions.  Use the inverse
-- equivalences for the converse.

end IsAtLevel

end FiniteLevel
end KummerArtinSchreier
