module

public import ReasLib.RingTheory.DividedPowers.SquaredOrigin.Algebra
public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import ReasLib.RingTheory.DividedPowers.DeRham.CrystallineOmega
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.BaseChange
import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

noncomputable section

open CategoryTheory DividedPowers

namespace Crystalline.SquaredOrigin

/-- The principal-adic completion of a divided-power envelope of the squared origin. -/
abbrev envelopeD (p : ℕ) [Fact p.Prime]
    (E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p))
    (hE : DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) E) : Type :=
  AdicCompletion (Ideal.span {(p : E.D)}) E.D

/-- The prime ideal of an envelope lies in its distinguished divided-power ideal. -/
theorem envelope_prime_le {p : ℕ} [Fact p.Prime]
    (E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p)) :
    Ideal.span {(p : E.D)} ^ 1 ≤ E.D.ideal := by
  rw [pow_one, Ideal.span_singleton_le_iff_mem]
  have hp : (p : ℤ_[p]) ∈ padicIdeal p := Ideal.subset_span (Set.mem_singleton _)
  have h := E.base.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem E.base.toRingHom hp)
  simpa only [E.base_toD, RingHom.comp_apply, map_natCast] using h

/-- The image of the envelope ideal in its principal-adic completion. -/
def completedIdeal (p : ℕ) [Fact p.Prime]
    (E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p))
    (hE : DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) E) : Ideal (envelopeD p E hE) :=
  Ideal.map (algebraMap E.D (envelopeD p E hE)) E.D.ideal

/-- The completed image ideal is the kernel of the completed quotient map. -/
theorem completedIdeal_eq_kernel {p : ℕ} [Fact p.Prime]
    (E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p))
    (hE : DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) E) :
    completedIdeal p E hE = RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal 1
        (envelope_prime_le E)) := by
  let K : Ideal E.D := Ideal.span {(p : E.D)}
  let f := algebraMap E.D (envelopeD p E hE)
  have hKI : K ≤ E.D.ideal := by simpa only [pow_one] using envelope_prime_le E
  apply le_antisymm
  · rw [completedIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    change AdicCompletion.toQuotient K E.D.ideal 1 (envelope_prime_le E) (f a) = 0
    change Ideal.Quotient.mk E.D.ideal a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  · intro x hx
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ K x)
    have haI : a ∈ E.D.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have heq : AdicCompletion.toQuotient K E.D.ideal 1 (envelope_prime_le E) x =
          Ideal.Quotient.mk E.D.ideal a := by
        have hfactor : Ideal.Quotient.factor hKI (AdicCompletion.evalOneₐ K x) =
            AdicCompletion.toQuotient K E.D.ideal 1 (envelope_prime_le E) x := by
          change Ideal.Quotient.factor hKI
              (Ideal.Quotient.factor (show K ^ 1 ≤ K by simp) (AdicCompletion.evalₐ K 1 x)) =
            Ideal.Quotient.factor (envelope_prime_le E) (AdicCompletion.evalₐ K 1 x)
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K 1 x)
          rw [← hb]
          rfl
        rw [← hfactor, ← ha]
        rfl
      exact heq.symm.trans (RingHom.mem_ker.mp hx)
    have hsub : x - f a ∈ RingHom.ker (AdicCompletion.evalOneₐ K).toRingHom := by
      change AdicCompletion.evalOneₐ K (x - AdicCompletion.of K E.D a) = 0
      rw [map_sub, AdicCompletion.evalOneₐ_of, ← ha, sub_self]
    rw [AdicCompletion.ker_evalOneₐ_eq_map K (Submodule.fg_span_singleton _)] at hsub
    have hsubI : x - f a ∈ Ideal.map f E.D.ideal := Ideal.map_mono hKI hsub
    have ha' : f a ∈ Ideal.map f E.D.ideal := Ideal.mem_map_of_mem f haI
    exact (sub_add_cancel x (f a)) ▸ Ideal.add_mem _ hsubI ha'

/-- An explicit universal envelope model with divided powers extending to its completion. -/
structure EnvelopeData (p : ℕ) [Fact p.Prime] where
  /-- The uncompleted envelope diagram. -/
  E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p)
  /-- Every compatible divided-power map has a unique lift. -/
  hE : DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) E
  /-- Divided powers on the completed image ideal. -/
  γbar : DividedPowers (completedIdeal p E hE)
  /-- Completion preserves the envelope divided powers. -/
  hγbar : IsDPMorphism E.D.dividedPowers γbar (algebraMap E.D (envelopeD p E hE))

/-- Construct an explicit universal envelope model with completed divided powers. -/
def EnvelopeData.of (p : ℕ) [Fact p.Prime]
    (E : DividedPowerEnvelope (padicIdeal p) (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (presentationIdeal p) (primeMap_le p))
    (hE : DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) E)
    (γbar : DividedPowers (completedIdeal p E hE))
    (hγbar : IsDPMorphism E.D.dividedPowers γbar (algebraMap E.D (envelopeD p E hE))) :
    EnvelopeData p :=
  ⟨E, hE, γbar, hγbar⟩

/-- Universality and preservation of divided powers under completion hold together. -/
theorem EnvelopeData.spec {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    DividedPowerEnvelope.IsUniversal (PadicInt.dividedPowers p)
        (algebraMap ℤ_[p] (polynomialRing p)) (primeMap_le p) data.E ∧
      IsDPMorphism data.E.D.dividedPowers data.γbar
        (algebraMap data.E.D (envelopeD p data.E data.hE)) := by
  exact ⟨data.hE, data.hγbar⟩

/-- The completed ring of an explicit envelope model. -/
abbrev EnvelopeData.D {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : Type :=
  envelopeD p data.E data.hE

/-- The canonical polynomial map into the completed envelope. -/
def polynomialToCompleted {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    polynomialRing p →+* data.D :=
  (algebraMap data.E.D data.D).comp data.E.toD

/-- The completed image of the first polynomial coordinate. -/
def EnvelopeData.x {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : data.D :=
  polynomialToCompleted data (MvPolynomial.X Coord.x)

/-- The completed image of the second polynomial coordinate. -/
def EnvelopeData.y {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : data.D :=
  polynomialToCompleted data (MvPolynomial.X Coord.y)

/-- The coefficient map into the completed envelope. -/
def envelopeBaseMap {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : ℤ_[p] →+* data.D :=
  (polynomialToCompleted data).comp (algebraMap ℤ_[p] (polynomialRing p))

/-- The completed crystalline object obtained from the universal envelope model. -/
def EnvelopeData.completedObject {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :=
  DividedPowers.PAdic.envelopeCompletedCrisObject p (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (coordinateRing p)) (presentation p).toRingHom
    (presentation_surjective p) (presentation p).comp_algebraMap
    (coordinate_prime_bot p) (coordinate_p_nilpotent p) (ker_presentation p).symm
    data.E data.hE 1 (envelope_prime_le data.E)
    ((completedIdeal_eq_kernel data.E data.hE) ▸ data.γbar)
    (Eq.rec (motive := fun J h ↦ IsDPMorphism data.E.D.dividedPowers
      (h ▸ data.γbar) (algebraMap data.E.D data.D)) data.hγbar
      (completedIdeal_eq_kernel data.E data.hE))

/-- The difference of the two degree-`p` divided-power products at the squared origin. -/
def tau {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : data.D :=
  data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2) -
    data.γbar.dpow p (data.x * data.y) ^ 2

private theorem completed_quadratics_mem {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    data.x ^ 2 ∈ completedIdeal p data.E data.hE ∧
      data.x * data.y ∈ completedIdeal p data.E data.hE ∧
      data.y ^ 2 ∈ completedIdeal p data.E data.hE := by
  have h (z : polynomialRing p) (hz : z ∈ presentationIdeal p) :
      polynomialToCompleted data z ∈ completedIdeal p data.E data.hE :=
    Ideal.mem_map_of_mem _ (data.E.ideal_map (Ideal.mem_map_of_mem _ hz))
  refine ⟨?_, ?_, ?_⟩
  · exact (map_pow (polynomialToCompleted data) (MvPolynomial.X Coord.x) 2) ▸
      h (MvPolynomial.X Coord.x ^ 2) (Ideal.subset_span (by simp))
  · exact (map_mul (polynomialToCompleted data) (MvPolynomial.X Coord.x)
      (MvPolynomial.X Coord.y)) ▸ h (MvPolynomial.X Coord.x * MvPolynomial.X Coord.y)
        (Ideal.subset_span (by simp))
  · exact (map_pow (polynomialToCompleted data) (MvPolynomial.X Coord.y) 2) ▸
      h (MvPolynomial.X Coord.y ^ 2) (Ideal.subset_span (by simp))

/-- Polynomial Frobenius is compatible with the base divided powers in the envelope. -/
theorem envelopeFrobenius_baseCompatible {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    IsDPMorphism (PadicInt.dividedPowers p) data.E.D.dividedPowers
      ((data.E.toD.comp (polynomialFrobenius p).toRingHom).comp
        (algebraMap ℤ_[p] (polynomialRing p))) := by
  have hbase : (polynomialFrobenius p).toRingHom.comp
      (algebraMap ℤ_[p] (polynomialRing p)) = algebraMap ℤ_[p] (polynomialRing p) := by
    apply RingHom.ext
    intro a
    exact (polynomialFrobenius p).commutes a
  rw [RingHom.comp_assoc, hbase, ← data.E.base_toD]
  exact data.E.base.isDPMorphism

/-- Polynomial Frobenius sends the presentation ideal into the envelope ideal. -/
theorem envelopeFrobenius_idealMap {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    Ideal.map (data.E.toD.comp (polynomialFrobenius p).toRingHom) (presentationIdeal p) ≤
      data.E.D.ideal := by
  have hX (i : Coord) :
      (data.E.toD.comp (polynomialFrobenius p).toRingHom) (MvPolynomial.X i) =
        data.E.toD (MvPolynomial.X i) ^ p := by
    change data.E.toD (polynomialFrobenius p (MvPolynomial.X i)) = _
    rw [polynomialFrobenius_X, map_pow]
  have hpow (z : polynomialRing p) (hz : z ∈ presentationIdeal p) :
      data.E.toD z ^ p ∈ data.E.D.ideal :=
    Ideal.pow_mem_of_mem data.E.D.ideal
      (data.E.ideal_map (Ideal.mem_map_of_mem data.E.toD hz)) p (Fact.out : p.Prime).pos
  change Ideal.map (data.E.toD.comp (polynomialFrobenius p).toRingHom)
      (Ideal.span {MvPolynomial.X Coord.x ^ 2,
        MvPolynomial.X Coord.x * MvPolynomial.X Coord.y,
        MvPolynomial.X Coord.y ^ 2, (p : polynomialRing p)}) ≤ data.E.D.ideal
  rw [Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  change (data.E.toD.comp (polynomialFrobenius p).toRingHom) f ∈ data.E.D.ideal
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [map_pow, hX]
    have h := hpow (MvPolynomial.X Coord.x ^ 2)
      (Ideal.subset_span (by simp))
    rw [map_pow] at h
    simpa only [← pow_mul, Nat.mul_comm] using h
  · rw [map_mul, hX, hX]
    have h := hpow (MvPolynomial.X Coord.x * MvPolynomial.X Coord.y)
      (Ideal.subset_span (by simp))
    simpa only [map_mul, mul_pow] using h
  · rw [map_pow, hX]
    have h := hpow (MvPolynomial.X Coord.y ^ 2)
      (Ideal.subset_span (by simp))
    rw [map_pow] at h
    simpa only [← pow_mul, Nat.mul_comm] using h
  · simpa using (show (p : data.E.D) ∈ data.E.D.ideal from
      (envelope_prime_le data.E) (by simp [pow_one]))

/-- The uniquely specified divided-power lift of polynomial Frobenius to the envelope. -/
def envelopeFrobenius {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : data.E.D ⟶ data.E.D :=
  Classical.choose (data.hE (data.E.toD.comp (polynomialFrobenius p).toRingHom)
    (envelopeFrobenius_baseCompatible data) (envelopeFrobenius_idealMap data)).exists

/-- The envelope Frobenius restricts to polynomial Frobenius and is the unique such lift. -/
theorem envelopeFrobenius_spec {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    (envelopeFrobenius data).toRingHom.comp data.E.toD =
        data.E.toD.comp (polynomialFrobenius p).toRingHom ∧
      ∀ ψ : data.E.D ⟶ data.E.D,
        ψ.toRingHom.comp data.E.toD = data.E.toD.comp (polynomialFrobenius p).toRingHom →
          ψ = envelopeFrobenius data := by
  have h := data.hE (data.E.toD.comp (polynomialFrobenius p).toRingHom)
    (envelopeFrobenius_baseCompatible data) (envelopeFrobenius_idealMap data)
  exact ⟨Classical.choose_spec h.exists, fun ψ hψ ↦
    h.unique hψ (Classical.choose_spec h.exists)⟩

/-- Envelope Frobenius descends to every principal-adic quotient. -/
theorem envelopeFrobenius_adic {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    ∀ n, Ideal.span {(p : data.E.D)} ^ n ≤ RingHom.ker
      ((Ideal.Quotient.mk (Ideal.span {(p : data.E.D)} ^ n)).comp
        (envelopeFrobenius data).toRingHom) := by
  intro n
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp only [RingHom.comp_apply, map_pow, map_natCast]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))

/-- Frobenius on each principal-adic quotient of the envelope. -/
def envelopeFrobeniusQuotient {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) (n : ℕ) :
    (data.E.D ⧸ Ideal.span {(p : data.E.D)} ^ n) →+*
      data.E.D ⧸ Ideal.span {(p : data.E.D)} ^ n :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (envelopeFrobenius data).toRingHom)
    (fun a ha ↦ envelopeFrobenius_adic data n ha)

/-- Quotient Frobenius maps form a compatible family on the completion. -/
theorem envelopeFrobeniusQuotient_compatible {p : ℕ} [Fact p.Prime]
    (data : EnvelopeData p) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : data.E.D)}) hle).comp
        ((envelopeFrobeniusQuotient data n).comp
          (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n).toRingHom) =
      (envelopeFrobeniusQuotient data m).comp
        (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) m).toRingHom := by
  ext x
  have hfactor : Ideal.Quotient.factorPow (Ideal.span {(p : data.E.D)}) hle
      (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n x) =
      AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) m x := by
    change Ideal.Quotient.factorPow _ hle
        (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val n)) =
      Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val m)
    rw [← x.property hle]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← ha]
    rfl
  change Ideal.Quotient.factorPow _ hle
      (envelopeFrobeniusQuotient data n (AdicCompletion.evalₐ _ n x)) =
    envelopeFrobeniusQuotient data m (AdicCompletion.evalₐ _ m x)
  rw [← hfactor]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n x)
  rw [← ha]
  rfl

/-- The endomorphism of the completion induced by compatible quotient Frobenius maps. -/
def completedFrobenius {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : data.D →+* data.D :=
  AdicCompletion.liftRingHom (Ideal.span {(p : data.E.D)})
    (fun n ↦ (envelopeFrobeniusQuotient data n).comp
      (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n).toRingHom)
    (envelopeFrobeniusQuotient_compatible data)

/-- Completed Frobenius extends polynomial Frobenius and preserves divided powers. -/
theorem completedFrobenius_spec {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    (completedFrobenius data).comp (polynomialToCompleted data) =
        (polynomialToCompleted data).comp (polynomialFrobenius p).toRingHom ∧
      IsDPMorphism data.γbar data.γbar (completedFrobenius data) := by
  let c := algebraMap data.E.D data.D
  have hcomp : (completedFrobenius data).comp c =
      c.comp (envelopeFrobenius data).toRingHom := by
    apply RingHom.ext
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n
        (AdicCompletion.liftRingHom (Ideal.span {(p : data.E.D)})
          (fun k ↦ (envelopeFrobeniusQuotient data k).comp
            (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) k).toRingHom)
          (envelopeFrobeniusQuotient_compatible data)
          (AdicCompletion.of (Ideal.span {(p : data.E.D)}) data.E.D a)) =
      AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n
        (AdicCompletion.of (Ideal.span {(p : data.E.D)}) data.E.D
          ((envelopeFrobenius data).toRingHom a))
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
    change envelopeFrobeniusQuotient data n
        (AdicCompletion.evalₐ (Ideal.span {(p : data.E.D)}) n
          (AdicCompletion.of (Ideal.span {(p : data.E.D)}) data.E.D a)) = _
    rw [AdicCompletion.evalₐ_of]
    rfl
  constructor
  · change (completedFrobenius data).comp (c.comp data.E.toD) =
      (c.comp data.E.toD).comp (polynomialFrobenius p).toRingHom
    calc
      (completedFrobenius data).comp (c.comp data.E.toD) =
          ((completedFrobenius data).comp c).comp data.E.toD :=
        (RingHom.comp_assoc _ _ _).symm
      _ = (c.comp (envelopeFrobenius data).toRingHom).comp data.E.toD := by rw [hcomp]
      _ = c.comp ((envelopeFrobenius data).toRingHom.comp data.E.toD) :=
        RingHom.comp_assoc _ _ _
      _ = c.comp (data.E.toD.comp (polynomialFrobenius p).toRingHom) := by
        rw [(envelopeFrobenius_spec data).1]
      _ = (c.comp data.E.toD).comp (polynomialFrobenius p).toRingHom :=
        (RingHom.comp_assoc _ _ _).symm
  · apply IsDPMorphism.of_comp data.E.D.dividedPowers data.γbar data.γbar
      c (completedFrobenius data) rfl data.hγbar
    rw [hcomp]
    exact IsDPMorphism.comp data.γbar data.hγbar (envelopeFrobenius data).isDPMorphism

/-- The polynomial witness map is compatible with the base divided powers. -/
theorem envelopeToWitness_baseCompatible {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    IsDPMorphism (PadicInt.dividedPowers p) δ
      ((polynomialToWitness p).comp (algebraMap ℤ_[p] (polynomialRing p))) := by
  have hbase : (polynomialToWitness p).comp
      (algebraMap ℤ_[p] (polynomialRing p)) = algebraMap ℤ_[p] (witnessRing p) := by
    ext a
    simp [polynomialToWitness]
    rfl
  rw [hbase]
  exact witnessBase_isDPMorphism p δ hδ

/-- The polynomial witness map sends the presentation ideal to the witness kernel. -/
theorem envelopeToWitness_idealMap {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    Ideal.map (polynomialToWitness p) (presentationIdeal p) ≤
      RingHom.ker (witnessToCoordinate p) := by
  have hcomp : (witnessToCoordinate p).comp (polynomialToWitness p) =
      (presentation p).toRingHom := by
    ext i
    · simp [polynomialToWitness, witnessToCoordinate,
        witnessPolynomialToCoordinate, presentation]
      rfl
    · cases i <;> simp [polynomialToWitness, witnessToCoordinate,
        witnessPolynomialToCoordinate, witnessVarImage, coordToWitness, presentation]
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hcomp, ker_presentation]

/-- The uniquely specified divided-power map from the envelope to the witness ring. -/
def envelopeToWitness {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) : data.E.D ⟶ witnessDPRing p δ :=
  Classical.choose (data.hE (T := witnessDPRing p δ) (polynomialToWitness p)
    (envelopeToWitness_baseCompatible data δ hδ) (envelopeToWitness_idealMap data)).exists

/-- The witness map restricts to the specified polynomial map and is its unique lift. -/
theorem envelopeToWitness_spec {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    (envelopeToWitness data δ hδ).toRingHom.comp data.E.toD = polynomialToWitness p ∧
      ∀ ψ : data.E.D ⟶ witnessDPRing p δ,
        ψ.toRingHom.comp data.E.toD = polynomialToWitness p →
          ψ = envelopeToWitness data δ hδ := by
  have h := data.hE (T := witnessDPRing p δ) (polynomialToWitness p)
    (envelopeToWitness_baseCompatible data δ hδ) (envelopeToWitness_idealMap data)
  exact ⟨Classical.choose_spec h.exists, fun ψ hψ ↦
    h.unique hψ (Classical.choose_spec h.exists)⟩

/-- The envelope map to the characteristic-`p` witness annihilates the prime ideal. -/
theorem envelopeToWitness_adicKernel {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    Ideal.span {(p : data.E.D)} ≤ RingHom.ker (envelopeToWitness data δ hδ).toRingHom := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  change (p : witnessRing p) = 0
  simpa only [map_natCast, map_zero] using
    congrArg (algebraMap (ZMod p) (witnessRing p)) (ZMod.natCast_self p)

/-- The witness map descended through the quotient of the envelope by the prime ideal. -/
def envelopeWitnessQuotient {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    (data.E.D ⧸ Ideal.span {(p : data.E.D)}) →+* witnessRing p :=
  Ideal.Quotient.lift _ (envelopeToWitness data δ hδ).toRingHom
    (fun a ha ↦ envelopeToWitness_adicKernel data δ hδ ha)

/-- The comparison from the completed envelope to the witness via its first quotient. -/
def completedToWitness {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) : data.D →+* witnessRing p :=
  (envelopeWitnessQuotient data δ hδ).comp
    (AdicCompletion.evalOneₐ (Ideal.span {(p : data.E.D)})).toRingHom

/-- The completed witness comparison extends the polynomial map and preserves divided powers. -/
theorem completedToWitness_spec {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p) :
    (completedToWitness data δ hδ).comp (polynomialToCompleted data) = polynomialToWitness p ∧
      IsDPMorphism data.γbar δ (completedToWitness data δ hδ) := by
  let c := algebraMap data.E.D data.D
  have hcomp : (completedToWitness data δ hδ).comp c =
      (envelopeToWitness data δ hδ).toRingHom := by
    ext a
    rfl
  constructor
  · change (completedToWitness data δ hδ).comp (c.comp data.E.toD) = polynomialToWitness p
    rw [← RingHom.comp_assoc, hcomp]
    exact (envelopeToWitness_spec data δ hδ).1
  · apply IsDPMorphism.of_comp data.E.D.dividedPowers data.γbar δ
      c (completedToWitness data δ hδ) rfl data.hγbar
    rw [hcomp]
    exact (envelopeToWitness data δ hδ).isDPMorphism

/-- A compatible divided-power witness map sends the distinguished element to `uv`. -/
theorem tau_maps_to_uv {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (δ : DividedPowers (RingHom.ker (witnessToCoordinate p)))
    (hδ : δ.dpowPrime p = witnessDpowPrime p)
    (ψ : data.D →+* witnessRing p)
    (hext : ψ.comp (polynomialToCompleted data) = polynomialToWitness p)
    (hdp : IsDPMorphism data.γbar δ ψ) : ψ (tau data) = witnessUv p := by
  obtain ⟨hx2, hxy, hy2⟩ := completed_quadratics_mem data
  have hcoord (i : Coord) : ψ (polynomialToCompleted data (MvPolynomial.X i)) =
      witnessGen p (coordToWitness i) := by
    exact (DFunLike.congr_fun hext (MvPolynomial.X i)).trans (polynomialToWitness_X p i)
  have hx : ψ data.x = witnessGen p .x := hcoord .x
  have hy : ψ data.y = witnessGen p .y := hcoord .y
  have hmem (z : data.D) (hz : z ∈ completedIdeal p data.E data.hE) :
      ψ z ∈ RingHom.ker (witnessToCoordinate p) :=
    hdp.ideal_comp (Ideal.mem_map_of_mem ψ hz)
  have hd (z : witnessRing p) (hz : z ∈ RingHom.ker (witnessToCoordinate p)) :
      δ.dpow p z = (witnessDpowPrime p ⟨z, hz⟩ : witnessRing p) :=
    congrArg (fun f ↦ (f ⟨z, hz⟩ : witnessRing p)) hδ
  have dx : δ.dpow p (ψ (data.x ^ 2)) = witnessGen p .u := by
    rw [hd _ (hmem _ hx2)]
    have h := witnessDpowPrime_normalForm p 1 0 0 0 0 0
      ⟨ψ (data.x ^ 2), hmem _ hx2⟩ (by simp [map_pow, hx, witnessGen])
    simpa [witnessGen] using h
  have dy : δ.dpow p (ψ (data.y ^ 2)) = witnessGen p .v := by
    rw [hd _ (hmem _ hy2)]
    have h := witnessDpowPrime_normalForm p 0 0 1 0 0 0
      ⟨ψ (data.y ^ 2), hmem _ hy2⟩ (by simp [map_pow, hy, witnessGen])
    simpa [witnessGen] using h
  have dxy : δ.dpow p (ψ (data.x * data.y)) = 0 := by
    rw [hd _ (hmem _ hxy)]
    have h := witnessDpowPrime_normalForm p 0 1 0 0 0 0
      ⟨ψ (data.x * data.y), hmem _ hxy⟩ (by simp [map_mul, hx, hy, witnessGen])
    simpa using h
  rw [tau, map_sub, map_mul, map_pow, hdp.map_dpow hx2, hdp.map_dpow hy2,
    hdp.map_dpow hxy, dx, dy, dxy]
  simp [witnessUv]

/-- The distinguished completed-envelope element is killed by the prime. -/
theorem tau_p_mul {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    (p : data.D) * tau data = 0 := by
  obtain ⟨hx, hxy, hy⟩ := completed_quadratics_mem data
  have heq : (p.factorial : data.D) *
        (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2)) =
      (p.factorial : data.D) * data.γbar.dpow p (data.x * data.y) ^ 2 := by
    calc
      (p.factorial : data.D) *
          (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2)) =
          (data.x ^ 2) ^ p * data.γbar.dpow p (data.y ^ 2) := by
            rw [← mul_assoc, data.γbar.factorial_mul_dpow_eq_pow hx]
      _ = data.γbar.dpow p (data.x ^ 2 * data.y ^ 2) :=
        (data.γbar.dpow_mul hy).symm
      _ = data.γbar.dpow p ((data.x * data.y) * (data.x * data.y)) := by
        congr 1
        ring
      _ = (data.x * data.y) ^ p * data.γbar.dpow p (data.x * data.y) :=
        data.γbar.dpow_mul hxy
      _ = (p.factorial : data.D) * data.γbar.dpow p (data.x * data.y) ^ 2 := by
        rw [pow_two, ← mul_assoc, data.γbar.factorial_mul_dpow_eq_pow hxy]
  have hzero : (p.factorial : data.D) * tau data = 0 := by
    rw [tau, mul_sub, heq, sub_self]
  have hp := (Fact.out : p.Prime)
  have hunit : IsUnit ((p - 1).factorial : data.D) := by
    have hn : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]
      exact Nat.not_le_of_gt (Nat.sub_lt hp.pos (by decide))
    simpa only [map_natCast] using
      (PadicInt.primeToP_isUnit p (p - 1).factorial hn).map (envelopeBaseMap data)
  apply hunit.mul_left_cancel
  rw [mul_zero]
  have hfac : (p.factorial : data.D) = (p : data.D) * ((p - 1).factorial : data.D) := by
    have h := Nat.factorial_succ (p - 1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : data.D)) h
  calc
    ((p - 1).factorial : data.D) * ((p : data.D) * tau data) =
        (p.factorial : data.D) * tau data := by rw [hfac]; ring
    _ = 0 := hzero

set_option maxHeartbeats 5000000 in
/-- The distinguished completed-envelope element has zero completed relative differential. -/
theorem tau_differential {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (tau data) = 0 := by
  obtain ⟨hx2, hxy, hy2⟩ := completed_quadratics_mem data
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p := hp.one_le
  letI : Algebra ℤ_[p] data.D := (envelopeBaseMap data).toAlgebra
  have hF : IsUnit ((p - 1).factorial : data.D) := by
    have hn : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]
      exact Nat.not_le_of_gt (Nat.sub_lt hp.pos (by decide))
    simpa only [map_natCast] using
      (PadicInt.primeToP_isUnit p (p - 1).factorial hn).map (envelopeBaseMap data)
  have hdpow (z : data.D) (hz : z ∈ completedIdeal p data.E data.hE) :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p z) =
        data.γbar.dpow (p - 1) z •
          crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p z := by
    letI : Algebra ℤ_[p] data.D := (envelopeBaseMap data).toAlgebra
    change AdicCompletion.of (Ideal.span {(p : data.D)})
        (KaehlerDifferential.DeRham.dividedPowerDifferential
          (envelopeBaseMap data) data.γbar)
        ((KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
          (envelopeBaseMap data) data.γbar)
          (data.γbar.dpow p z)) =
      data.γbar.dpow (p - 1) z •
        AdicCompletion.of (Ideal.span {(p : data.D)})
          (KaehlerDifferential.DeRham.dividedPowerDifferential
            (envelopeBaseMap data) data.γbar)
          ((KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
            (envelopeBaseMap data) data.γbar) z)
    have hrel := KaehlerDifferential.DeRham.mem_dividedPowerRelations
      (envelopeBaseMap data) data.γbar p z hz hp.one_le
    have hd0 :
        (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
          (envelopeBaseMap data) data.γbar)
            (data.γbar.dpow p z) =
          data.γbar.dpow (p - 1) z •
            (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
              (envelopeBaseMap data) data.γbar) z := by
      rw [KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation_apply,
        KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation_apply]
      rw [← sub_eq_zero]
      change (KaehlerDifferential.DeRham.dividedPowerRelations
        (envelopeBaseMap data) data.γbar).mkQ
        (KaehlerDifferential.D ℤ_[p] data.D (data.γbar.dpow p z) -
          data.γbar.dpow (p - 1) z • KaehlerDifferential.D ℤ_[p] data.D z) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hrel
    rw [hd0]
    rfl
  have hGx : (data.y : data.D) ^ p * data.γbar.dpow p (data.x ^ 2) =
      (data.x : data.D) ^ p * data.γbar.dpow p (data.x * data.y) := by
    calc
      (data.y : data.D) ^ p * data.γbar.dpow p (data.x ^ 2) =
          data.γbar.dpow p (data.y * data.x ^ 2) := by
            rw [data.γbar.dpow_mul hx2]
      _ = data.γbar.dpow p (data.x * (data.x * data.y)) := by
        congr 1
        ring
      _ = (data.x : data.D) ^ p * data.γbar.dpow p (data.x * data.y) := by
        rw [data.γbar.dpow_mul hxy]
  have hGy : (data.x : data.D) ^ p * data.γbar.dpow p (data.y ^ 2) =
      (data.y : data.D) ^ p * data.γbar.dpow p (data.x * data.y) := by
    calc
      (data.x : data.D) ^ p * data.γbar.dpow p (data.y ^ 2) =
          data.γbar.dpow p (data.x * data.y ^ 2) := by
            rw [data.γbar.dpow_mul hy2]
      _ = data.γbar.dpow p (data.y * (data.x * data.y)) := by
        congr 1
        ring
      _ = (data.y : data.D) ^ p * data.γbar.dpow p (data.x * data.y) := by
        rw [data.γbar.dpow_mul hxy]
  have hFa : (p - 1).factorial * data.γbar.dpow (p - 1) (data.x ^ 2) =
      (data.x ^ 2) ^ (p - 1) := data.γbar.factorial_mul_dpow_eq_pow hx2
  have hFb : (p - 1).factorial * data.γbar.dpow (p - 1) (data.y ^ 2) =
      (data.y ^ 2) ^ (p - 1) := data.γbar.factorial_mul_dpow_eq_pow hy2
  have hFc : (p - 1).factorial * data.γbar.dpow (p - 1) (data.x * data.y) =
      (data.x * data.y) ^ (p - 1) := data.γbar.factorial_mul_dpow_eq_pow hxy
  have hpow_x2 : (data.x : data.D) * (data.x ^ 2) ^ (p - 1) =
      data.x ^ (p - 1) * data.x ^ p := by
    have hn : 2 * (p - 1) + 1 = (p - 1) + p := by omega
    calc
      (data.x : data.D) * (data.x ^ 2) ^ (p - 1) =
          data.x * data.x ^ (2 * (p - 1)) := by rw [← pow_mul]
      _ = data.x ^ (2 * (p - 1) + 1) := by rw [mul_comm, pow_succ]
      _ = data.x ^ ((p - 1) + p) := by rw [hn]
      _ = data.x ^ (p - 1) * data.x ^ p := by rw [pow_add]
  have hpow_y2 : (data.y : data.D) * (data.y ^ 2) ^ (p - 1) =
      data.y ^ (p - 1) * data.y ^ p := by
    have hn : 2 * (p - 1) + 1 = (p - 1) + p := by omega
    calc
      (data.y : data.D) * (data.y ^ 2) ^ (p - 1) =
          data.y * data.y ^ (2 * (p - 1)) := by rw [← pow_mul]
      _ = data.y ^ (2 * (p - 1) + 1) := by rw [mul_comm, pow_succ]
      _ = data.y ^ ((p - 1) + p) := by rw [hn]
      _ = data.y ^ (p - 1) * data.y ^ p := by rw [pow_add]
  have hpow_xy_y : (data.y : data.D) * (data.x * data.y) ^ (p - 1) =
      data.x ^ (p - 1) * data.y ^ p := by
    rw [mul_pow]
    calc
      (data.y : data.D) * (data.x ^ (p - 1) * data.y ^ (p - 1)) =
          data.x ^ (p - 1) * (data.y * data.y ^ (p - 1)) := by ring
      _ = data.x ^ (p - 1) * (data.y ^ (p - 1) * data.y) := by
        congr 1
        exact mul_comm _ _
      _ = data.x ^ (p - 1) * data.y ^ p := by
        congr 1
        rw [← pow_succ, Nat.sub_add_cancel hp1]
  have hpow_xy_x : (data.x : data.D) * (data.x * data.y) ^ (p - 1) =
      data.x ^ p * data.y ^ (p - 1) := by
    rw [mul_pow]
    calc
      (data.x : data.D) * (data.x ^ (p - 1) * data.y ^ (p - 1)) =
          data.y ^ (p - 1) * (data.x * data.x ^ (p - 1)) := by ring
      _ = data.y ^ (p - 1) * (data.x ^ (p - 1) * data.x) := by
        congr 1
        exact mul_comm _ _
      _ = data.y ^ (p - 1) * data.x ^ p := by
        congr 1
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      _ = data.x ^ p * data.y ^ (p - 1) := by ring
  have hcoef_x :
      (p - 1).factorial *
          (data.γbar.dpow p (data.y ^ 2) *
            (data.γbar.dpow (p - 1) (data.x ^ 2) * data.x)) =
        (p - 1).factorial *
          (data.γbar.dpow p (data.x * data.y) *
            (data.γbar.dpow (p - 1) (data.x * data.y) * data.y)) := by
    calc
      (p - 1).factorial *
          (data.γbar.dpow p (data.y ^ 2) *
            (data.γbar.dpow (p - 1) (data.x ^ 2) * data.x)) =
          (data.x * ((p - 1).factorial * data.γbar.dpow (p - 1) (data.x ^ 2))) *
            data.γbar.dpow p (data.y ^ 2) := by ring
      _ = (data.x * (data.x ^ 2) ^ (p - 1)) *
            data.γbar.dpow p (data.y ^ 2) := by rw [hFa]
      _ = (data.x ^ (p - 1) * data.x ^ p) *
            data.γbar.dpow p (data.y ^ 2) := by rw [hpow_x2]
      _ = data.x ^ (p - 1) *
            (data.y ^ p * data.γbar.dpow p (data.x * data.y)) := by
              rw [mul_assoc, hGy]
      _ = (data.y * ((p - 1).factorial *
            data.γbar.dpow (p - 1) (data.x * data.y))) *
            data.γbar.dpow p (data.x * data.y) := by
              rw [hFc, hpow_xy_y]
              ring
      _ = (p - 1).factorial *
          (data.γbar.dpow p (data.x * data.y) *
            (data.γbar.dpow (p - 1) (data.x * data.y) * data.y)) := by ring
  have hcoef_y :
      (p - 1).factorial *
          (data.γbar.dpow p (data.x ^ 2) *
            (data.γbar.dpow (p - 1) (data.y ^ 2) * data.y)) =
        (p - 1).factorial *
          (data.γbar.dpow p (data.x * data.y) *
            (data.γbar.dpow (p - 1) (data.x * data.y) * data.x)) := by
    calc
      (p - 1).factorial *
          (data.γbar.dpow p (data.x ^ 2) *
            (data.γbar.dpow (p - 1) (data.y ^ 2) * data.y)) =
          (data.y * ((p - 1).factorial * data.γbar.dpow (p - 1) (data.y ^ 2))) *
            data.γbar.dpow p (data.x ^ 2) := by ring
      _ = (data.y * (data.y ^ 2) ^ (p - 1)) *
            data.γbar.dpow p (data.x ^ 2) := by rw [hFb]
      _ = (data.y ^ (p - 1) * data.y ^ p) *
            data.γbar.dpow p (data.x ^ 2) := by rw [hpow_y2]
      _ = data.y ^ (p - 1) *
            (data.x ^ p * data.γbar.dpow p (data.x * data.y)) := by
              rw [mul_assoc, hGx]
      _ = (data.x * ((p - 1).factorial *
            data.γbar.dpow (p - 1) (data.x * data.y))) *
            data.γbar.dpow p (data.x * data.y) := by
              rw [hFc, hpow_xy_x]
              ring
      _ = (p - 1).factorial *
          (data.γbar.dpow p (data.x * data.y) *
            (data.γbar.dpow (p - 1) (data.x * data.y) * data.x)) := by ring
  have hdx :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.x ^ 2) =
        data.x • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.x +
          data.x • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.x := by
    rw [pow_two, Derivation.leibniz]
  have hdy :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.y ^ 2) =
        data.y • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.y +
          data.y • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.y := by
    rw [pow_two, Derivation.leibniz]
  have hdxy :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.x * data.y) =
        data.x • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.y +
          data.y • crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.x := by
    rw [Derivation.leibniz]
  have hxdp := hdpow (data.x ^ 2) hx2
  have hydp := hdpow (data.y ^ 2) hy2
  have hxydp := hdpow (data.x * data.y) hxy
  have hterm_x :
      ((p - 1).factorial : data.D) •
          (data.γbar.dpow p (data.y ^ 2) •
            (data.γbar.dpow (p - 1) (data.x ^ 2) •
              (data.x • crystallineOmegaD_derivation
                (envelopeBaseMap data) data.γbar p data.x))) =
        ((p - 1).factorial : data.D) •
          (data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              (data.y • crystallineOmegaD_derivation
                (envelopeBaseMap data) data.γbar p data.x))) := by
    simpa only [smul_smul, mul_assoc] using
      congrArg (fun q : data.D ↦ q •
        crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.x) hcoef_x
  have hterm_y :
      ((p - 1).factorial : data.D) •
          (data.γbar.dpow p (data.x ^ 2) •
            (data.γbar.dpow (p - 1) (data.y ^ 2) •
              (data.y • crystallineOmegaD_derivation
                (envelopeBaseMap data) data.γbar p data.y))) =
        ((p - 1).factorial : data.D) •
          (data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              (data.x • crystallineOmegaD_derivation
                (envelopeBaseMap data) data.γbar p data.y))) := by
    simpa only [smul_smul, mul_assoc] using
      congrArg (fun q : data.D ↦ q •
        crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p data.y) hcoef_y
  have hsq :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x * data.y) ^ 2) =
        crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x * data.y) *
            data.γbar.dpow p (data.x * data.y)) := by
    rw [pow_two]
  have hprod :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2)) =
        data.γbar.dpow p (data.x ^ 2) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.y ^ 2)) +
          data.γbar.dpow p (data.y ^ 2) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x ^ 2)) := by
    exact Derivation.leibniz _ _ _
  have hprod_sq :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x * data.y) * data.γbar.dpow p (data.x * data.y)) =
        data.γbar.dpow p (data.x * data.y) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x * data.y)) +
          data.γbar.dpow p (data.x * data.y) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x * data.y)) := by
    exact Derivation.leibniz _ _ _
  have hdiff :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2) -
            data.γbar.dpow p (data.x * data.y) * data.γbar.dpow p (data.x * data.y)) =
        (data.γbar.dpow p (data.x ^ 2) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.y ^ 2)) +
          data.γbar.dpow p (data.y ^ 2) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x ^ 2))) -
          (data.γbar.dpow p (data.x * data.y) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x * data.y)) +
          data.γbar.dpow p (data.x * data.y) •
            crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
              (data.γbar.dpow p (data.x * data.y))) := by
    rw [map_sub, hprod, hprod_sq]
  have hdiff2 :
      crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2) -
            data.γbar.dpow p (data.x * data.y) * data.γbar.dpow p (data.x * data.y)) =
        (data.γbar.dpow p (data.x ^ 2) •
            (data.γbar.dpow (p - 1) (data.y ^ 2) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
                (data.y ^ 2)) +
          data.γbar.dpow p (data.y ^ 2) •
            (data.γbar.dpow (p - 1) (data.x ^ 2) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
                (data.x ^ 2))) -
          (data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
                (data.x * data.y)) +
           data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
                (data.x * data.y))) := by
    rw [hdiff, hxdp, hydp, hxydp]
  rw [← hF.smul_left_cancel]
  calc
    ((p - 1).factorial : data.D) •
        crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (tau data) =
      ((p - 1).factorial : data.D) •
        crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
          (data.γbar.dpow p (data.x ^ 2) * data.γbar.dpow p (data.y ^ 2) -
            data.γbar.dpow p (data.x * data.y) * data.γbar.dpow p (data.x * data.y)) := by
              simp only [tau, map_sub]
              rw [hsq]
    _ = ((p - 1).factorial : data.D) •
        ((data.γbar.dpow p (data.x ^ 2) •
            (data.γbar.dpow (p - 1) (data.y ^ 2) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.y ^ 2)) +
          data.γbar.dpow p (data.y ^ 2) •
            (data.γbar.dpow (p - 1) (data.x ^ 2) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.x ^ 2))) -
          (data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.x * data.y)) +
          data.γbar.dpow p (data.x * data.y) •
            (data.γbar.dpow (p - 1) (data.x * data.y) •
              crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p (data.x * data.y)))) := by
              rw [hdiff2]
    _ = 0 := by
      rw [hdx, hdy, hdxy]
      calc
        ((p - 1).factorial : data.D) •
            ((data.γbar.dpow p (data.x ^ 2) •
                (data.γbar.dpow (p - 1) (data.y ^ 2) •
                  (data.y • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.y +
                   data.y • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.y)) +
              data.γbar.dpow p (data.y ^ 2) •
                (data.γbar.dpow (p - 1) (data.x ^ 2) •
                  (data.x • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.x +
                   data.x • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.x))) -
              (data.γbar.dpow p (data.x * data.y) •
                (data.γbar.dpow (p - 1) (data.x * data.y) •
                  (data.x • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.y +
                   data.y • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.x)) +
               data.γbar.dpow p (data.x * data.y) •
                (data.γbar.dpow (p - 1) (data.x * data.y) •
                  (data.x • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.y +
                   data.y • crystallineOmegaD_derivation
                    (envelopeBaseMap data) data.γbar p data.x)))) =
          (((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x ^ 2) •
              (data.γbar.dpow (p - 1) (data.y ^ 2) •
                (data.y • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.y))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x ^ 2) •
              (data.γbar.dpow (p - 1) (data.y ^ 2) •
                (data.y • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.y))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.y ^ 2) •
              (data.γbar.dpow (p - 1) (data.x ^ 2) •
                (data.x • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.x))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.y ^ 2) •
              (data.γbar.dpow (p - 1) (data.x ^ 2) •
                (data.x • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.x))) -
          (((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x * data.y) •
              (data.γbar.dpow (p - 1) (data.x * data.y) •
                (data.x • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.y))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x * data.y) •
              (data.γbar.dpow (p - 1) (data.x * data.y) •
                (data.y • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.x))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x * data.y) •
              (data.γbar.dpow (p - 1) (data.x * data.y) •
                (data.x • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.y))) +
           ((p - 1).factorial : data.D) •
            (data.γbar.dpow p (data.x * data.y) •
              (data.γbar.dpow (p - 1) (data.x * data.y) •
                (data.y • crystallineOmegaD_derivation
                  (envelopeBaseMap data) data.γbar p data.x))))) := by
            simp only [smul_add, smul_sub, smul_smul, mul_assoc, mul_comm, mul_left_comm]
            abel
        _ = 0 := by
          rw [hterm_x, hterm_y]
          abel


theorem tau_ne_zero {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : tau data ≠ 0 := by
  obtain ⟨δ, hδ, _⟩ := Ideal.existsUnique_dividedPowers_of_isDpowPrime p
    (RingHom.ker (witnessToCoordinate p)) (witness_primeToP_isUnit p)
    (witnessDpowPrime p) (witnessDpowPrime_isDpowPrime p)
  intro hzero
  have h := tau_maps_to_uv data δ hδ (completedToWitness data δ hδ)
    (completedToWitness_spec data δ hδ).1 (completedToWitness_spec data δ hδ).2
  rw [hzero, map_zero] at h
  exact witnessUv_ne_zero p h.symm

/-- Completed polynomial Frobenius kills the distinguished element. -/
theorem sigma_tau {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    completedFrobenius data (tau data) = 0 := by
  obtain ⟨hx2, hxy, hy2⟩ := completed_quadratics_mem data
  have hp := (Fact.out : p.Prime)
  have hcoord (i : Coord) : completedFrobenius data
      (polynomialToCompleted data (MvPolynomial.X i)) =
      polynomialToCompleted data (MvPolynomial.X i) ^ p := by
    have h := DFunLike.congr_fun (completedFrobenius_spec data).1 (MvPolynomial.X i)
    change completedFrobenius data (polynomialToCompleted data (MvPolynomial.X i)) =
      polynomialToCompleted data (polynomialFrobenius p (MvPolynomial.X i)) at h
    rw [polynomialFrobenius_X, map_pow] at h
    exact h
  have hσx : completedFrobenius data data.x = data.x ^ p := hcoord .x
  have hσy : completedFrobenius data data.y = data.y ^ p := hcoord .y
  have hσx2 : completedFrobenius data (data.x ^ 2) = (data.x ^ 2) ^ p := by
    rw [map_pow, hσx, ← pow_mul, ← pow_mul, Nat.mul_comm p 2]
  have hσy2 : completedFrobenius data (data.y ^ 2) = (data.y ^ 2) ^ p := by
    rw [map_pow, hσy, ← pow_mul, ← pow_mul, Nat.mul_comm p 2]
  have hσxy : completedFrobenius data (data.x * data.y) = (data.x * data.y) ^ p := by
    rw [map_mul, hσx, hσy, mul_pow]
  have hd (z : data.D) (hz : z ∈ completedIdeal p data.E data.hE) :
      data.γbar.dpow p (z ^ p) = z ^ (p * (p - 1)) * data.γbar.dpow p z := by
    have he : z ^ p = z ^ (p - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    rw [he, data.γbar.dpow_mul hz, ← pow_mul, Nat.mul_comm (p - 1) p]
  have heq : completedFrobenius data (tau data) =
      (data.x ^ 2) ^ (p * (p - 1)) * (data.y ^ 2) ^ (p * (p - 1)) * tau data := by
    rw [tau, map_sub, map_mul, map_pow,
      (completedFrobenius_spec data).2.map_dpow hx2,
      (completedFrobenius_spec data).2.map_dpow hy2,
      (completedFrobenius_spec data).2.map_dpow hxy,
      hσx2, hσy2, hσxy, hd _ hx2, hd _ hy2, hd _ hxy]
    simp only [mul_pow, pow_two]
    ring
  have hfac : (p.factorial : data.D) = (p : data.D) * ((p - 1).factorial : data.D) := by
    have h := Nat.factorial_succ (p - 1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : data.D)) h
  have hkill : (data.x ^ 2) ^ p * tau data = 0 := by
    rw [← data.γbar.factorial_mul_dpow_eq_pow hx2]
    calc
      (p.factorial : data.D) * data.γbar.dpow p (data.x ^ 2) * tau data =
          (((p - 1).factorial : data.D) * data.γbar.dpow p (data.x ^ 2)) *
            ((p : data.D) * tau data) := by rw [hfac]; ring
      _ = 0 := by rw [tau_p_mul, mul_zero]
  have hpq : p * (p - 1) = p + p * (p - 2) := by
    have := hp.two_le
    rw [show p - 1 = 1 + (p - 2) by omega, Nat.mul_add, Nat.mul_one]
  rw [heq, hpq, pow_add]
  calc
    (data.x ^ 2) ^ p * (data.x ^ 2) ^ (p * (p - 2)) *
        (data.y ^ 2) ^ (p + p * (p - 2)) * tau data =
        ((data.x ^ 2) ^ (p * (p - 2)) * (data.y ^ 2) ^ (p + p * (p - 2))) *
          ((data.x ^ 2) ^ p * tau data) := by ring
    _ = 0 := by rw [hkill, mul_zero]

/-- The additive subgroup of elements with zero completed relative differential. -/
def closedForms {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : AddSubgroup data.D :=
  (crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p).toAddMonoidHom.ker

/-- The abelian group of closed elements of the completed envelope. -/
def deRhamH0 {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) : AddCommGrpCat.{0} :=
  .of (closedForms data)

/-- Completed Frobenius preserves the kernel of the completed derivation. -/
theorem completedFrobenius_preserves_closedForms {p : ℕ} [Fact p.Prime]
    (data : EnvelopeData p) (z : data.D) (hz : z ∈ closedForms data) :
    completedFrobenius data z ∈ closedForms data := by
  change (crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p).toAddMonoidHom z = 0 at hz
  change (crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p).toAddMonoidHom
      (completedFrobenius data z) = 0
  have hbase : (polynomialFrobenius p).toRingHom.comp
      (algebraMap ℤ_[p] (polynomialRing p)) = algebraMap ℤ_[p] (polynomialRing p) := by
    apply RingHom.ext
    intro a
    exact (polynomialFrobenius p).commutes a
  have hA : (completedFrobenius data).comp (envelopeBaseMap data) = envelopeBaseMap data := by
    change (completedFrobenius data).comp
        ((polynomialToCompleted data).comp (algebraMap ℤ_[p] (polynomialRing p))) = _
    calc
      (completedFrobenius data).comp
          ((polynomialToCompleted data).comp (algebraMap ℤ_[p] (polynomialRing p))) =
          ((completedFrobenius data).comp (polynomialToCompleted data)).comp
            (algebraMap ℤ_[p] (polynomialRing p)) := (RingHom.comp_assoc _ _ _).symm
      _ = ((polynomialToCompleted data).comp (polynomialFrobenius p).toRingHom).comp
            (algebraMap ℤ_[p] (polynomialRing p)) := by rw [(completedFrobenius_spec data).1]
      _ = (polynomialToCompleted data).comp
            ((polynomialFrobenius p).toRingHom.comp
              (algebraMap ℤ_[p] (polynomialRing p))) := RingHom.comp_assoc _ _ _
      _ = (polynomialToCompleted data).comp (algebraMap ℤ_[p] (polynomialRing p)) := by rw [hbase]
  have hDP := (completedFrobenius_spec data).2
  have hmap := Connection.Adic.completedFormsMap_derivation
    (envelopeBaseMap data) (envelopeBaseMap data) data.γbar data.γbar
    (completedFrobenius data) hA hDP p z
  have hz' : AdicCompletion.of (Ideal.span {(p : data.D)})
      (KaehlerDifferential.DeRham.dividedPowerDifferential
        (envelopeBaseMap data) data.γbar)
      (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
        (envelopeBaseMap data) data.γbar z) = 0 := by
    rw [← crystallineOmegaD_derivation_apply (envelopeBaseMap data) data.γbar p z]
    exact hz
  rw [hz', map_zero] at hmap
  change crystallineOmegaD_derivation (envelopeBaseMap data) data.γbar p
      (completedFrobenius data z) = 0
  rw [crystallineOmegaD_derivation_apply]
  exact hmap.symm

/-- The restriction of completed Frobenius to closed elements. -/
def frobeniusOnClosedForms {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    closedForms data →+ closedForms data :=
  ((completedFrobenius data).toAddMonoidHom.restrict (closedForms data)).codRestrict
    (closedForms data) (fun z ↦ completedFrobenius_preserves_closedForms data z z.property)

end Crystalline.SquaredOrigin
