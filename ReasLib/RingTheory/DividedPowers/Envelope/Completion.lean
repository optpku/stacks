module

public import ReasLib.RingTheory.DividedPowers.Envelope.FiniteStage
public import ReasLib.RingTheory.DividedPowers.AdicCompletion
public import ReasLib.RingTheory.DividedPowers.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.AdicCompletion.Congruence

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DividedPowers.PAdic
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (J : Ideal P) (hIJ : Ideal.map (algebraMap A P) I ≤ J)

/-- The divided-power ring on the principal-adic completion of an envelope. -/
def completionRing
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    DividedPowerRing :=
  DividedPowerRing.of (AdicCompletion (Ideal.span {(p : E.D)}) E.D)
    (RingHom.ker (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)) γhat

/-- The canonical map from the envelope ring to its completed divided-power ring. -/
noncomputable def completionMap
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    E.D →+* completionRing p A P I γ J hIJ E N hN γhat :=
  algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)

/-- The completion map is the algebra map into the underlying adic completion. -/
theorem completionMap_spec
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    completionMap p A P I γ J hIJ E N hN γhat =
      algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D) := rfl

/-- The distinguished ideal of `completionRing` is the kernel of its quotient map. -/
theorem completionRing_ideal
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    (completionRing p A P I γ J hIJ E N hN γhat).ideal =
      RingHom.ker (AdicCompletion.toQuotient
        (Ideal.span {(p : E.D)}) E.D.ideal N hN) := rfl

/-- The divided-power quotient of an envelope by the `e`th power of `(p)`. -/
def envelopeQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) : DividedPowerRing :=
  DividedPowerRing.of (E.D ⧸ Ideal.span {(p : E.D)} ^ e)
    (Ideal.map (Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e)) E.D.ideal)
    (DividedPowers.Quotient.dividedPowers E.D.dividedPowers hstable)

/-- The distinguished ideal of `envelopeQuotient` is the image of the envelope ideal. -/
theorem envelopeQuotient_ideal
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    (envelopeQuotient p A P I γ J hIJ E e hstable).ideal =
      Ideal.map (Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e)) E.D.ideal := rfl

/-- The divided-power quotient of the completed envelope by the `e`th power of `(p)`. -/
def completionQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) : DividedPowerRing :=
  DividedPowerRing.of
    (completionRing p A P I γ J hIJ E N hN γhat ⧸
      Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)
    ((completionRing p A P I γ J hIJ E N hN γhat).ideal.map
      (Ideal.Quotient.mk (Ideal.span
        {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)))
    (DividedPowers.Quotient.dividedPowers
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers hstableHat)

/-- The distinguished ideal of `completionQuotient` is the induced completion ideal. -/
theorem completionQuotient_ideal
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) :
    (completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat).ideal =
      (completionRing p A P I γ J hIJ E N hN γhat).ideal.map
        (Ideal.Quotient.mk (Ideal.span
          {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)) := rfl

/-- Named application of the canonical completed envelope ring. -/
noncomputable abbrev envelopeCompletionRing
    (p : ℕ) [Fact (Nat.Prime p)]
    (A P : Type u) [CommRing A] [CommRing P]
    (I : Ideal A) (γ : DividedPowers I)
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (J : Ideal P)
    (hIJ : Ideal.map (algebraMap A P) I ≤ J)
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    DividedPowerRing :=
  completionRing p A P I γ J hIJ E N hN γhat
/-- The compatible divided powers on the principal-adic completion, computed on stable
quotients at exponent `e + 2 * N` and then reduced to exponent `e`. -/
noncomputable def envelopeCompletionDividedPowers
    {p : ℕ} [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal) :
    DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)) where
  dpow k x := by
    classical
    exact if x ∈ RingHom.ker
        (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN) then
      ⟨fun e ↦
        Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _).symm)
          (Ideal.Quotient.factorPow (Ideal.span {(p : E.D)}) (Nat.le_add_right e (2 * N))
            (DividedPowers.Quotient.dpow E.D.dividedPowers
              (Ideal.span {(p : E.D)} ^ (e + 2 * N)) k
              (AdicCompletion.evalₐ (Ideal.span {(p : E.D)}) (e + 2 * N) x))),
        by sorry⟩
    else 0
  dpow_null := by
    intro k x hx
    simp [hx]
  dpow_zero := sorry
  dpow_one := sorry
  dpow_mem := sorry
  dpow_add := sorry
  dpow_mul := sorry
  mul_dpow := sorry
  dpow_comp := sorry

/-- Evaluation of the completed divided powers is obtained from the explicit stable
quotient operation. The offset `2 * N` is the principal-power stability bound. -/
theorem envelopeCompletionDividedPowers_dpow_eval
    {p : ℕ} [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (k e : ℕ) (x : AdicCompletion (Ideal.span {(p : E.D)}) E.D)
    (hx : x ∈ RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)) :
    AdicCompletion.evalₐ (Ideal.span {(p : E.D)}) e
        ((envelopeCompletionDividedPowers E N hN).dpow k x) =
      Ideal.Quotient.factorPow (Ideal.span {(p : E.D)}) (Nat.le_add_right e (2 * N))
        (DividedPowers.Quotient.dpow E.D.dividedPowers
          (Ideal.span {(p : E.D)} ^ (e + 2 * N)) k
          (AdicCompletion.evalₐ (Ideal.span {(p : E.D)}) (e + 2 * N) x)) := by
  classical
  simp [envelopeCompletionDividedPowers, RingHom.mem_ker.mp hx,
    AdicCompletion.evalₐ, AdicCompletion.eval]

/-- The completed divided powers extend those on the envelope. -/
theorem envelopeCompletionDividedPowers_isDPMorphism
    {p : ℕ} [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal) :
    DividedPowers.IsDPMorphism E.D.dividedPowers
      (envelopeCompletionDividedPowers E N hN)
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)) := sorry

/-- Compatible divided powers on the envelope completion are unique. -/
theorem envelopeCompletionDividedPowers_unique
    {p : ℕ} [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))) :
    γhat = envelopeCompletionDividedPowers E N hN := sorry

/-- The completion map into `envelopeCompletionRing`. -/
noncomputable abbrev envelopeCompletionMap
    (p : ℕ) [Fact (Nat.Prime p)]
    (A P : Type u) [CommRing A] [CommRing P]
    (I : Ideal A) (γ : DividedPowers I)
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (J : Ideal P)
    (hIJ : Ideal.map (algebraMap A P) I ≤ J)
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    E.D →+* envelopeCompletionRing p A P I γ J hIJ E N hN γhat :=
  completionMap p A P I γ J hIJ E N hN γhat

/-- The quotient map from the completed envelope to the presented target. -/
noncomputable def envelopeCompletionToC
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P C : Type u} [CommRing A] [CommRing P] [CommRing C]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (π : P →+* C) (hπ : Function.Surjective π)
    {J : Ideal P} (hJ : J = RingHom.ker π)
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    envelopeCompletionRing p A P I γ J hIJ E N hN γhat →+* C :=
  (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
      (envelopeToC_ideal π hπ hJ E hE)).comp
    (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)

/-- Restriction of the completed quotient to the original envelope recovers its quotient. -/
theorem envelopeCompletionToC_comp_algebraMap
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P C : Type u} [CommRing A] [CommRing P] [CommRing C]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (π : P →+* C) (hπ : Function.Surjective π)
    {J : Ideal P} (hJ : J = RingHom.ker π)
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    (envelopeCompletionToC p π hπ hJ E hE N hN γhat).comp
        (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)) =
      envelopeToC π hπ hJ E hE := by
  have hq := AdicCompletion.toQuotient_comp_algebraMap
    (Ideal.span {(p : E.D)}) E.D.ideal N hN
  let g := Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
    (envelopeToC_ideal π hπ hJ E hE)
  exact (RingHom.comp_assoc
    (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))
    (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)
    g).trans
      ((congrArg (fun q : E.D →+* E.D ⧸ E.D.ideal ↦ g.comp q) hq).trans
        (Ideal.Quotient.lift_comp_mk _ _ _))

/-- The divided-power base morphism into the completed envelope. -/
noncomputable def envelopeCompletionBase
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))) :
    DividedPowers.DPMorphism γ
      (envelopeCompletionRing p A P I γ J hIJ E N hN γhat).dividedPowers :=
  DividedPowers.DPMorphism.comp (DividedPowers.DPMorphism.mk' hγhat) E.base

/-- The induced completion quotient is surjective. -/
theorem envelopeCompletionToC_surjective
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P C : Type u} [CommRing A] [CommRing P] [CommRing C]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (π : P →+* C) (hπ : Function.Surjective π)
    {J : Ideal P} (hJ : J = RingHom.ker π)
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    Function.Surjective (envelopeCompletionToC p π hπ hJ E hE N hN γhat) := by
  intro c
  obtain ⟨b, rfl⟩ := hπ c
  refine ⟨completionMap p A P I γ J hIJ E N hN γhat (E.toD b), ?_⟩
  change (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
      (envelopeToC_ideal π hπ hJ E hE))
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN
        (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D) (E.toD b))) = π b
  have hq := congrArg (fun q : E.D →+* E.D ⧸ E.D.ideal => q (E.toD b))
    (AdicCompletion.toQuotient_comp_algebraMap
      (Ideal.span {(p : E.D)}) E.D.ideal N hN)
  have hq' :
      AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN
          (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D) (E.toD b)) =
        Ideal.Quotient.mk E.D.ideal (E.toD b) := by
    simpa only [RingHom.comp_apply] using hq
  rw [hq', Ideal.Quotient.lift_mk]
  have hc : (envelopeToC π hπ hJ E hE).comp E.toD = π :=
    envelopeToC_comp π hπ hJ E hE
  have hc' := congrArg (fun q : P →+* C => q b) hc
  simpa only [RingHom.comp_apply] using hc'

/-- The kernel of the induced completion quotient is the completed distinguished ideal. -/
theorem envelopeCompletionToC_ker
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P C : Type u} [CommRing A] [CommRing P] [CommRing C]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (π : P →+* C) (hπ : Function.Surjective π)
    {J : Ideal P} (hJ : J = RingHom.ker π)
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    RingHom.ker (envelopeCompletionToC p π hπ hJ E hE N hN γhat) =
      (envelopeCompletionRing p A P I γ J hIJ E N hN γhat).ideal := sorry

/-- The completed base and quotient maps make the base square commute. -/
theorem envelopeCompletionToC_comm
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P C : Type u} [CommRing A] [CommRing P] [CommRing C]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] (f : A →+* C) (π : P →+* C) (hπ : Function.Surjective π)
    (hπ_A : π.comp (algebraMap A P) = f)
    {J : Ideal P} (hJ : J = RingHom.ker π)
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))) :
    (envelopeCompletionToC p π hπ hJ E hE N hN γhat).comp
        (envelopeCompletionBase p E N hN γhat hγhat).toRingHom = f := by
  rw [envelopeCompletionToC, envelopeCompletionBase]
  change (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
      (envelopeToC_ideal π hπ hJ E hE)).comp
      ((AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN).comp
        ((algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)).comp
          E.base.toRingHom)) = f
  have hq := AdicCompletion.toQuotient_comp_algebraMap
    (Ideal.span {(p : E.D)}) E.D.ideal N hN
  have hc := envelopeToC_comp π hπ hJ E hE
  calc
    (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
        (envelopeToC_ideal π hπ hJ E hE)).comp
        ((AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN).comp
          ((algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)).comp
            E.base.toRingHom)) =
      (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
        (envelopeToC_ideal π hπ hJ E hE)).comp
        (((AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN).comp
          (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))).comp
            E.base.toRingHom) := by simp only [RingHom.comp_assoc]
    _ = (Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
        (envelopeToC_ideal π hπ hJ E hE)).comp
        ((Ideal.Quotient.mk E.D.ideal).comp E.base.toRingHom) := by rw [hq]
    _ = ((Ideal.Quotient.lift E.D.ideal (envelopeToC π hπ hJ E hE)
        (envelopeToC_ideal π hπ hJ E hE)).comp
          (Ideal.Quotient.mk E.D.ideal)).comp E.base.toRingHom := by
      rw [RingHom.comp_assoc]
    _ = (envelopeToC π hπ hJ E hE).comp E.base.toRingHom := by
      rw [Ideal.Quotient.lift_comp_mk]
    _ = π.comp (algebraMap A P) := by
      rw [E.base_toD, ← RingHom.comp_assoc, hc]
    _ = f := hπ_A

/-- The envelope completion is p-adically complete. -/
theorem envelopeCompletion_isAdicComplete
    (p : ℕ) [Fact (Nat.Prime p)]
    {A P : Type u} [CommRing A] [CommRing P]
    {I : Ideal A} {γ : DividedPowers I}
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    [Algebra A P] {J : Ideal P}
    {hIJ : Ideal.map (algebraMap A P) I ≤ J}
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN))) :
    IsAdicComplete
      (Ideal.span
        ({(p : envelopeCompletionRing p A P I γ J hIJ E N hN γhat)} :
          Set (envelopeCompletionRing p A P I γ J hIJ E N hN γhat)))
      (envelopeCompletionRing p A P I γ J hIJ E N hN γhat) := by
  let R := AdicCompletion (Ideal.span {(p : E.D)}) E.D
  change IsAdicComplete (Ideal.span {(p : R)}) R
  have hmap : Ideal.span {(p : R)} =
      (Ideal.span {(p : E.D)}).map (algebraMap E.D R) := by
    rw [Ideal.map_span]
    simp [R]
  rw [hmap]
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p : E.D))
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (C : Type u) [CommRing C]
variable (f : A →+* C) (π : P →+* C)
variable (hπ_A : π.comp (algebraMap A P) = f)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (J : Ideal P) (hJ : J = RingHom.ker π)
variable (hIJ : Ideal.map (algebraMap A P) I ≤ J)

/-- The principal powers of `p` in the envelope coincide with powers of the principal ideal. -/
theorem envelope_span_pow_eq (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (e : ℕ) :
    Ideal.span {(p : E.D)} ^ e = Ideal.span {((p : E.D) ^ e)} := by
  exact Ideal.span_singleton_pow (p : E.D) e

/-- Evaluation from the completion through `p^e` annihilates the corresponding power of `p`. -/
theorem completionQuotient_toEnvelope_ker
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ) :
    Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ≤
      RingHom.ker
        (AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
          (Ideal.span {(p : E.D)} ^ e) e le_rfl) := by
  change Ideal.span {(p : AdicCompletion (Ideal.span {(p : E.D)}) E.D)} ^ e ≤
    RingHom.ker (AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
      (Ideal.span {(p : E.D)} ^ e) e le_rfl)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp only [AdicCompletion.toQuotient, RingHom.comp_apply, map_pow, map_natCast]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) e)

/-- The algebra map into the completion annihilates `p^e` after quotienting the completion. -/
theorem envelopeQuotient_toCompletion_ker
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ) :
    Ideal.span {(p : E.D)} ^ e ≤
      RingHom.ker
        ((Ideal.Quotient.mk
            (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)).comp
          (completionMap p A P I γ J hIJ E N hN γhat)) := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp only [RingHom.comp_apply, map_pow, map_natCast]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) e)

/-- The canonical ring map `D^∧ / p^e D^∧ → D / p^e D`. -/
noncomputable def completionQuotientToEnvelopeRingHom
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat →+*
      envelopeQuotient p A P I γ J hIJ E e hstable :=
  Ideal.Quotient.lift _
    (AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
      (Ideal.span {(p : E.D)} ^ e) e le_rfl)
    (completionQuotient_toEnvelope_ker p A P I γ J hIJ E N hN γhat e)

/-- The canonical ring map `D / p^e D → D^∧ / p^e D^∧`. -/
noncomputable def envelopeQuotientToCompletionRingHom
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal))
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) :
    envelopeQuotient p A P I γ J hIJ E e hstable →+*
      completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk
        (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e)).comp
      (completionMap p A P I γ J hIJ E N hN γhat))
    (envelopeQuotient_toCompletion_ker p A P I γ J hIJ E N hN γhat e)

private theorem completion_factorPow_eval {R : Type*} [CommRing R]
    (K : Ideal R) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion K R) :
    Ideal.Quotient.factorPow K h (AdicCompletion.evalₐ K n x) =
      AdicCompletion.evalₐ K m x := by
  change Ideal.Quotient.factorPow K h
      (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val n)) =
    Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val m)
  rw [← x.property h]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← ha]
  rfl

private theorem completion_sub_mem_map_pow {R : Type*} [CommRing R]
    (K : Ideal R) (hK : K.FG) (n : ℕ)
    (x : AdicCompletion K R) (a : R)
    (ha : AdicCompletion.evalₐ K n x = Ideal.Quotient.mk (K ^ n) a) :
    x - algebraMap R (AdicCompletion K R) a ∈
      Ideal.map (algebraMap R (AdicCompletion K R)) (K ^ n) := by
  have h : AdicCompletion.eval K R n (x - algebraMap R _ a) = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval K _ (le_of_eq (Ideal.mul_top _).symm)]
    simp [ha]
  have h' : x - algebraMap R (AdicCompletion K R) a ∈
      K ^ n • (⊤ : Submodule R (AdicCompletion K R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hK]
    exact h
  simpa only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] using h'

private theorem completion_eval_mem_ideal {R : Type*} [CommRing R] {I : Ideal R}
    (K : Ideal R) (N : ℕ) (hN : K ^ N ≤ I)
    (n : ℕ) (hn : N ≤ n) (x : AdicCompletion K R)
    (hx : x ∈ RingHom.ker (AdicCompletion.toQuotient K I N hN)) :
    AdicCompletion.evalₐ K n x ∈ I.map (Ideal.Quotient.mk (K ^ n)) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K n x)
  have hcomp : (Ideal.Quotient.factor hN).comp
      (Ideal.Quotient.factorPow K hn) =
      Ideal.Quotient.factor ((Ideal.pow_le_pow_right hn).trans hN) := by
    ext a
    rfl
  have haI : a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := RingHom.mem_ker.mp hx
    change Ideal.Quotient.factor hN (AdicCompletion.evalₐ K N x) = 0 at h
    rw [← completion_factorPow_eval K hn x] at h
    rw [← RingHom.comp_apply, hcomp, ← ha] at h
    exact h
  rw [← ha]
  exact Ideal.mem_map_of_mem _ haI

/-- The ring map `D^∧ / p^e D^∧ → D / p^e D` preserves divided powers. -/
theorem completionQuotientToEnvelopeRingHom_isDPMorphism
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    DividedPowers.IsDPMorphism
      (completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat).dividedPowers
      (envelopeQuotient p A P I γ J hIJ E e hstable).dividedPowers
      (completionQuotientToEnvelopeRingHom p A P I γ J hIJ E N hN γhat e
        hstableHat hstable) := by
  let K : Ideal E.D := Ideal.span {(p : E.D)}
  let H := completionRing p A P I γ J hIJ E N hN γhat
  let Q := completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat
  let q : H →+* Q := Ideal.Quotient.mk (Ideal.span {(p : H)} ^ e)
  let c : E.D →+* H := completionMap p A P I γ J hIJ E N hN γhat
  let g := completionQuotientToEnvelopeRingHom p A P I γ J hIJ E N hN γhat e
    hstableHat hstable
  have hc : IsDPMorphism E.D.dividedPowers H.dividedPowers c := hγhat
  have hf : IsDPMorphism E.D.dividedPowers Q.dividedPowers (q.comp c) :=
    (Quotient.isDPMorphism H.dividedPowers hstableHat).comp Q.dividedPowers hc
  have hmap : (K ^ e).map (algebraMap E.D (AdicCompletion K E.D)) =
      Ideal.span {(p : H)} ^ e := by
    rw [Ideal.map_pow, Ideal.map_span]
    simp [K, H, completionRing]
    rfl
  have heq : Q.ideal = E.D.ideal.map (q.comp c) := by
    change H.ideal.map q = E.D.ideal.map (q.comp c)
    rw [← Ideal.map_map]
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      obtain ⟨a, ha, hastage⟩ := (Ideal.mem_map_iff_of_surjective _
        Ideal.Quotient.mk_surjective).mp
        (completion_eval_mem_ideal K N hN (e + N) (by omega) x hx)
      have heval : AdicCompletion.evalₐ K e x = Ideal.Quotient.mk (K ^ e) a := by
        rw [← completion_factorPow_eval K (show e ≤ e + N by omega) x,
          ← hastage]
        rfl
      have hmem := completion_sub_mem_map_pow K
        (Submodule.fg_span_singleton _) e x a heval
      rw [hmap] at hmem
      have hxq : q x = q (c a) := Ideal.Quotient.eq.mpr hmem
      change q x ∈ (E.D.ideal.map c).map q
      rw [hxq]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
    · exact Ideal.map_mono hc.ideal_comp
  have hgf : g.comp (q.comp c) = Ideal.Quotient.mk (K ^ e) := by
    ext a
    change AdicCompletion.toQuotient K (K ^ e) e le_rfl
      (algebraMap E.D (AdicCompletion K E.D) a) = Ideal.Quotient.mk (K ^ e) a
    simp [AdicCompletion.toQuotient]
  apply IsDPMorphism.of_comp E.D.dividedPowers Q.dividedPowers
    (envelopeQuotient p A P I γ J hIJ E e hstable).dividedPowers
    (q.comp c) g heq hf
  rw [hgf]
  exact Quotient.isDPMorphism E.D.dividedPowers hstable

/-- The ring map `D / p^e D → D^∧ / p^e D^∧` preserves divided powers. -/
theorem envelopeQuotientToCompletionRingHom_isDPMorphism
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal))
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) :
    DividedPowers.IsDPMorphism
      (envelopeQuotient p A P I γ J hIJ E e hstable).dividedPowers
      (completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat).dividedPowers
      (envelopeQuotientToCompletionRingHom p A P I γ J hIJ E N hN γhat e
        hstable hstableHat) := by
  apply DividedPowers.IsDPMorphism.of_comp E.D.dividedPowers _ _
    (Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e))
    (envelopeQuotientToCompletionRingHom p A P I γ J hIJ E N hN γhat e
      hstable hstableHat) rfl
    (DividedPowers.Quotient.isDPMorphism E.D.dividedPowers hstable)
  have hγ : DividedPowers.IsDPMorphism E.D.dividedPowers
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (completionMap p A P I γ J hIJ E N hN γhat) := hγhat
  convert
    (DividedPowers.Quotient.isDPMorphism
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers hstableHat).comp
      (completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat).dividedPowers hγ using 1
  ext a
  rfl

/-- The named divided-power morphism `D^∧ / p^e D^∧ ⟶ D / p^e D`. -/
noncomputable def completionQuotientToEnvelopeQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat ⟶
      envelopeQuotient p A P I γ J hIJ E e hstable :=
  DividedPowers.DPMorphism.mk'
    (completionQuotientToEnvelopeRingHom_isDPMorphism p A P I γ J hIJ E N hN γhat hγhat e
      hstableHat hstable)

/-- The named divided-power morphism `D / p^e D ⟶ D^∧ / p^e D^∧`. -/
noncomputable def envelopeQuotientToCompletionQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal))
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal)) :
    envelopeQuotient p A P I γ J hIJ E e hstable ⟶
      completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat :=
  DividedPowers.DPMorphism.mk'
    (envelopeQuotientToCompletionRingHom_isDPMorphism p A P I γ J hIJ E N hN γhat hγhat e
      hstable hstableHat)

/-- The comparison to the ordinary quotient followed by the reverse comparison is the identity on the completed quotient. -/
theorem completionQuotient_hom_inv_id
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    completionQuotientToEnvelopeQuotient p A P I γ J hIJ E N hN γhat hγhat e
        hstableHat hstable ≫
      envelopeQuotientToCompletionQuotient p A P I γ J hIJ E N hN γhat hγhat e
        hstable hstableHat = 𝟙 _ := by
  apply DPMorphism.ext
  funext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : E.D)}) e x)
  have hq : AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
      (Ideal.span {(p : E.D)} ^ e) e le_rfl x =
      Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e) a := by
    simpa [AdicCompletion.toQuotient] using ha.symm
  change envelopeQuotientToCompletionRingHom p A P I γ J hIJ E N hN γhat e
      hstable hstableHat
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
        (Ideal.span {(p : E.D)} ^ e) e le_rfl x) = Ideal.Quotient.mk _ x
  rw [hq]
  change Ideal.Quotient.mk _ (completionMap p A P I γ J hIJ E N hN γhat a) =
    Ideal.Quotient.mk _ x
  symm
  apply Ideal.Quotient.eq.mpr
  have hmem := completion_sub_mem_map_pow (Ideal.span {(p : E.D)})
    (Submodule.fg_span_singleton _) e x a ha.symm
  have hmap : Ideal.map (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D))
      (Ideal.span {(p : E.D)} ^ e) =
      Ideal.span {(p : AdicCompletion (Ideal.span {(p : E.D)}) E.D)} ^ e := by
    rw [Ideal.map_pow, Ideal.map_span]
    simp
  rw [hmap] at hmem
  exact hmem

/-- The reverse comparison followed by the comparison to the ordinary quotient is the identity on the ordinary quotient. -/
theorem completionQuotient_inv_hom_id
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    envelopeQuotientToCompletionQuotient p A P I γ J hIJ E N hN γhat hγhat e
        hstable hstableHat ≫
      completionQuotientToEnvelopeQuotient p A P I γ J hIJ E N hN γhat hγhat e
        hstableHat hstable = 𝟙 _ := by
  apply DPMorphism.ext
  funext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change AdicCompletion.toQuotient (Ideal.span {(p : E.D)})
      (Ideal.span {(p : E.D)} ^ e) e le_rfl
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D) a) =
    Ideal.Quotient.mk (Ideal.span {(p : E.D)} ^ e) a
  simp [AdicCompletion.toQuotient]

/-- The canonical divided-power isomorphism between the completed and ordinary quotients. -/
noncomputable def completionQuotientIsoEnvelopeQuotient
    (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
    (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)
    (γhat : DividedPowers (RingHom.ker
      (AdicCompletion.toQuotient (Ideal.span {(p : E.D)}) E.D.ideal N hN)))
    (hγhat : DividedPowers.IsDPMorphism E.D.dividedPowers γhat
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)))
    (e : ℕ)
    (hstableHat : DividedPowers.IsSubDPIdeal
      (completionRing p A P I γ J hIJ E N hN γhat).dividedPowers
      (Ideal.span {(p : completionRing p A P I γ J hIJ E N hN γhat)} ^ e ⊓
        (completionRing p A P I γ J hIJ E N hN γhat).ideal))
    (hstable : DividedPowers.IsSubDPIdeal E.D.dividedPowers
      (Ideal.span {(p : E.D)} ^ e ⊓ E.D.ideal)) :
    completionQuotient p A P I γ J hIJ E N hN γhat e hstableHat ≅
      envelopeQuotient p A P I γ J hIJ E e hstable where
  hom := completionQuotientToEnvelopeQuotient p A P I γ J hIJ E N hN γhat hγhat e
    hstableHat hstable
  inv := envelopeQuotientToCompletionQuotient p A P I γ J hIJ E N hN γhat hγhat e
    hstable hstableHat
  hom_inv_id := completionQuotient_hom_inv_id p A P I γ J hIJ E N hN γhat hγhat e
    hstableHat hstable
  inv_hom_id := completionQuotient_inv_hom_id p A P I γ J hIJ E N hN γhat hγhat e
    hstableHat hstable

end DividedPowers.PAdic

namespace DividedPowers.PAdic.CompletionMap

universe v w

variable {S : Type u} {R : Type v} {T : Type w} [CommRing S] [CommRing R] [CommRing T]

/-- Evaluation of a completed ring commutes with reduction to a smaller power. -/
theorem factorPow_eval (K : Ideal S) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion K S) :
    Ideal.Quotient.factorPow K h (AdicCompletion.evalₐ K n x) =
      AdicCompletion.evalₐ K m x := by
  change Ideal.Quotient.factorPow K h
      (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val n)) =
    Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val m)
  rw [← x.property h]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hs]
  rfl

/-- Every ring homomorphism respects the powers of the ideal generated by a natural number. -/
theorem pow_le_comap (p : ℕ) (f : S →+* R) (n : ℕ) :
    Ideal.span {(p : S)} ^ n ≤ (Ideal.span {(p : R)} ^ n).comap f := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    map_pow, map_natCast]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n

/-- The map at level `n`, obtained by evaluating the source completion and applying `f`. -/
def level (p : ℕ) (f : S →+* R) (n : ℕ) :
    AdicCompletion (Ideal.span {(p : S)}) S →+* R ⧸ Ideal.span {(p : R)} ^ n :=
  (Ideal.quotientMap _ f (pow_le_comap p f n)).comp
    (AdicCompletion.evalₐ (Ideal.span {(p : S)}) n).toRingHom

/-- The finite-level maps of a ring homomorphism form a compatible family. -/
theorem level_compatible (p : ℕ) (f : S →+* R) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : R)}) h).comp (level p f n) =
      level p f m := by
  ext x
  have hc (z : S ⧸ Ideal.span {(p : S)} ^ n) :
      Ideal.Quotient.factorPow (Ideal.span {(p : R)}) h
          (Ideal.quotientMap _ f (pow_le_comap p f n) z) =
        Ideal.quotientMap _ f (pow_le_comap p f m)
          (Ideal.Quotient.factorPow (Ideal.span {(p : S)}) h z) := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  change Ideal.Quotient.factorPow _ h
    (Ideal.quotientMap _ f (pow_le_comap p f n) (AdicCompletion.evalₐ _ n x)) = _
  rw [hc, factorPow_eval]
  rfl

/-- Extension of a ring map to the `p`-adic completion of its source, with complete target.
The map is the inverse limit of the explicit finite-level quotient maps. -/
def extend (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (f : S →+* R) :
    AdicCompletion (Ideal.span {(p : S)}) S →+* R :=
  IsAdicComplete.liftRingHom _ (level p f) (level_compatible p f)

/-- At every finite level, extension is the induced map on the specified quotient. -/
theorem mk_extend (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (f : S →+* R)
    (n : ℕ) (x : AdicCompletion (Ideal.span {(p : S)}) S) :
    Ideal.Quotient.mk (Ideal.span {(p : R)} ^ n) (extend p f x) =
      Ideal.quotientMap _ f (pow_le_comap p f n)
        (AdicCompletion.evalₐ (Ideal.span {(p : S)}) n x) :=
  IsAdicComplete.mk_liftRingHom _ (level p f) (level_compatible p f) n x

/-- The extension agrees with the original map on the dense source ring. -/
theorem extend_comp (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (f : S →+* R) :
    (extend p f).comp (algebraMap S (AdicCompletion (Ideal.span {(p : S)}) S)) = f := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' (Ideal.span {(p : R)})
  intro n s
  change Ideal.Quotient.mk _ (extend p f (algebraMap S _ s)) =
    Ideal.Quotient.mk _ (f s)
  simp [extend, level]

/-- A map to a ring in which `p` is nilpotent is determined on the dense source ring. -/
theorem hom_ext (p : ℕ) (hp : IsNilpotent (p : T))
    (f g : AdicCompletion (Ideal.span {(p : S)}) S →+* T)
    (h : f.comp (algebraMap S _) = g.comp (algebraMap S _)) : f = g := by
  obtain ⟨n, hn⟩ := hp
  have hkill (q : AdicCompletion (Ideal.span {(p : S)}) S →+* T) :
      AdicCompletion.extendedIdealPow (Ideal.span {(p : S)}) n ≤ RingHom.ker q := by
    rw [AdicCompletion.extendedIdealPow, Ideal.map_le_iff_le_comap,
      Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    change q (algebraMap S _ ((p : S) ^ n)) = 0
    simpa only [map_pow, map_natCast] using hn
  ext x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : S)}) n x)
  have hx := (AdicCompletion.sub_mem_map_pow_iff_eval_eq
    (Ideal.span {(p : S)}) (Submodule.fg_span_singleton _) n x s).mpr hs.symm
  have hf : f x = f (algebraMap S _ s) :=
    sub_eq_zero.mp (by simpa only [map_sub] using RingHom.mem_ker.mp (hkill f hx))
  have hg : g x = g (algebraMap S _ s) :=
    sub_eq_zero.mp (by simpa only [map_sub] using RingHom.mem_ker.mp (hkill g hx))
  exact hf.trans ((RingHom.congr_fun h s).trans hg.symm)

end DividedPowers.PAdic.CompletionMap
