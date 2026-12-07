module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Hilbert
public import ReasLib.RingTheory.Polynomial.Evaluation
public import ReasLib.RingTheory.Polynomial.Numerical.Representative
public import ReasLib.RingTheory.Polynomial.Numerical.Difference
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel Numerical Polynomials

The core theorem is stated for any ideal with Artinian quotient.  The familiar
Noetherian-local formulation for an ideal of definition is supplied as a thin
specialization for source texts and downstream applications.
-/

@[expose] public section

universe u v

/-! ### Canonical eventual polynomials

The reusable API lives below the Hilbert--Samuel namespace.  The module
argument remains explicit, while the construction is identified by the
invariant (`chiPolynomial` or `phiPolynomial`). -/

namespace Ideal.HilbertSamuel

section Generic

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

private theorem chi_numerical_of_phi (I : Ideal R) [IsArtinianRing (R ⧸ I)]
    (hphi : IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelPhi I M n.toNat).toNat : ℚ))) :
    IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelChi I M n.toNat).toNat : ℚ)) := by
  apply IsNumericalPolynomial.of_sub_pred
  apply hphi.congr
  filter_upwards [Filter.eventually_ge_atTop (1 : ℤ)] with n hn
  have hpos : 0 < n.toNat := by omega
  have hrec := Ideal.hilbertSamuelChi_succ_toNat (M := M) I (n.toNat - 1)
  rw [Nat.sub_add_cancel hpos] at hrec
  have hpred : (n - 1).toNat = n.toNat - 1 := by omega
  rw [hpred, hrec, Nat.cast_add]
  ring

/-- The integer-tail `φ`-function of any Artinian quotient is represented by
an ordinary rational polynomial eventually. -/
@[stacks 00K8 "Artinian-quotient generalization of phi numerical polynomiality"]
theorem exists_phiPolynomial (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    ∃ P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  exact IsNumericalPolynomial.exists_eventuallyEqNat_polynomial
    ((Ideal.AssociatedGraded.intGradeLength_isNumericalPolynomial I M).congr
      (Ideal.AssociatedGraded.intGradeLength_eventuallyEq_phi I M).symm)

/-- The integer-tail `χ`-function of any Artinian quotient is represented by
an ordinary rational polynomial eventually. -/
@[stacks 00K8 "Artinian-quotient generalization of chi numerical polynomiality"]
theorem exists_chiPolynomial (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    ∃ P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  exact IsNumericalPolynomial.exists_eventuallyEqNat_polynomial
    (chi_numerical_of_phi I
      ((Ideal.AssociatedGraded.intGradeLength_isNumericalPolynomial I M).congr
        (Ideal.AssociatedGraded.intGradeLength_eventuallyEq_phi I M).symm))

/-- Short namespace-facing form of the generic `φ` numerical-polynomial API. -/
@[stacks 00K8 "Artinian-quotient phi numerical polynomial"]
theorem phi_isNumericalPolynomial (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelPhi I M n.toNat).toNat : ℚ)) := by
  exact (Ideal.AssociatedGraded.intGradeLength_isNumericalPolynomial I M).congr
    (Ideal.AssociatedGraded.intGradeLength_eventuallyEq_phi I M).symm

/-- Short namespace-facing form of the generic `χ` numerical-polynomial API. -/
@[stacks 00K8 "Artinian-quotient chi numerical polynomial"]
theorem chi_isNumericalPolynomial (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelChi I M n.toNat).toNat : ℚ)) := by
  exact chi_numerical_of_phi I (phi_isNumericalPolynomial (M := M) I)

end Generic

section OfDefinition

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The integer-tail `φ`-function for an ideal of definition is a numerical polynomial. -/
@[stacks 00K8 "ideal-of-definition phi numerical polynomial"]
theorem phi_isNumericalPolynomial_of_isIdealOfDefinition
    (I : Ideal R) (hI : I.IsIdealOfDefinition) :
    IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelPhi I M n.toNat).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact phi_isNumericalPolynomial (M := M) I

/-- The integer-tail `χ`-function for an ideal of definition is a numerical polynomial. -/
@[stacks 00K8 "ideal-of-definition chi numerical polynomial"]
theorem chi_isNumericalPolynomial_of_isIdealOfDefinition
    (I : Ideal R) (hI : I.IsIdealOfDefinition) :
    IsNumericalPolynomial
      (fun n : ℤ ↦ ((Ideal.hilbertSamuelChi I M n.toNat).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact chi_isNumericalPolynomial (M := M) I

/-- An ideal-of-definition `φ`-function has an eventual rational polynomial representative. -/
@[stacks 09CA "ideal-of-definition phi polynomial existence"]
theorem exists_phiPolynomial_of_isIdealOfDefinition
    (I : Ideal R) (hI : I.IsIdealOfDefinition) :
    ∃ P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact exists_phiPolynomial (M := M) I

/-- An ideal-of-definition `χ`-function has an eventual rational polynomial representative. -/
@[stacks 00KA "ideal-of-definition chi polynomial existence"]
theorem exists_chiPolynomial_of_isIdealOfDefinition
    (I : Ideal R) (hI : I.IsIdealOfDefinition) :
    ∃ P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact exists_chiPolynomial (M := M) I

end OfDefinition

section Canonical

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- A totalized candidate for the rational polynomial representing the Hilbert--Samuel
`φ`-function of `I`.  Read it as a genuine representative only through
`phiPolynomial_eventuallyEqNat_iff` or a specification theorem. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial"]
noncomputable def phiPolynomial : Polynomial ℚ :=
  Polynomial.eventualRepresentative
    (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ))

/-- A totalized candidate for the rational polynomial representing the Hilbert--Samuel
`χ`-function of `I`.  Read it as a genuine representative only through
`chiPolynomial_eventuallyEqNat_iff` or a specification theorem. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial"]
noncomputable def chiPolynomial : Polynomial ℚ :=
  Polynomial.eventualRepresentative
    (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ))

/-- The totalized `φ` candidate is an eventual representative exactly when such a representative
exists. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial existence characterization"]
theorem phiPolynomial_eventuallyEqNat_iff :
    (phiPolynomial I M).EventuallyEqNat
        (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) ↔
      ∃ P : Polynomial ℚ,
        P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  exact Polynomial.eventualRepresentative_eventuallyEqNat_iff

/-- The totalized `χ` candidate is an eventual representative exactly when such a representative
exists. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial existence characterization"]
theorem chiPolynomial_eventuallyEqNat_iff :
    (chiPolynomial I M).EventuallyEqNat
        (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) ↔
      ∃ P : Polynomial ℚ,
        P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  exact Polynomial.eventualRepresentative_eventuallyEqNat_iff

variable [IsNoetherianRing R] [Module.Finite R M] [IsArtinianRing (R ⧸ I)]

/-- There is a unique eventual rational polynomial representing the `φ`-function of `I`. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial uniqueness"]
theorem existsUnique_phiPolynomial :
    ∃! P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  obtain ⟨P, hP⟩ := exists_phiPolynomial (M := M) I
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  apply Polynomial.eq_of_eventuallyEq_eval_nat
  filter_upwards [hQ, hP] with n hQn hPn
  exact hQn.trans hPn.symm

/-- There is a unique eventual rational polynomial representing the `χ`-function of `I`. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial uniqueness"]
theorem existsUnique_chiPolynomial :
    ∃! P : Polynomial ℚ,
      P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  obtain ⟨P, hP⟩ := exists_chiPolynomial (M := M) I
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  apply Polynomial.eq_of_eventuallyEq_eval_nat
  filter_upwards [hQ, hP] with n hQn hPn
  exact hQn.trans hPn.symm

/-- The selected `φ`-polynomial agrees with the Hilbert--Samuel `φ`-function eventually. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial specification"]
theorem phiPolynomial_spec :
    (phiPolynomial I M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  exact (phiPolynomial_eventuallyEqNat_iff I M).mpr
    (exists_phiPolynomial (M := M) I)

/-- The selected `χ`-polynomial agrees with the Hilbert--Samuel `χ`-function eventually. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial specification"]
theorem chiPolynomial_spec :
    (chiPolynomial I M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  exact (chiPolynomial_eventuallyEqNat_iff I M).mpr
    (exists_chiPolynomial (M := M) I)

/-- Any eventual representative of the `φ`-function of `I` is `phiPolynomial I M`. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial uniqueness bridge"]
theorem eq_phiPolynomial {P : Polynomial ℚ}
    (hP : P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ))) :
    P = phiPolynomial I M := by
  exact Polynomial.eq_eventualRepresentative hP

/-- Any eventual representative of the `χ`-function of `I` is `chiPolynomial I M`. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial uniqueness bridge"]
theorem eq_chiPolynomial {P : Polynomial ℚ}
    (hP : P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ))) :
    P = chiPolynomial I M := by
  exact Polynomial.eq_eventualRepresentative hP

/-- A polynomial eventually represents the `φ`-function of `I` exactly when it equals the selected
representative. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial characterization"]
theorem eventuallyEq_phi_iff_eq_phiPolynomial (P : Polynomial ℚ) :
    P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) ↔
      P = phiPolynomial I M := by
  constructor
  · exact eq_phiPolynomial I M
  · rintro rfl
    exact phiPolynomial_spec I M

/-- A polynomial eventually represents the `χ`-function of `I` exactly when it equals the selected
representative. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial characterization"]
theorem eventuallyEq_chi_iff_eq_chiPolynomial (P : Polynomial ℚ) :
    P.EventuallyEqNat (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) ↔
      P = chiPolynomial I M := by
  constructor
  · exact eq_chiPolynomial I M
  · rintro rfl
    exact chiPolynomial_spec I M

end Canonical

section OfDefinitionSpec

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The selected `φ`-polynomial represents the `φ`-function of an ideal of definition,
without requiring callers to install the Artinian quotient instance. -/
@[stacks 09CA "ideal-of-definition phi polynomial specification"]
theorem phiPolynomial_spec_of_isIdealOfDefinition (hI : I.IsIdealOfDefinition) :
    (phiPolynomial I M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact phiPolynomial_spec I M

/-- The selected `χ`-polynomial represents the `χ`-function of an ideal of definition,
without requiring callers to install the Artinian quotient instance. -/
@[stacks 00KA "ideal-of-definition chi polynomial specification"]
theorem chiPolynomial_spec_of_isIdealOfDefinition (hI : I.IsIdealOfDefinition) :
    (chiPolynomial I M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ)) := by
  letI := Ideal.isArtinianRing_quotient_of_isIdealOfDefinition I hI
  exact chiPolynomial_spec I M

/-- The selected maximal-ideal `φ`-polynomial represents the local Hilbert--Samuel
`φ`-function eventually. -/
@[stacks 09CA "maximal-ideal phi polynomial specification"]
theorem phiPolynomial_spec_maximalIdeal :
    (phiPolynomial (IsLocalRing.maximalIdeal R) M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelPhi (IsLocalRing.maximalIdeal R) M n).toNat : ℚ)) := by
  exact phiPolynomial_spec_of_isIdealOfDefinition
    (IsLocalRing.maximalIdeal R) M Ideal.maximalIdeal_isIdealOfDefinition

/-- The selected maximal-ideal `χ`-polynomial represents the local Hilbert--Samuel
`χ`-function eventually. -/
@[stacks 00KA "maximal-ideal chi polynomial specification"]
theorem chiPolynomial_spec_maximalIdeal :
    (chiPolynomial (IsLocalRing.maximalIdeal R) M).EventuallyEqNat
      (fun n ↦ ((Ideal.hilbertSamuelChi (IsLocalRing.maximalIdeal R) M n).toNat : ℚ)) := by
  exact chiPolynomial_spec_of_isIdealOfDefinition
    (IsLocalRing.maximalIdeal R) M Ideal.maximalIdeal_isIdealOfDefinition

end OfDefinitionSpec

end Ideal.HilbertSamuel
