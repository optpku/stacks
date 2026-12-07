module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.IntegralClosure
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Field-extension ramification over a DVR

This leaf owns the field-model version of the unramified predicate used by the Kummer
ramification alternatives.  The fraction field is an explicit parameter, so the API works for
any field model equipped with `IsFractionRing`, rather than forcing `FractionRing A` into every
downstream statement.

@stack 09E9
-/

universe u v w

open Ideal IsLocalRing

namespace DVR.Field

/-- A natural number is prime to every prime characteristic carried by a field. -/
@[stacks 09E9 "prime to the characteristic of a field"]
def PrimeToChar (κ : Type u) [Field κ] (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP κ p], Nat.Coprime n p

namespace PrimeToChar

/-- The unit integer is prime to every field characteristic. -/
@[stacks 09E9 "one is prime to every field characteristic"]
theorem one (κ : Type u) [Field κ] : PrimeToChar κ 1 := by
  intro p _ _
  exact Nat.coprime_one_left p

/-- Products of integers prime to a field characteristic remain prime to it. -/
@[stacks 09E9 "products prime to every field characteristic"]
theorem mul {κ : Type u} [Field κ] {m n : ℕ}
    (hm : PrimeToChar κ m) (hn : PrimeToChar κ n) :
    PrimeToChar κ (m * n) := by
  intro p _ _
  exact (hm p).mul_left (hn p)

end PrimeToChar

/-- A natural number is prime to the residue characteristic of a local ring when it is coprime to
every prime characteristic carried by its residue field. -/
@[stacks 09E9 "prime to the residue characteristic"]
def PrimeToResidueChar (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  PrimeToChar (ResidueField A) n

namespace PrimeToResidueChar

/-- The unit integer is prime to every residue characteristic. -/
@[stacks 09E9 "one is prime to the residue characteristic"]
theorem one (A : Type u) [CommRing A] [IsLocalRing A] :
    PrimeToResidueChar A 1 :=
  PrimeToChar.one (ResidueField A)

/-- The product of two integers prime to the residue characteristic is again prime to it. -/
@[stacks 09E9 "products prime to the residue characteristic"]
theorem mul {A : Type u} [CommRing A] [IsLocalRing A] {m n : ℕ}
    (hm : PrimeToResidueChar A m) (hn : PrimeToResidueChar A n) :
    PrimeToResidueChar A (m * n) :=
  PrimeToChar.mul hm hn

end PrimeToResidueChar

/-- A finite separable field extension is unramified over a DVR when every maximal normalization
branch has separable residue field and ramification index one. -/
@[stacks 09E9 "unramified field extension over a DVR"]
class IsUnramified
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] : Prop where
  /-- The ambient field extension is finite. -/
  finiteDimensional : FiniteDimensional K L
  /-- The ambient field extension is algebraically separable. -/
  isSeparable : Algebra.IsSeparable K L
  /-- Residue fields on maximal branches are separable. -/
  residueField_separable (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)
  /-- Every maximal branch has ramification index one. -/
  ramificationIdx_eq_one (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      P.ramificationIdx A = 1

/-- A finite separable field extension is tamely ramified over a DVR when each maximal normalization
branch has separable residue field and ramification index prime to the residue characteristic. -/
@[stacks 09E9 "tamely ramified field extension over a DVR"]
class IsTamelyRamified
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] : Prop where
  /-- The ambient field extension is finite. -/
  finiteDimensional : FiniteDimensional K L
  /-- The ambient field extension is algebraically separable. -/
  isSeparable : Algebra.IsSeparable K L
  /-- Residue fields on maximal branches are separable. -/
  residueField_separable (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)
  /-- Every branch ramification index is prime to the residue characteristic. -/
  ramificationIdx_coprime (q : ℕ) [Fact q.Prime]
      [CharP (Ideal.ResidueField (maximalIdeal A)) q]
      (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      Nat.Coprime (P.ramificationIdx A) q

namespace IsUnramified

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- The residue-field clause of unramifiedness. -/
@[stacks 09E9 "unramified residue-field clause"]
theorem residueField_separable_of (h : IsUnramified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
      _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P) :=
  h.residueField_separable P

/-- The ramification-index clause of unramifiedness. -/
@[stacks 09E9 "unramified ramification-index clause"]
theorem ramificationIdx_eq_one_of (h : IsUnramified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    P.ramificationIdx A = 1 :=
  h.ramificationIdx_eq_one P

/-- The two branch conditions bundled by `DVR.Field.IsUnramified`. -/
@[stacks 09E9 "unramified branch specification"]
theorem spec (h : IsUnramified A K L) :
    (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
        [P.LiesOver (maximalIdeal A)],
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)) ∧
      (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
        [P.LiesOver (maximalIdeal A)], P.ramificationIdx A = 1) :=
  ⟨h.residueField_separable_of, h.ramificationIdx_eq_one_of⟩

/-- For a finite separable extension, unramifiedness is equivalent to the residue-separability and
index-one conditions on every maximal branch. -/
@[stacks 09E9 "unramified branch characterization"]
theorem iff_forall [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsUnramified A K L ↔
      (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
          [P.LiesOver (maximalIdeal A)],
        @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
          _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)) ∧
        (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
          [P.LiesOver (maximalIdeal A)], P.ramificationIdx A = 1) := by
  refine ⟨IsUnramified.spec, fun h => ?_⟩
  exact
    { finiteDimensional := inferInstance
      isSeparable := inferInstance
      residueField_separable := h.1
      ramificationIdx_eq_one := h.2 }

end IsUnramified

section CanonicalBridge

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- The field-model unramified predicate supplies Mathlib's canonical local unramified owner at
each maximal normalization branch.  The finite/separable hypotheses are carried by the
unramified predicate itself. -/
@[stacks 09E9 "unramified field model to canonical local owner"]
theorem IsUnramified.isUnramifiedAt (h : IsUnramified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    Algebra.IsUnramifiedAt A P := by
  letI := h.finiteDimensional
  letI := h.isSeparable
  letI := IsIntegralClosure.finite A K L (integralClosure A L)
  letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) P
  apply (Algebra.isUnramifiedAt_iff_map_eq A (maximalIdeal A) P).mpr
  refine ⟨h.residueField_separable_of P, ?_⟩
  have hi := h.ramificationIdx_eq_one_of P
  rw [Ideal.ramificationIdx_eq (maximalIdeal A) P, ENat.toNat_eq_iff_eq_coe,
    Nat.cast_one, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
    ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff] at hi
  exact hi

/-- Under finite separable field-extension hypotheses, unramifiedness is equivalent to the
canonical `Algebra.IsUnramifiedAt` owner at every maximal branch. -/
@[stacks 09E9 "unramified field model canonical characterization"]
theorem IsUnramified.iff_forall_isUnramifiedAt
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsUnramified A K L ↔
      ∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
        [P.LiesOver (maximalIdeal A)], Algebra.IsUnramifiedAt A P := by
  refine ⟨IsUnramified.isUnramifiedAt, fun h => ?_⟩
  letI := IsIntegralClosure.finite A K L (integralClosure A L)
  refine
    { finiteDimensional := inferInstance
      isSeparable := inferInstance
      residueField_separable := ?_
      ramificationIdx_eq_one := ?_ }
  · intro P _ _
    letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) P
    exact ((Algebra.isUnramifiedAt_iff_map_eq A (maximalIdeal A) P).mp (h P)).1
  · intro P _ _
    letI := h P
    exact Ideal.ramificationIdx_eq_one P A

end CanonicalBridge

namespace IsTamelyRamified

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- The residue-field clause of tame ramification. -/
@[stacks 09E9 "tame residue-field clause"]
theorem residueField_separable_of (h : IsTamelyRamified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
      _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P) :=
  h.residueField_separable P

/-- The prime-to-residue-characteristic clause of tame ramification. -/
@[stacks 09E9 "tame ramification-index clause"]
theorem ramificationIdx_coprime_of (h : IsTamelyRamified A K L)
    (q : ℕ) [Fact q.Prime] [CharP (Ideal.ResidueField (maximalIdeal A)) q]
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    Nat.Coprime (P.ramificationIdx A) q :=
  h.ramificationIdx_coprime q P

/- The bundled predicate is the reusable form of the branchwise prime-to-characteristic clause. -/
/-- The ramification index of a maximal branch is prime to every characteristic of the base
residue field. -/
@[stacks 09E9 "tame branch index prime-to-characteristic predicate"]
theorem index_primeToChar (h : IsTamelyRamified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    PrimeToChar (Ideal.ResidueField (maximalIdeal A)) (P.ramificationIdx A) := by
  intro q _ _
  exact h.ramificationIdx_coprime_of q P

/-- The ramification index of a maximal branch is prime to the residue characteristic of the
base DVR, expressed through the reusable local-ring predicate. -/
@[stacks 09E9 "tame branch index prime to the residue characteristic"]
theorem index_primeToResidueChar (h : IsTamelyRamified A K L)
    (P : Ideal (integralClosure A L)) [P.IsMaximal]
    [P.LiesOver (maximalIdeal A)] :
    PrimeToResidueChar A (P.ramificationIdx A) := by
  intro q _ _
  letI : CharP (Ideal.ResidueField (maximalIdeal A)) q :=
    charP_of_injective_algebraMap
      (algebraMap (ResidueField A) (Ideal.ResidueField (maximalIdeal A))).injective q
  exact h.ramificationIdx_coprime_of q P

/-- The two branch conditions bundled by `DVR.Field.IsTamelyRamified`. -/
@[stacks 09E9 "tame branch specification"]
theorem spec (h : IsTamelyRamified A K L) :
    (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
        [P.LiesOver (maximalIdeal A)],
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)) ∧
      (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
        [P.LiesOver (maximalIdeal A)],
        PrimeToChar (Ideal.ResidueField (maximalIdeal A)) (P.ramificationIdx A)) :=
  ⟨h.residueField_separable_of, h.index_primeToChar⟩

/-- For a finite separable extension, tame ramification is equivalent to residue separability and
prime-to-characteristic ramification indices on all maximal branches. -/
@[stacks 09E9 "tame branch characterization"]
theorem iff_forall [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsTamelyRamified A K L ↔
      (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
          [P.LiesOver (maximalIdeal A)],
        @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
          _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)) ∧
        (∀ (P : Ideal (integralClosure A L)) [P.IsMaximal]
          [P.LiesOver (maximalIdeal A)],
          PrimeToChar (Ideal.ResidueField (maximalIdeal A)) (P.ramificationIdx A)) := by
  refine ⟨IsTamelyRamified.spec, fun h => ?_⟩
  exact
    { finiteDimensional := inferInstance
      isSeparable := inferInstance
      residueField_separable := h.1
      ramificationIdx_coprime := fun q _ _ P _ _ => h.2 P q }

end IsTamelyRamified

section

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- Every unramified DVR field extension is tamely ramified. -/
@[stacks 09E9 "unramified extensions are tame"]
instance IsUnramified.toIsTamelyRamified [IsUnramified A K L] :
    IsTamelyRamified A K L where
  finiteDimensional := IsUnramified.finiteDimensional (A := A)
  isSeparable := IsUnramified.isSeparable (A := A)
  residueField_separable := IsUnramified.residueField_separable (K := K)
  ramificationIdx_coprime q _ _ P _ _ := by
    rw [IsUnramified.ramificationIdx_eq_one (K := K) P]
    exact Nat.coprime_one_left q

end

/-- The identity extension of the fraction field is unramified over a DVR. -/
@[stacks 09E9 "unramified identity fraction-field extension"]
instance IsUnramified.of_fractionRing (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] :
    IsUnramified A (FractionRing A) (FractionRing A) := by
  letI : IsIntegralClosure A A (FractionRing A) :=
    (isIntegrallyClosed_iff_isIntegralClosure (FractionRing A)).mp inferInstance
  let e := IsIntegralClosure.equiv A A (FractionRing A) (integralClosure A (FractionRing A))
  letI : Algebra.FormallyUnramified A (integralClosure A (FractionRing A)) :=
    Algebra.FormallyUnramified.of_equiv e
  apply IsUnramified.iff_forall_isUnramifiedAt.mpr
  intro P _ _
  infer_instance

end DVR.Field
