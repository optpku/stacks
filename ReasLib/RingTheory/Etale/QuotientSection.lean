module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import ReasLib.RingTheory.Ideal.IdempotentLifting
public import ReasLib.RingTheory.IntegralClosure.QuotientDecomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Product decompositions from etale quotient sections

An etale algebra map to `A / I` splits the reduction of the etale algebra. Passing to the
integral closure gives a corresponding quotient factor, and integral-algebra idempotent lifting
promotes that factor to a product decomposition before reduction.

@stack 0EM1
@stack 0EM2
@stack 0EM3
@stack 0EM4
-/

@[expose] public section

universe u v

namespace Algebra.Etale

section QuotientSection

variable {A : Type u} {A' : Type v} [CommRing A] [CommRing A'] [Algebra A A']
variable (I : Ideal A)

local notation "Abar" => A ⧸ I
local notation "Q" => A' ⧸ Ideal.map (algebraMap A A') I
local notation "B'" => integralClosure A A'
local notation "IB'" => Ideal.map (algebraMap A B') I

/-- An etale `A`-algebra with an `A`-algebra map to `A / I` has a quotient reduction whose first
product factor is `A / I`.

The section and the resulting idempotent remain explicit existential data; this theorem does not
choose a global splitting. -/
@[stacks 0EM1 "quotient product decomposition from an etale section"]
theorem exists_quotientProductEquiv_of_section [Algebra.Etale A A']
    (sectionMap : A' →ₐ[A] Abar) :
    ∃ e : Q,
      IsIdempotentElem e ∧
        ∃ productEquiv :
            Q ≃ₐ[Abar] (Abar × (Q ⧸ Ideal.span ({1 - e} : Set Q))),
          (∀ x : Abar, (productEquiv (algebraMap Abar Q x)).1 = x) ∧
          (∀ x : A',
            (productEquiv (Ideal.Quotient.mk (Ideal.map (algebraMap A A') I) x)).1 =
              sectionMap x) := sorry

/-- The reduction of the integral closure associated to an etale quotient section has a
canonical quotient factor isomorphic to `A / I`.

This fine-grained factor statement avoids requiring clients to unpack a full product
decomposition when they only need the base factor. -/
@[stacks 0EM3 "integral-closure quotient factor from an etale section"]
theorem exists_integralClosureQuotientEquiv_of_section [Algebra.Etale A A']
    (sectionMap : A' →ₐ[A] Abar) :
    ∃ e : B' ⧸ IB',
      IsIdempotentElem e ∧
        ∃ firstFactor :
            ((B' ⧸ IB') ⧸ Ideal.span ({e} : Set (B' ⧸ IB'))) ≃ₐ[Abar] Abar,
          (∀ x : Abar,
            firstFactor
                (Ideal.Quotient.mk (Ideal.span ({e} : Set (B' ⧸ IB')))
                  (algebraMap Abar (B' ⧸ IB') x)) = x) ∧
          (∀ x : B',
            firstFactor
                (Ideal.Quotient.mk (Ideal.span ({e} : Set (B' ⧸ IB')))
                  (Ideal.Quotient.mk IB' x)) = sectionMap (x : A')) := sorry

end QuotientSection

end Algebra.Etale

namespace Ideal.HasIntegralAlgebraIdempotentLifting

section IntegralClosure

variable {A : Type u} {A' : Type (max u v)} [CommRing A] [CommRing A'] [Algebra A A']
variable (I : Ideal A)

local notation "B'" => integralClosure A A'

/-- Local instance justification (defeq pin): reduction of every factor uses the canonical
quotient algebra structure, including the factors in the compatible decompositions below. -/
local instance factorReductionAlgebra (C : Type*) [CommRing C] [Algebra A C] :
    Algebra (A ⧸ I) (C ⧸ Ideal.map (algebraMap A C) I) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

/-- Integral-algebra idempotent lifting lifts the specified etale quotient section to a
compatible product decomposition of the integral closure. The same idempotent cuts out an
ambient factor canonically identified with the integral-closure factor. Its reduction recovers
`sectionMap` on every representative, and it is integral over `A`.

All witnesses remain existential: this proposition does not choose global decomposition data.
The outstanding proof is the idempotent-lifting and localization argument in 09XI. -/
@[stacks 0EM4 "compatible integral-closure product decomposition from an etale quotient section"]
theorem exists_integralClosureProductEquiv_of_etaleSection
    (hI : Ideal.HasIntegralAlgebraIdempotentLifting.{u, v} (A := A) I)
    [Algebra.Etale A A'] (sectionMap : A' →ₐ[A] A ⧸ I) :
    ∃ (e : B') (_he : IsIdempotentElem e)
      (productEquiv :
        B' ≃ₐ[A]
          ((B' ⧸ Ideal.span ({e} : Set B')) ×
            (B' ⧸ Ideal.span ({1 - e} : Set B'))))
      (comparison :
        (B' ⧸ Ideal.span ({e} : Set B')) ≃ₐ[A]
          (A' ⧸ Ideal.span ({(e : A')} : Set A')))
      (reduction :
        ((A' ⧸ Ideal.span ({(e : A')} : Set A')) ⧸
          Ideal.map (algebraMap A (A' ⧸ Ideal.span ({(e : A')} : Set A'))) I)
            ≃ₐ[A ⧸ I] A ⧸ I),
      (∀ x : B',
        productEquiv x =
          (Ideal.Quotient.mk (Ideal.span ({e} : Set B')) x,
            Ideal.Quotient.mk (Ideal.span ({1 - e} : Set B')) x)) ∧
      (∀ x : B',
        comparison (Ideal.Quotient.mk (Ideal.span ({e} : Set B')) x) =
          Ideal.Quotient.mk (Ideal.span ({(e : A')} : Set A')) (x : A')) ∧
      (∀ x : A',
        reduction
            (Ideal.Quotient.mk
              (Ideal.map (algebraMap A (A' ⧸ Ideal.span ({(e : A')} : Set A'))) I)
              (Ideal.Quotient.mk (Ideal.span ({(e : A')} : Set A')) x)) =
          sectionMap x) ∧
      Algebra.IsIntegral A (A' ⧸ Ideal.span ({(e : A')} : Set A')) := sorry

/-- The compatible integral-closure decomposition induces a decomposition of the original
etale algebra. The first ambient factor is integral and its reduction is the given section. -/
@[stacks 0EM2 "compatible product decomposition of the etale algebra with integral first factor"]
theorem exists_productEquiv_of_etaleSection
    (hI : Ideal.HasIntegralAlgebraIdempotentLifting.{u, v} (A := A) I)
    [Algebra.Etale A A'] (sectionMap : A' →ₐ[A] A ⧸ I) :
    ∃ (e : B') (_he : IsIdempotentElem e)
      (productEquiv :
        A' ≃ₐ[A]
          ((A' ⧸ Ideal.span ({(e : A')} : Set A')) ×
            (A' ⧸ Ideal.span ({1 - (e : A')} : Set A'))))
      (reduction :
        ((A' ⧸ Ideal.span ({(e : A')} : Set A')) ⧸
          Ideal.map (algebraMap A (A' ⧸ Ideal.span ({(e : A')} : Set A'))) I)
            ≃ₐ[A ⧸ I] A ⧸ I),
      (∀ x : A',
        productEquiv x =
          (Ideal.Quotient.mk (Ideal.span ({(e : A')} : Set A')) x,
            Ideal.Quotient.mk (Ideal.span ({1 - (e : A')} : Set A')) x)) ∧
      (∀ x : A',
        reduction
            (Ideal.Quotient.mk
              (Ideal.map (algebraMap A (A' ⧸ Ideal.span ({(e : A')} : Set A'))) I)
              (productEquiv x).1) = sectionMap x) ∧
      Algebra.IsIntegral A (A' ⧸ Ideal.span ({(e : A')} : Set A')) := by
  obtain ⟨e, he, _, _, reduction, _, _, hred, hint⟩ :=
    exists_integralClosureProductEquiv_of_etaleSection I hI sectionMap
  have he' : IsIdempotentElem (e : A') := he.map (integralClosure A A').val
  let productEquiv := AlgEquiv.prodQuotientOfIsIdempotentElem A he' he'.one_sub
    (add_sub_cancel _ _) he'.mul_one_sub_self
  exact ⟨e, he, productEquiv, reduction, fun _ ↦ rfl, hred, hint⟩

end IntegralClosure

end Ideal.HasIntegralAlgebraIdempotentLifting
