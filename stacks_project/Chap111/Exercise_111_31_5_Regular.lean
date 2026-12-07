module

public import ReasLib.AlgebraicGeometry.AffineSpace.RegularFunctions
public import ReasLib.AlgebraicGeometry.AffineLine.RegularFunctions

/-!
# Classical regular functions

Typed checks for the canonical affine-space regular-function API, including the affine line.
-/

@[expose] public section

universe u v

namespace MvPolynomial

variable {k : Type u} {σ : Type v} [Field k]

#check (MvPolynomial.IsZariskiLocallyClosed :
  ∀ (Z : Set (σ → k)),
    Prop)

#check (MvPolynomial.isZariskiLocallyClosed_iff :
  ∀ (Z : Set (σ → k)),
    IsZariskiLocallyClosed Z ↔
      ∃ I J : Ideal (MvPolynomial σ k), I ≤ J ∧ Z = zeroLocus k I \ zeroLocus k J)

#check (MvPolynomial.isZariskiLocallyClosed_sdiff :
  ∀ {I J : Ideal (MvPolynomial σ k)} (hIJ : I ≤ J),
    IsZariskiLocallyClosed (zeroLocus k I \ zeroLocus k J))

#check (MvPolynomial.isZariskiLocallyClosed_univ :
  IsZariskiLocallyClosed (Set.univ : Set (σ → k)))

#check (MvPolynomial.IsZariskiOpenIn :
  ∀ (U Z : Set (σ → k)),
    Prop)

#check (MvPolynomial.isZariskiOpenIn_iff :
  ∀ (U Z : Set (σ → k)),
    IsZariskiOpenIn U Z ↔
      U ⊆ Z ∧ ∃ I : Ideal (MvPolynomial σ k), U = Z \ zeroLocus k I)

#check (MvPolynomial.IsRegularFunction :
  ∀ {Z : Set (σ → k)} (φ : Z → k),
    Prop)

#check (MvPolynomial.isRegular_iff :
  ∀ {Z : Set (σ → k)} (φ : Z → k),
    IsRegularFunction φ ↔
      ∀ z : Z, ∃ U : Set (σ → k), IsZariskiOpenIn U Z ∧ z.val ∈ U ∧
        ∃ f g : MvPolynomial σ k,
          (∀ u ∈ U, eval u g ≠ 0) ∧
          (∀ u : Z, u.val ∈ U → φ u = eval u.val f / eval u.val g))

#check (MvPolynomial.IsPolynomialFunction :
  ∀ {Z : Set (σ → k)} (φ : Z → k),
    Prop)

#check (MvPolynomial.isPolynomial_iff :
  ∀ {Z : Set (σ → k)} (φ : Z → k),
    IsPolynomialFunction φ ↔ ∃ p : MvPolynomial σ k, ∀ z : Z, φ z = eval z.val p)

#check (MvPolynomial.isRegular_of_isPolynomial :
  ∀ {Z : Set (σ → k)} {φ : Z → k}
    (hφ : IsPolynomialFunction φ),
    IsRegularFunction φ)

#check (MvPolynomial.regularFunctions :
  ∀ (Z : Set (σ → k)),
    Subalgebra k (Z → k))

#check (MvPolynomial.mem_regularFunctions_iff :
  ∀ {Z : Set (σ → k)} {φ : Z → k},
    φ ∈ regularFunctions Z ↔ IsRegularFunction φ)

end MvPolynomial
