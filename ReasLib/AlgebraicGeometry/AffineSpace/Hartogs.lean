module

public import ReasLib.AlgebraicGeometry.AffineSpace.RegularFunctions

@[expose] public section

noncomputable section

universe u

namespace MvPolynomial

/-- Over an algebraically closed field, a regular function on affine space minus a finite
set is polynomial when the affine dimension is at least two. -/
theorem isPolynomial_of_isRegular_compl_finite {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} (hn : 2 ≤ n) {E : Set (Fin n → k)} (hE : E.Finite)
    (φ : (Eᶜ : Set (Fin n → k)) → k) (hφ : IsRegularFunction φ) : IsPolynomialFunction φ := sorry

end MvPolynomial
