module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Data.Complex.Basic

/-!
# A valuative-criterion counterexample for a multivariable polynomial ring

The structure morphism for countably many complex variables fails the existence part of the
valuative criterion. The general structure morphism is re-exported from the basic module.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace MvPolynomialProj

/-- The canonical structure morphism for a countably generated complex polynomial ring does not
satisfy the existence part of the valuative criterion. -/
theorem countableComplex_toSpec_not_valuativeCriterionExistence :
    ¬ ValuativeCriterion.Existence (toSpec ℕ ℂ) := sorry

end MvPolynomialProj
end AlgebraicGeometry
