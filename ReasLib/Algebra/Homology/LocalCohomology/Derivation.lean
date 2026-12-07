module

public import ReasLib.Algebra.Homology.LocalCohomology.Support
public import ReasLib.Algebra.Module.DifferentialOperator.Derivation

@[expose] public section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

/-- Every absolute derivation of a commutative ring admits an additive operator on each
geometric local cohomology module supported on `V(I)` for a finitely generated ideal `I`,
satisfying its Leibniz rule. -/
theorem existsDerivationOperator (I : Ideal A) (hI : I.FG)
    (θ : Derivation ℤ A A) (i : ℕ) :
    ∃ D : Module.End ℤ ((localCohomology.withSupport I i).obj (ModuleCat.of A A)),
      D.IsModuleDerivation θ := sorry

end Ideal.LocalCohomology
