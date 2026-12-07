module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Descent
import StacksCheckRecall

/-!
# Spreading out a relative global complete intersection

@stack 00SU
-/

@[expose] public section

universe u

namespace Algebra

variable {R : Type u} [CommRing R]
variable {n c : ℕ} {f : Fin c → MvPolynomial (Fin n) R}
variable (h : (Algebra.Presentation.naive (v := f)).IsRelativeGlobalCompleteIntersection)

@[stacks 00SU]
#check (Algebra.IsRelativeGlobalCompleteIntersection.exists_finiteType_model h :
  ∃ (R₀ : Subalgebra ℤ R) (f₀ : Fin c → MvPolynomial (Fin n) R₀),
    Algebra.FiniteType ℤ R₀ ∧
      (∀ i, MvPolynomial.map R₀.val (f₀ i) = f i) ∧
        (Algebra.Presentation.naive (v := f₀)).IsRelativeGlobalCompleteIntersection)

end Algebra
