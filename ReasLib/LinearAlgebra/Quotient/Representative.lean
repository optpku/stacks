module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Chosen representatives of submodule quotients

Representatives reuse `Quotient.out`; downstream constructions can use the
computation lemma rather than unfold the representative.
-/

@[expose] public section

noncomputable section

universe u v

namespace Submodule

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- `Quotient.out` as a representative of a class in `M ⧸ N`.
Its image under the quotient map is given by `mkQ_quotientRepresentative`. -/
noncomputable abbrev quotientRepresentative (N : Submodule R M) (x : M ⧸ N) : M :=
  _root_.Quotient.out x

/-- The chosen quotient representative maps back to the class from which it was selected. -/
@[simp]
theorem mkQ_quotientRepresentative (N : Submodule R M) (x : M ⧸ N) :
    N.mkQ (quotientRepresentative N x) = x :=
  _root_.Quotient.out_eq x

end Submodule
