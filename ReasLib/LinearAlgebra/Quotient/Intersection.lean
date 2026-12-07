module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.Algebra.Module.Submodule.Intersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Intersections and kernels of restricted quotient maps

Let `p` be an `R`-submodule of `M` and let `P` be an `S`-submodule of the same module, where the
`S`-module structure extends the `R`-module structure.  The kernel of `P.mkQ` restricted to `p` is
the intersection of `p` and `P`.  This leaf exposes the kernel equality, a first-class linear
equivalence from the canonical ambient intersection, a source-facing comap bridge, and the
corresponding ambient image equality.

No grading, index type, decidable equality, finiteness, or decomposition is involved.  Graded
quotient components specialize this API by taking `p` to be one homogeneous component.
-/

@[expose] public section

universe u v w

namespace Submodule.Quotient

variable {R : Type u} [Ring R]
variable {S : Type v} [Ring S] [SMul R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

/-- The kernel of the quotient map restricted to `p` is the intersection with `P`, presented as a
submodule of `p`. -/
theorem ker_eq_comap (p : Submodule R M) (P : Submodule S M) :
    LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p) =
      (P.restrictScalars R).comap p.subtype := sorry

/-- The canonical ambient intersection is linearly equivalent to the restricted quotient kernel
inside `p`.

The quotient-independent `toInf` bridge identifies the kernel's native comap presentation with
`p ⊓ P.restrictScalars R`; `ker_eq_comap` is the only quotient-specific equality transport. -/
def infEquivKer (p : Submodule R M) (P : Submodule S M) :
    (p ⊓ P.restrictScalars R : Submodule R M) ≃ₗ[R]
      LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p) :=
  (((Submodule.Intersection.toInf (P.restrictScalars R) p).trans
      (LinearEquiv.ofEq _ _ (inf_comm (P.restrictScalars R) p))).symm).trans
    (LinearEquiv.ofEq _ _ (ker_eq_comap p P).symm)

/-- The `P`-owned comap presentation of the intersection is linearly equivalent to the restricted
quotient kernel.  This bridge is the specialization used by graded-submodule callers whose
intersection is already packaged inside `P`. -/
def comapEquivKer (p : Submodule R M) (P : Submodule S M) :
    p.comap (P.restrictScalars R).subtype ≃ₗ[R]
      LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p) :=
  (Submodule.Intersection.toInf p (P.restrictScalars R)).trans (infEquivKer p P)

/-- The ambient intersection is the image of the restricted quotient kernel. -/
theorem map_ker_eq_inf (p : Submodule R M) (P : Submodule S M) :
    (LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p)).map p.subtype =
      p ⊓ P.restrictScalars R := sorry

/-- The ambient intersection-kernel equivalence preserves the underlying element of `M`. -/
@[simp]
theorem infEquivKer_coe
    (p : Submodule R M) (P : Submodule S M)
    (x : (p ⊓ P.restrictScalars R : Submodule R M)) :
    (infEquivKer p P x : M) = (x : M) := sorry

/-- The inverse ambient intersection-kernel equivalence preserves the underlying element of `M`. -/
@[simp]
theorem infEquivKer_symm_coe
    (p : Submodule R M) (P : Submodule S M)
    (x : LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p)) :
    ((infEquivKer p P).symm x : M) = (x : M) := sorry

/-- The comap intersection-kernel equivalence preserves the underlying element of `M`. -/
@[simp]
theorem comapEquivKer_coe
    (p : Submodule R M) (P : Submodule S M)
    (x : p.comap (P.restrictScalars R).subtype) :
    (comapEquivKer p P x : M) = (x : M) := sorry

/-- The inverse comap intersection-kernel equivalence preserves the underlying element of `M`. -/
@[simp]
theorem comapEquivKer_symm_coe
    (p : Submodule R M) (P : Submodule S M)
    (x : LinearMap.ker ((P.mkQ.restrictScalars R).domRestrict p)) :
    ((comapEquivKer p P).symm x : M) = (x : M) := sorry

end Submodule.Quotient
