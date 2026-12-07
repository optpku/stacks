module

public import ReasLib.Algebra.Biderivation
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section
universe u
open MulOpposite
namespace MvPolynomial

variable (R : Type u) [CommRing R] {σ : Type u} {M : Type u}
variable [AddCommGroup M] [Module R M]
variable [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R)ᵐᵒᵖ M]

/-- Generator values satisfy the relation needed for a Leibniz map on commuting variables. -/
def BiderivationCompatible (m : σ → M) : Prop :=
  ∀ s t, (X s : MvPolynomial σ R) • m t +
      op (X t : MvPolynomial σ R) • m s =
    (X t : MvPolynomial σ R) • m s + op (X s : MvPolynomial σ R) • m t

/-- A symmetric bimodule has the same left and right action of every polynomial.

This is the hypothesis under which arbitrary values on the polynomial generators
extend, as in the polynomial-ring statement in the Stacks Project. -/
def BiderivationSymmetric : Prop :=
  ∀ (x : MvPolynomial σ R) (z : M), x • z = op x • z

/-- Linear extension of the word Leibniz formula, without claiming the Leibniz law
until generator compatibility has been supplied. -/
noncomputable def mkBiderivationₗ (m : σ → M) : MvPolynomial σ R →ₗ[R] M :=
  let rec word : List σ → M
    | [] => 0
    | s :: t =>
        op (List.prod (t.map fun i ↦ (X i : MvPolynomial σ R))) • m s +
          (X s : MvPolynomial σ R) • word t
  Finsupp.lsum R
    (fun xs : σ →₀ ℕ ↦
      (LinearMap.ringLmapEquivSelf R R M).symm (word xs.toMultiset.toList)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

variable [IsScalarTower R (MvPolynomial σ R) M]
variable [IsScalarTower R (MvPolynomial σ R)ᵐᵒᵖ M]
variable [SMulCommClass (MvPolynomial σ R) (MvPolynomial σ R)ᵐᵒᵖ M]

/-- Under the commuting-generator relation the explicit linear extension is Leibniz. -/
theorem mkBiderivationₗ_leibniz (m : σ → M) (hm : BiderivationCompatible R m)
    (x y : MvPolynomial σ R) :
    mkBiderivationₗ R m (x * y) =
      x • mkBiderivationₗ R m y + op y • mkBiderivationₗ R m x := sorry

/-- The compatible polynomial biderivation uses the explicit linear extension as its map. -/
noncomputable def mkBiderivation (m : σ → M) (hm : BiderivationCompatible R m) :
    Biderivation R (MvPolynomial σ R) M where
  toLinearMap := mkBiderivationₗ R m
  leibniz' := mkBiderivationₗ_leibniz R m hm

/-- The explicit extension realizes the assigned generator values. -/
theorem mkBiderivation_X (m : σ → M) (hm : BiderivationCompatible R m) (s : σ) :
    (mkBiderivation R m hm).toLinearMap (X s) = m s := sorry

/-- Polynomial biderivations are determined by their values on variables. -/
theorem biderivation_ext {D₁ D₂ : Biderivation R (MvPolynomial σ R) M}
    (h : ∀ s, D₁.toLinearMap (X s) = D₂.toLinearMap (X s)) : D₁ = D₂ := sorry

/-- A biderivation with the compatible prescribed values equals the explicit extension. -/
theorem eq_mkBiderivation (D : Biderivation R (MvPolynomial σ R) M) (m : σ → M)
    (hm : BiderivationCompatible R m) (h : ∀ s, D.toLinearMap (X s) = m s) :
    D = mkBiderivation R m hm := sorry

/-- Compatible values on polynomial generators extend uniquely to an `R`-linear
biderivation into a bimodule, without requiring its two actions to coincide. -/
theorem existsUnique_biderivation {R : Type u} [CommRing R] {σ : Type u} {M : Type u}
    [AddCommGroup M] [Module R M]
    [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R)ᵐᵒᵖ M]
    [IsScalarTower R (MvPolynomial σ R) M]
    [IsScalarTower R (MvPolynomial σ R)ᵐᵒᵖ M]
    [SMulCommClass (MvPolynomial σ R) (MvPolynomial σ R)ᵐᵒᵖ M]
    (m : σ → M) (hm : BiderivationCompatible R m) :
    ∃! D : Biderivation R (MvPolynomial σ R) M, ∀ s, D.toLinearMap (X s) = m s := by
  refine ⟨mkBiderivation R m hm, mkBiderivation_X R m hm, ?_⟩
  intro D hD
  exact eq_mkBiderivation R D m hm hD

/-- In a symmetric bimodule, arbitrary values on polynomial generators extend
uniquely.  The preceding theorem is the corresponding necessary-compatibility
statement for a general bimodule; symmetry makes that compatibility automatic. -/
theorem existsUnique_biderivation_of_symmetric {R : Type u} [CommRing R] {σ : Type u} {M : Type u}
    [AddCommGroup M] [Module R M]
    [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R)ᵐᵒᵖ M]
    [IsScalarTower R (MvPolynomial σ R) M]
    [IsScalarTower R (MvPolynomial σ R)ᵐᵒᵖ M]
    [SMulCommClass (MvPolynomial σ R) (MvPolynomial σ R)ᵐᵒᵖ M]
    (hsym : BiderivationSymmetric (R := R) (σ := σ) (M := M)) (m : σ → M) :
    ∃! D : Biderivation R (MvPolynomial σ R) M, ∀ s, D.toLinearMap (X s) = m s := by
  apply existsUnique_biderivation (R := R) (σ := σ) (M := M) m
  intro s t
  calc
    (X s : MvPolynomial σ R) • m t + op (X t : MvPolynomial σ R) • m s =
        op (X s : MvPolynomial σ R) • m t + op (X t : MvPolynomial σ R) • m s := by
      rw [hsym]
    _ = op (X t : MvPolynomial σ R) • m s + op (X s : MvPolynomial σ R) • m t :=
      add_comm _ _
    _ = (X t : MvPolynomial σ R) • m s + op (X s : MvPolynomial σ R) • m t := by
      rw [hsym]

end MvPolynomial
