module

public import Mathlib.Algebra.Homology.Homotopy
public import ReasLib.RingTheory.Sequence.Koszul.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul contraction homotopies

This file owns the canonical left-wedge homotopy showing that multiplication by the value of a
linear form is null-homotopic on its Koszul complex.

@stack 0626
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace KoszulComplex

variable {R : Type u} [CommRing R]
variable {E : Type v} [AddCommGroup E] [Module R E]

/-- The degreewise left-wedge components of the canonical Koszul contraction homotopy. -/
@[stacks 0626 "components of the Koszul contraction homotopy"]
noncomputable abbrev leftWedgeHomotopyComponent (φ : E →ₗ[R] R) (e : E) :
    ∀ i j, (ComplexShape.down ℕ).Rel j i → ((koszulComplex φ).X i ⟶ (koszulComplex φ).X j)
  | i, _, h => h ▸ leftWedge e i

/-- A left-wedge homotopy component is the canonical categorical left-wedge morphism. -/
@[simp]
theorem leftWedgeHomotopyComponent_apply (φ : E →ₗ[R] R) (e : E) (n : ℕ) :
    leftWedgeHomotopyComponent φ e n (n + 1) (ComplexShape.down_mk (n + 1) n rfl) =
      leftWedge e n := by
  rfl

/-- The canonical null-homotopy whose underlying map is built from left wedge. -/
@[stacks 0626 "left-wedge null-homotopy"]
noncomputable abbrev leftWedgeNullHomotopy (φ : E →ₗ[R] R) (e : E) :
    Homotopy (Homotopy.nullHomotopicMap' (leftWedgeHomotopyComponent φ e)) 0 :=
  Homotopy.nullHomotopy' (leftWedgeHomotopyComponent φ e)

/-- Multiplication by `φ e` is the endomorphism induced by the canonical left-wedge homotopy. -/
@[stacks 0626 "scalar multiplication on a Koszul complex is null-homotopic"]
theorem smulId_eq_nullHomotopicMap (φ : E →ₗ[R] R) (e : E) :
    (φ e) • 𝟙 (koszulComplex φ) =
      Homotopy.nullHomotopicMap' (leftWedgeHomotopyComponent φ e) := by
  ext n : 1
  cases n with
  | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
        (ComplexShape.down_mk 1 0 rfl) (by intro l; simp [ComplexShape.down_Rel])]
      rw [leftWedgeHomotopyComponent_apply]
      dsimp only [koszulComplex]
      simp only [ChainComplex.of.d, Nat.reduceAdd, eq_self, dite_true,
        eqToHom_refl, Category.id_comp]
      apply ModuleCat.hom_ext
      exact (KoszulDifferential.comp_leftWedge_zero φ e).symm
  | succ n =>
      rw [Homotopy.nullHomotopicMap'_f
        (ComplexShape.down_mk (n + 2) (n + 1) rfl)
        (ComplexShape.down_mk (n + 1) n rfl)]
      rw [leftWedgeHomotopyComponent_apply, leftWedgeHomotopyComponent_apply]
      dsimp only [koszulComplex]
      simp only [ChainComplex.of.d, Nat.add_assoc, Nat.reduceAdd,
        eq_self, dite_true, eqToHom_refl, Category.id_comp]
      apply ModuleCat.hom_ext
      change (φ e) • LinearMap.id =
        (koszulLeftWedge e n).comp (koszulDifferentialLinearMap φ n) +
          (koszulDifferentialLinearMap φ (n + 1)).comp (koszulLeftWedge e (n + 1))
      exact (KoszulDifferential.comp_leftWedge_add_comp φ e n).symm.trans (add_comm _ _)

/-- Multiplication by `φ e` on the Koszul complex of `φ` is canonically homotopic to zero. -/
@[stacks 0626 "canonical Koszul scalar null-homotopy"]
noncomputable def scalarHomotopyZero (φ : E →ₗ[R] R) (e : E) :
    Homotopy ((φ e) • 𝟙 (koszulComplex φ)) 0 :=
  (Homotopy.ofEq (smulId_eq_nullHomotopicMap φ e)).trans (leftWedgeNullHomotopy φ e)

/-- An explicit inverse of the value of the linear form gives a contraction:
the contracting vector is `a • e`. No inverse is chosen from an existence proof. -/
noncomputable def unitValueHomotopyZero (φ : E →ₗ[R] R) (e : E)
    (a : R) (ha : a * φ e = 1) :
    Homotopy (𝟙 (koszulComplex φ)) 0 := by
  simpa only [map_smul, smul_eq_mul, ha, one_smul] using
    scalarHomotopyZero φ (a • e)

end KoszulComplex
