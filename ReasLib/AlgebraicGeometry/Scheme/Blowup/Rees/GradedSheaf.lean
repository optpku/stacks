module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Rees
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure

/-!
# The canonical graded Rees sheaf of an ideal sheaf

This file is the Blowup-facing facade for the canonical construction owned by
`Scheme.IdealSheafData.Rees`.  In degree `n ≥ 0` the object is the module of
`I ^ n`, while negative degrees are the zero ideal module.  On affine opens, the section comparison with polynomial Rees homogeneous pieces
and its coefficient, unit, product and restriction rules use the existing
section-ideal and coefficient equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Blowup.Rees

variable {Y : Scheme.{u}}

namespace GradedSheaf

variable (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent]

/-- The canonical graded Rees algebra sheaf, re-exported from its ideal-sheaf owner. -/
abbrev canonical (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent] :
    GradedAlgebraSheaf.{u, u} Y.sheaf ℤ :=
  Scheme.IdealSheafData.reesAlgebra I

/-- The degree-`n` component is the module associated to `I ^ n`. -/
theorem obj_ofNat (n : ℕ) :
    (canonical I).obj (Int.ofNat n) =
      Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule :=
  Scheme.IdealSheafData.reesAlgebra_obj_ofNat I n

/-- Negative components are the zero ideal module. -/
theorem obj_negSucc (n : ℕ) :
    (canonical I).obj (Int.negSucc n) =
      Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule :=
  Scheme.IdealSheafData.reesAlgebra_obj_negSucc I n

/-- The canonical degree-piece identification in nonnegative degree. -/
noncomputable def degreePieceIso (n : ℕ) :
    Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule ≅
      (canonical I).obj (Int.ofNat n) :=
  Scheme.IdealSheafData.reesAlgebraDegreePieceIso I n

/-- The canonical zero identification in negative degree. -/
noncomputable def negativePieceIso (n : ℕ) :
    Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule ≅
      (canonical I).obj (Int.negSucc n) :=
  Scheme.IdealSheafData.reesAlgebraNegSuccPieceIso I n

/-- The degree-zero unit section. -/
abbrev one (U : (Opens Y)ᵒᵖ) : ((canonical I).obj 0).val.obj U :=
  Scheme.IdealSheafData.reesAlgebraOne I U

/-- Homogeneous multiplication on the canonical graded Rees sheaf. -/
abbrev mul (U : (Opens Y)ᵒᵖ) (n m : ℤ) :
    ((canonical I).obj n).val.obj U →ₗ[Y.sheaf.obj.obj U]
      ((canonical I).obj m).val.obj U →ₗ[Y.sheaf.obj.obj U]
        ((canonical I).obj (n + m)).val.obj U :=
  Scheme.IdealSheafData.reesAlgebraMul I U n m

/-- In nonnegative degrees the facade multiplication is the ideal-power multiplication
owned by the Rees layer. -/
theorem mul_ofNat (U : (Opens Y)ᵒᵖ) (i j : ℕ) :
    mul I U (Int.ofNat i) (Int.ofNat j) =
      Scheme.IdealSheafData.reesAlgebraMulOfNat I U i j :=
  rfl

/-- A negative left degree has zero multiplication. -/
theorem mul_negSucc_left (U : (Opens Y)ᵒᵖ) (i : ℕ) (m : ℤ) :
    mul I U (Int.negSucc i) m = 0 :=
  rfl

/-- A negative right degree has zero multiplication. -/
theorem mul_negSucc_right (U : (Opens Y)ᵒᵖ) (n : ℤ) (j : ℕ) :
    mul I U n (Int.negSucc j) = 0 :=
  by cases n <;> rfl

@[simp]
theorem map_one {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V) :
    (((canonical I).obj 0).val.map f).hom (one I U) = one I V :=
  Scheme.IdealSheafData.reesAlgebra_map_one I f

theorem map_mul {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : (Scheme.IdealSheafData.reesAlgebraObj I n).val.obj U)
    (b : (Scheme.IdealSheafData.reesAlgebraObj I m).val.obj U) :
    ((Scheme.IdealSheafData.reesAlgebraObj I (n + m)).val.map f).hom
        (Scheme.IdealSheafData.reesAlgebraMul I U n m a b) =
      Scheme.IdealSheafData.reesAlgebraMul I V n m
        (((Scheme.IdealSheafData.reesAlgebraObj I n).val.map f).hom a)
        (((Scheme.IdealSheafData.reesAlgebraObj I m).val.map f).hom b) :=
  Scheme.IdealSheafData.reesAlgebra_map_mul I f n m a b

/-- On an affine open the sheaf degree is the homogeneous polynomial Rees piece.
The forward map forms a monomial from the section's coefficient; the inverse
extracts that coefficient and applies the inverse kernel-sections comparison. -/
abbrev sectionsGradeEquiv (n : ℕ) (U : Y.affineOpens) :
    ((canonical I).obj (Int.ofNat n)).val.obj (Opposite.op U.1) ≃ₗ[Γ(Y, U)]
      ReesAlgebra.Grading.grade (I.ideal U) n :=
  (Scheme.IdealSheafData.reesSectionsEquiv I n U).trans
    (ReesAlgebra.Grading.coefficientEquiv (I.ideal U) n).symm

/-- Coefficient extraction recovers the canonical section of the ideal power. -/
@[simp]
theorem sectionsGradeEquiv_coefficient (n : ℕ) (U : Y.affineOpens)
    (a : ((canonical I).obj (Int.ofNat n)).val.obj (Opposite.op U.1)) :
    ReesAlgebra.Grading.coefficient (I.ideal U) n (sectionsGradeEquiv I n U a) =
      Scheme.IdealSheafData.reesSectionsEquiv I n U a :=
  ReesAlgebra.Grading.coefficient_toGrade (I.ideal U) n _

/-- The section comparison is the specified monomial, rather than an arbitrary
linear equivalence with the homogeneous piece. -/
theorem sectionsGradeEquiv_polynomial (n : ℕ) (U : Y.affineOpens)
    (a : ((canonical I).obj (Int.ofNat n)).val.obj (Opposite.op U.1)) :
    (((sectionsGradeEquiv I n U a : _root_.reesAlgebra (I.ideal U)) :
      Polynomial Γ(Y, U))) = Polynomial.monomial n
        (Scheme.IdealSheafData.reesSectionsEquiv I n U a : Γ(Y, U)) :=
  rfl

/-- The inverse comparison is coefficient extraction followed by the explicit
inverse section comparison. -/
theorem sectionsGradeEquiv_symm_apply (n : ℕ) (U : Y.affineOpens)
    (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    (sectionsGradeEquiv I n U).symm a =
      (Scheme.IdealSheafData.reesSectionsEquiv I n U).symm
        (ReesAlgebra.Grading.coefficient (I.ideal U) n a) :=
  rfl

/-- The sheaf unit becomes the degree-zero Rees unit. -/
@[simp]
theorem sectionsGradeEquiv_one (U : Y.affineOpens) :
    sectionsGradeEquiv I 0 U (one I (Opposite.op U.1)) = 1 :=
  by
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.monomial 0
      (Scheme.IdealSheafData.reesSectionsEquiv I 0 U (one I _) : Γ(Y, U)) = 1
    rw [Scheme.IdealSheafData.reesSectionsEquiv_one]
    exact Polynomial.monomial_zero_one

/-- The local sheaf product becomes the ordinary product of Rees monomials. -/
theorem sectionsGradeEquiv_mul (U : Y.affineOpens) (i j : ℕ)
    (a : ((canonical I).obj (Int.ofNat i)).val.obj (Opposite.op U.1))
    (b : ((canonical I).obj (Int.ofNat j)).val.obj (Opposite.op U.1)) :
    (sectionsGradeEquiv I (i + j) U (mul I (Opposite.op U.1) i j a b) :
      _root_.reesAlgebra (I.ideal U)) =
      (sectionsGradeEquiv I i U a : _root_.reesAlgebra (I.ideal U)) *
        (sectionsGradeEquiv I j U b : _root_.reesAlgebra (I.ideal U)) :=
  by
    apply Subtype.ext
    change Polynomial.monomial (i + j)
      (Scheme.IdealSheafData.reesSectionsEquiv I (i + j) U
        (mul I _ i j a b) : Γ(Y, U)) =
      Polynomial.monomial i (Scheme.IdealSheafData.reesSectionsEquiv I i U a : Γ(Y, U)) *
        Polynomial.monomial j (Scheme.IdealSheafData.reesSectionsEquiv I j U b : Γ(Y, U))
    exact (congrArg (Polynomial.monomial (i + j))
      (Scheme.IdealSheafData.reesSectionsEquiv_mul I U i j a b)).trans
        (Polynomial.monomial_mul_monomial i j _ _).symm

/-- Restriction of functions carries the center ideal into the target center ideal. -/
theorem ideal_restriction_le {U V : Y.affineOpens}
    (f : Opposite.op U.1 ⟶ Opposite.op V.1) :
    I.ideal U ≤ Ideal.comap (Y.presheaf.map f).hom (I.ideal V) := by
  rw [← Ideal.map_le_iff_le_comap, I.map_ideal' f]

/-- Affine restriction is the existing graded Rees map on coefficients. -/
theorem sectionsGradeEquiv_map (n : ℕ) {U V : Y.affineOpens}
    (f : Opposite.op U.1 ⟶ Opposite.op V.1)
    (a : ((canonical I).obj (Int.ofNat n)).val.obj (Opposite.op U.1)) :
    (sectionsGradeEquiv I n V
        ((((canonical I).obj (Int.ofNat n)).val.map f).hom a) :
      _root_.reesAlgebra (I.ideal V)) =
      ReesAlgebra.Grading.gradedMap (Y.presheaf.map f).hom (I.ideal U) (I.ideal V)
        (ideal_restriction_le I f)
        (sectionsGradeEquiv I n U a) :=
  by
    apply Subtype.ext
    change Polynomial.monomial n
      (Scheme.IdealSheafData.reesSectionsEquiv I n V
        ((((canonical I).obj (Int.ofNat n)).val.map f).hom a) : Γ(Y, V)) =
      Polynomial.map (Y.presheaf.map f).hom
        (Polynomial.monomial n
          (Scheme.IdealSheafData.reesSectionsEquiv I n U a : Γ(Y, U)))
    exact (congrArg (Polynomial.monomial n)
      (Scheme.IdealSheafData.reesSectionsEquiv_map I n f a)).trans
        (Polynomial.map_monomial (Y.presheaf.map f).hom).symm

end GradedSheaf

end AlgebraicGeometry.Scheme.Blowup.Rees
