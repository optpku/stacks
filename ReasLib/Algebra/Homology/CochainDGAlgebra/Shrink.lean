module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import Mathlib.Algebra.Module.Shrink

/-!
# Shrinking the carriers of a cochain DGA

Only the homogeneous carriers are shrunk. The coefficient ring is unchanged, and
smallness is required degree by degree. All operations are transported through
mathlib's specified `Shrink.linearEquiv`; both algebra comparison maps are explicit.
-/

@[expose] public section

noncomputable section

universe u v s

open CategoryTheory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R) [∀ n : ℤ, Small.{s} (A.X n)]

/-- The specified linear equivalence from a shrunk homogeneous carrier. -/
abbrev shrinkLinearEquiv (n : ℤ) : Shrink.{s} (A.X n) ≃ₗ[R] A.X n :=
  Shrink.linearEquiv R (A.X n)

private theorem shrink_cast {i j : ℤ} (h : i = j) (x : Shrink.{s} (A.X i)) :
    shrinkLinearEquiv.{u, v, s} A j
        (cast (congrArg (fun n : ℤ ↦ Shrink.{s} (A.X n)) h) x) =
      cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h)
        (shrinkLinearEquiv.{u, v, s} A i x) := by
  subst j
  rfl

/-- The underlying complex, with the original differential conjugated degreewise. -/
def shrinkComplex : CochainComplex (ModuleCat.{s} R) ℤ where
  X n := ModuleCat.of R (Shrink.{s} (A.X n))
  d i j := ModuleCat.ofHom
    ((shrinkLinearEquiv.{u, v, s} A j).symm.toLinearMap.comp
      ((A.toCochainComplex.d i j).hom.comp (shrinkLinearEquiv.{u, v, s} A i).toLinearMap))
  shape := by
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (shrinkLinearEquiv.{u, v, s} A j).symm (A.toCochainComplex.d i j
      (shrinkLinearEquiv.{u, v, s} A i x)) = 0
    rw [A.toCochainComplex.shape i j h]
    exact (shrinkLinearEquiv.{u, v, s} A j).symm.map_zero
  d_comp_d' := by
    intro i j k _ _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (shrinkLinearEquiv.{u, v, s} A k).symm
      (A.toCochainComplex.d j k (shrinkLinearEquiv.{u, v, s} A j
        ((shrinkLinearEquiv.{u, v, s} A j).symm
          (A.toCochainComplex.d i j (shrinkLinearEquiv.{u, v, s} A i x))))) = 0
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (fun f ↦ f.hom) (A.toCochainComplex.d_comp_d i j k)
    have hx := LinearMap.congr_fun h (shrinkLinearEquiv.{u, v, s} A i x)
    change A.toCochainComplex.d j k
      (A.toCochainComplex.d i j (shrinkLinearEquiv.{u, v, s} A i x)) = 0 at hx
    rw [hx]
    exact (shrinkLinearEquiv.{u, v, s} A k).symm.map_zero

/-- Homogeneous multiplication on the specified shrunk carriers. -/
def shrinkMul (i j : ℤ) :
    Shrink.{s} (A.X i) →ₗ[R] Shrink.{s} (A.X j) →ₗ[R] Shrink.{s} (A.X (i + j)) :=
  (shrinkLinearEquiv.{u, v, s} A i).symm.arrowCongr
    ((shrinkLinearEquiv.{u, v, s} A j).symm.arrowCongr
      (shrinkLinearEquiv.{u, v, s} A (i + j)).symm) (A.mul i j)

@[simp] theorem shrinkMul_apply (i j : ℤ)
    (a : Shrink.{s} (A.X i)) (b : Shrink.{s} (A.X j)) :
    shrinkMul.{u, v, s} A i j a b = (shrinkLinearEquiv.{u, v, s} A (i + j)).symm
      (A.mul i j (shrinkLinearEquiv.{u, v, s} A i a) (shrinkLinearEquiv.{u, v, s} A j b)) := rfl

/-- A cochain DGA in the target universe, with explicitly transported operations. -/
def shrink : CochainDGAlgebra.{u, s} R where
  toCochainComplex := shrinkComplex.{u, v, s} A
  mul := shrinkMul.{u, v, s} A
  one := (shrinkLinearEquiv.{u, v, s} A 0).symm A.one
  mul_assoc := by
    intro i j k a b c
    apply (shrinkLinearEquiv.{u, v, s} A (i + (j + k))).injective
    change shrinkLinearEquiv.{u, v, s} A (i + (j + k))
      (cast (congrArg (fun n : ℤ ↦ Shrink.{s} (A.X n)) (add_assoc i j k))
        (shrinkMul.{u, v, s} A (i + j) k (shrinkMul.{u, v, s} A i j a b) c)) =
      shrinkLinearEquiv.{u, v, s} A (i + (j + k))
        (shrinkMul.{u, v, s} A i (j + k) a (shrinkMul.{u, v, s} A j k b c))
    rw [shrink_cast.{u, v, s} A (add_assoc i j k)]
    simp only [shrinkMul_apply, LinearEquiv.apply_symm_apply]
    exact A.mul_assoc i j k _ _ _
  one_mul := by
    intro n a
    apply (shrinkLinearEquiv.{u, v, s} A n).injective
    change shrinkLinearEquiv.{u, v, s} A n
      (cast (congrArg (fun i : ℤ ↦ Shrink.{s} (A.X i)) (zero_add n))
        (shrinkMul.{u, v, s} A 0 n ((shrinkLinearEquiv.{u, v, s} A 0).symm A.one) a)) = _
    rw [shrink_cast.{u, v, s} A (zero_add n)]
    simp only [shrinkMul_apply, LinearEquiv.apply_symm_apply]
    exact A.one_mul n _
  mul_one := by
    intro n a
    apply (shrinkLinearEquiv.{u, v, s} A n).injective
    change shrinkLinearEquiv.{u, v, s} A n
      (cast (congrArg (fun i : ℤ ↦ Shrink.{s} (A.X i)) (add_zero n))
        (shrinkMul.{u, v, s} A n 0 a ((shrinkLinearEquiv.{u, v, s} A 0).symm A.one))) = _
    rw [shrink_cast.{u, v, s} A (add_zero n)]
    simp only [shrinkMul_apply, LinearEquiv.apply_symm_apply]
    exact A.mul_one n _
  leibniz := by
    intro n m a b
    apply (shrinkLinearEquiv.{u, v, s} A (n + m + 1)).injective
    change shrinkLinearEquiv.{u, v, s} A (n + m + 1)
      ((shrinkLinearEquiv.{u, v, s} A (n + m + 1)).symm
        (A.d (n + m) (shrinkLinearEquiv.{u, v, s} A (n + m) (shrinkMul.{u, v, s} A n m a b)))) =
      shrinkLinearEquiv.{u, v, s} A (n + m + 1)
        (cast (congrArg (fun i : ℤ ↦ Shrink.{s} (A.X i)) (leftLeibnizIndex n m))
          (shrinkMul.{u, v, s} A (n + 1) m
            ((shrinkLinearEquiv.{u, v, s} A (n + 1)).symm (A.d n (shrinkLinearEquiv.{u, v, s} A n a))) b) +
          n.negOnePow •
            cast (congrArg (fun i : ℤ ↦ Shrink.{s} (A.X i)) (rightLeibnizIndex n m))
              (shrinkMul.{u, v, s} A n (m + 1) a
                ((shrinkLinearEquiv.{u, v, s} A (m + 1)).symm (A.d m (shrinkLinearEquiv.{u, v, s} A m b)))))
    rw [map_add, Units.smul_def, map_zsmul,
      shrink_cast.{u, v, s} A (leftLeibnizIndex n m),
      shrink_cast.{u, v, s} A (rightLeibnizIndex n m)]
    simp only [shrinkMul_apply, LinearEquiv.apply_symm_apply]
    change A.d (n + m) (A.mul n m _ _) = _
    rw [← Units.smul_def]
    exact A.leibniz n m _ _

/-- The comparison to the original algebra, using the specified shrinking equivalences. -/
def shrinkDown : Hom (shrink.{u, v, s} A) A where
  map n := (shrinkLinearEquiv.{u, v, s} A n).toLinearMap
  comm_d := by
    intro i j _
    apply LinearMap.ext
    intro x
    exact (LinearEquiv.apply_symm_apply (shrinkLinearEquiv.{u, v, s} A j) _).symm
  map_one := LinearEquiv.apply_symm_apply _ _
  map_mul := by
    intro n m a b
    exact LinearEquiv.apply_symm_apply _ _

/-- The inverse comparison, explicitly given by the inverse shrinking equivalences. -/
def shrinkUp : Hom A (shrink.{u, v, s} A) where
  map n := (shrinkLinearEquiv.{u, v, s} A n).symm.toLinearMap
  comm_d := by
    intro i j _
    apply LinearMap.ext
    intro x
    change (shrinkLinearEquiv.{u, v, s} A j).symm
      (A.toCochainComplex.d i j
        (shrinkLinearEquiv.{u, v, s} A i ((shrinkLinearEquiv.{u, v, s} A i).symm x))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_one := rfl
  map_mul := by
    intro n m a b
    change (shrinkLinearEquiv.{u, v, s} A (n + m)).symm (A.mul n m a b) =
      (shrinkLinearEquiv.{u, v, s} A (n + m)).symm (A.mul n m
        (shrinkLinearEquiv.{u, v, s} A n ((shrinkLinearEquiv.{u, v, s} A n).symm a))
        (shrinkLinearEquiv.{u, v, s} A m ((shrinkLinearEquiv.{u, v, s} A m).symm b)))
    simp only [LinearEquiv.apply_symm_apply]

@[simp] theorem shrinkDown_shrinkUp (n : ℤ) (a : A.X n) :
    (shrinkDown.{u, v, s} A).map n ((shrinkUp.{u, v, s} A).map n a) = a :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem shrinkUp_shrinkDown (n : ℤ) (a : (shrink.{u, v, s} A).X n) :
    (shrinkUp.{u, v, s} A).map n ((shrinkDown.{u, v, s} A).map n a) = a :=
  LinearEquiv.symm_apply_apply _ _

@[simp] theorem shrink_d_apply (n : ℤ) (a : (shrink.{u, v, s} A).X n) :
    (shrink A).d n a = (shrinkLinearEquiv.{u, v, s} A (n + 1)).symm
      (A.d n (shrinkLinearEquiv.{u, v, s} A n a)) := rfl

end CochainDGAlgebra
