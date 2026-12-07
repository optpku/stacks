module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Shrink
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction

/-!
# Scalar transport for small-algebra property-I resolutions

These are the scalar-transport operations needed to apply a resolution construction
over a shrunk algebra and return its augmentation to the original algebra. Module
carriers are never lifted: the algebra universe `v`, shrinking universe `s`, and
module universe `w` are independent.

This leaf does not select a resolution from `Resolution.nonempty`. A specified
resolution construction and transport of its property-I filtration remain necessary
before this scalar transport can supply a property-I resolution for every module.
-/

@[expose] public section

noncomputable section

universe u v s w

open CategoryTheory

namespace DifferentialGradedModule.PropertyI.SmallResolution

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R) [∀ n : ℤ, Small.{s} (A.X n)]

/-- The specified small scalar algebra. -/
abbrev algebra : CochainDGAlgebra.{u, s} R := CochainDGAlgebra.shrink A

/-- Regard an input module as a module over the specified small scalar algebra. -/
abbrev input (M : DifferentialGradedModule.{u, w} A) :
    DifferentialGradedModule.{u, w} (algebra.{u, v, s} A) :=
  (CochainDGAlgebra.shrinkDown.{u, v, s} A).restrictModule M

/-- Return a module over the small scalar algebra to the original scalar algebra. -/
abbrev output (I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A)) :
    DifferentialGradedModule.{u, w} A :=
  (CochainDGAlgebra.shrinkUp.{u, v, s} A).restrictModule I

@[simp] theorem input_d (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    (input.{u, v, s, w} A M).d n = M.d n := rfl

@[simp] theorem output_d
    (I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A)) (n : ℤ) :
    (output A I).d n = I.d n := rfl

@[simp] theorem input_smul (M : DifferentialGradedModule.{u, w} A)
    (p i : ℤ) (x : M.X p) (a : (algebra.{u, v, s} A).X i) :
    (input A M).smul p i x a =
      M.smul p i x ((CochainDGAlgebra.shrinkDown A).map i a) := rfl

@[simp] theorem output_smul
    (I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A))
    (p i : ℤ) (x : I.X p) (a : A.X i) :
    (output A I).smul p i x a =
      I.smul p i x ((CochainDGAlgebra.shrinkUp A).map i a) := rfl

private theorem hom_ext {B : CochainDGAlgebra.{u, v} R}
    {M N : DifferentialGradedModule.{u, w} B} {f g : M ⟶ N}
    (h : ∀ n x, f.hom n x = g.hom n x) : f = g := by
  have hh : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases hh
  rfl

/-- Both comparisons are identities on the unchanged input carriers. -/
def inputOutputIso (M : DifferentialGradedModule.{u, w} A) :
    output A (input.{u, v, s, w} A M) ≅ M where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by
        intro p i x a
        change M.smul p i x ((CochainDGAlgebra.shrinkDown A).map i
          ((CochainDGAlgebra.shrinkUp A).map i a)) = M.smul p i x a
        rw [CochainDGAlgebra.shrinkDown_shrinkUp] }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by
        intro p i x a
        change M.smul p i x a = M.smul p i x ((CochainDGAlgebra.shrinkDown A).map i
          ((CochainDGAlgebra.shrinkUp A).map i a))
        rw [CochainDGAlgebra.shrinkDown_shrinkUp] }
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

/-- Both comparisons are identities on the unchanged output carriers. -/
def outputInputIso
    (I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A)) :
    input A (output A I) ≅ I where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by
        intro p i x a
        change I.smul p i x ((CochainDGAlgebra.shrinkUp A).map i
          ((CochainDGAlgebra.shrinkDown A).map i a)) = I.smul p i x a
        rw [CochainDGAlgebra.shrinkUp_shrinkDown] }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by
        intro p i x a
        change I.smul p i x a = I.smul p i x ((CochainDGAlgebra.shrinkUp A).map i
          ((CochainDGAlgebra.shrinkDown A).map i a))
        rw [CochainDGAlgebra.shrinkUp_shrinkDown] }
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

/-- Transport a specified augmentation back to the original algebra, without changing
its degreewise maps. No resolving object or augmentation is selected by this operation. -/
def augmentation {M : DifferentialGradedModule.{u, w} A}
    {I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A)}
    (f : input A M ⟶ I) : M ⟶ output A I where
  hom := f.hom
  comm_d := f.comm_d
  comm_smul := by
    intro p i x a
    have h := f.comm_smul p i x ((CochainDGAlgebra.shrinkUp A).map i a)
    change f.hom (p + i) (M.smul p i x ((CochainDGAlgebra.shrinkDown A).map i
      ((CochainDGAlgebra.shrinkUp A).map i a))) =
      I.smul p i (f.hom p x) ((CochainDGAlgebra.shrinkUp A).map i a) at h
    rw [CochainDGAlgebra.shrinkDown_shrinkUp] at h
    exact h

@[simp] theorem augmentation_hom {M : DifferentialGradedModule.{u, w} A}
    {I : DifferentialGradedModule.{u, w} (algebra.{u, v, s} A)}
    (f : input A M ⟶ I) (n : ℤ) : (augmentation A f).hom n = f.hom n := rfl

end DifferentialGradedModule.PropertyI.SmallResolution
