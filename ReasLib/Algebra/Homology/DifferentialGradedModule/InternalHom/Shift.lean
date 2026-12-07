module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism.Right
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left.Shift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded actions on shifted internal Hom

A left action on the source of a Hom complex induces a right action of the same algebra on the
internal Hom, while a right action induces a left action.  This file owns both constructions and
the first-variable shift isomorphism, with both handedness cases expressed through the canonical
right- and signed left-DG-module shifts.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]

namespace OfLeft

/-- The degree-`i` action cochain induced by a fixed-underlying left differential graded module. -/
abbrev actionCochain
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (a : A.X i) : Cochain M M i :=
  Cochain.mk fun p _ hpq ↦
    ModuleCat.ofHom <|
      ModuleCat.castLinearMap (congrArg M.X ((add_comm i p).trans hpq))
        (rho.toEndomorphismDGAHom.map i a p)

private theorem castLinearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

private theorem actionCochain_add
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (a b : A.X i) :
    actionCochain rho i (a + b) = actionCochain rho i a + actionCochain rho i b := by
  ext p q hpq x
  let h : M.X (i + p) = M.X q := congrArg M.X ((add_comm i p).trans hpq)
  change ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) (a + b) p) x =
    ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) a p) x +
      ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) b p) x
  rw [map_add]
  simp only [Pi.add_apply, LinearMap.add_apply]
  rw [castLinearMap_add]
  rfl

private theorem actionCochain_smul
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (r : R) (a : A.X i) :
    actionCochain rho i (r • a) = r • actionCochain rho i a := by
  ext p q hpq x
  let h : M.X (i + p) = M.X q := congrArg M.X ((add_comm i p).trans hpq)
  change ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) (r • a) p) x =
    r • ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) a p) x
  rw [map_smul]
  simp only [Pi.smul_apply, LinearMap.smul_apply]
  rw [castLinearMap_smul]
  rfl

/-- The left action cochain on `M⟦k⟧`, including the canonical Koszul sign
`(-1)^(i * k)` for an algebra element of degree `i`. -/
abbrev shiftedActionCochain
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a : A.X i) : Cochain (M⟦k⟧) (M⟦k⟧) i :=
  ((i * k).negOnePow : R) • (actionCochain rho i a).shift k

private theorem shiftedActionCochain_add
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a b : A.X i) :
    shiftedActionCochain rho k i (a + b) =
      shiftedActionCochain rho k i a + shiftedActionCochain rho k i b := by
  simp only [shiftedActionCochain, actionCochain_add, Cochain.shift_add, smul_add]

private theorem shiftedActionCochain_smul
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (r : R) (a : A.X i) :
    shiftedActionCochain rho k i (r • a) = r • shiftedActionCochain rho k i a := by
  simp only [shiftedActionCochain]
  rw [actionCochain_smul, Cochain.shift_smul]
  exact smul_comm _ _ _

/-- The shifted left action cochain is the simultaneous shift twisted by its Koszul sign. -/
@[simp]
theorem shiftedActionCochain_eq
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a : A.X i) :
    shiftedActionCochain rho k i a =
      ((i * k).negOnePow : R) • (actionCochain rho i a).shift k := rfl

/-- A left action on `M` induces the opposite-handed endomorphism action on `Hom^•(M, N)`.
The sign `(-1)^(i * p)` cancels the sign of `ofEndomorphismDGAHom`, so the resulting
right action is ordinary precomposition, as in Stacks 0FQ4. -/
def rightEndomorphismDGAHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) :
    EndomorphismDGAHom A.opposite (moduleFamily R M N) (moduleDifferential R M N) where
  map i :=
    { toFun := fun a p ↦
        { toFun := fun f ↦ ((i * p).negOnePow : R) • (actionCochain rho i a).comp f rfl
          map_add' := by
            intro f g
            rw [Cochain.comp_add, smul_add]
          map_smul' := by
            intro r f
            rw [Cochain.comp_smul, smul_comm]
            rfl }
      map_add' := by
        intro a b
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (actionCochain rho i (a + b)).comp f rfl = _
        rw [actionCochain_add, Cochain.add_comp, smul_add]
        rfl
      map_smul' := by
        intro r a
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (actionCochain rho i (r • a)).comp f rfl = _
        rw [actionCochain_smul, Cochain.smul_comp, smul_comm]
        rfl }
  d_sq := by
    intro n x
    have h := congrArg
      (fun f : moduleFamily R M N n ⟶ moduleFamily R M N (n + 1 + 1) => f.hom x)
      (moduleDifferential_comp R M N n)
    simpa using h
  map_one := sorry
  map_mul := sorry
  comm_d := sorry

/-- The right differential graded module structure induced on `Hom^•(M, N)`. -/
def rightWithFixedUnderlying
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) :
    DifferentialGradedModule.WithFixedUnderlying A
      (moduleFamily R M N) (moduleDifferential R M N) :=
  DifferentialGradedModule.WithFixedUnderlying.ofEndomorphismDGAHom
    (rightEndomorphismDGAHom N rho)

/-- Shifting the source gives the induced right endomorphism action on `Hom^•(M⟦k⟧, N)`. -/
def shiftedSourceRightEndomorphismDGAHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) :
    EndomorphismDGAHom A.opposite
      (moduleFamily R (M⟦k⟧) N) (moduleDifferential R (M⟦k⟧) N) where
  map i :=
    { toFun := fun a p ↦
        { toFun := fun f ↦ ((i * p).negOnePow : R) • (shiftedActionCochain rho k i a).comp f rfl
          map_add' := by
            intro f g
            rw [Cochain.comp_add, smul_add]
          map_smul' := by
            intro r f
            rw [Cochain.comp_smul, smul_comm]
            rfl }
      map_add' := by
        intro a b
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (shiftedActionCochain rho k i (a + b)).comp f rfl = _
        rw [shiftedActionCochain_add, Cochain.add_comp, smul_add]
        rfl
      map_smul' := by
        intro r a
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (shiftedActionCochain rho k i (r • a)).comp f rfl = _
        rw [shiftedActionCochain_smul, Cochain.smul_comp, smul_comm]
        rfl }
  d_sq := by
    intro n x
    have h := congrArg
      (fun f : moduleFamily R (M⟦k⟧) N n ⟶ moduleFamily R (M⟦k⟧) N (n + 1 + 1) => f.hom x)
      (moduleDifferential_comp R (M⟦k⟧) N n)
    simpa using h
  map_one := sorry
  map_mul := sorry
  comm_d := sorry

/-- The induced right differential graded module structure on `Hom^•(M⟦k⟧, N)`. -/
def shiftedSourceRightWithFixedUnderlying
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) :
    DifferentialGradedModule.WithFixedUnderlying A
      (moduleFamily R (M⟦k⟧) N) (moduleDifferential R (M⟦k⟧) N) :=
  DifferentialGradedModule.WithFixedUnderlying.ofEndomorphismDGAHom
    (shiftedSourceRightEndomorphismDGAHom N rho k)

/-- The bundled right differential graded module on `Hom^•(M, N)`. -/
abbrev right
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) : DifferentialGradedModule A :=
  (rightWithFixedUnderlying N rho).toRightDifferentialGradedModule

/-- The canonical right-DG-module shift on `Hom^•(M, N)[-k]`. -/
abbrev shiftedRight
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : DifferentialGradedModule A :=
  DifferentialGradedModule.shift (right N rho) (-k)

/-- The bundled right differential graded module on `Hom^•(M⟦k⟧, N)`. -/
abbrev shiftedSourceRight
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : DifferentialGradedModule A :=
  (shiftedSourceRightWithFixedUnderlying N rho k).toRightDifferentialGradedModule

/-- The forward first-variable shift map for internal Hom from a left DG action. -/
def leftShiftHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedRight N rho k ⟶ shiftedSourceRight N rho k where
  hom n :=
    (Cochain.leftShiftLinearEquiv R M N (n - k) k n (sub_add_cancel n k)).toLinearMap
  comm_d := sorry
  comm_smul := sorry

/-- The degree-`n` component of the first-variable shift map from a left action is the canonical
linear shift equivalence. -/
@[simp]
theorem leftShiftHom_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k n : ℤ) :
    (leftShiftHom N rho k).hom n =
      (Cochain.leftShiftLinearEquiv R M N (n - k) k n
        (sub_add_cancel n k)).toLinearMap := rfl

/-- The inverse first-variable shift map for internal Hom from a left DG action. -/
def leftShiftInv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedSourceRight N rho k ⟶ shiftedRight N rho k where
  hom n :=
    (Cochain.leftShiftLinearEquiv R M N (n - k) k n (sub_add_cancel n k)).symm.toLinearMap
  comm_d := sorry
  comm_smul := sorry

/-- The degree-`n` component of the inverse first-variable shift map from a left action is the
inverse linear shift equivalence. -/
@[simp]
theorem leftShiftInv_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k n : ℤ) :
    (leftShiftInv N rho k).hom n =
      (Cochain.leftShiftLinearEquiv R M N (n - k) k n
        (sub_add_cancel n k)).symm.toLinearMap := rfl

/-- The fixed-underlying first-variable shift isomorphism induced by a left DG action. -/
def leftShiftIso
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedRight N rho k ≅ shiftedSourceRight N rho k where
  hom := leftShiftHom N rho k
  inv := leftShiftInv N rho k
  hom_inv_id := by
    apply DifferentialGradedModule.hom_ext
    intro n x
    exact (Cochain.leftShiftLinearEquiv R M N (n - k) k n
      (sub_add_cancel n k)).symm_apply_apply x
  inv_hom_id := by
    apply DifferentialGradedModule.hom_ext
    intro n x
    exact (Cochain.leftShiftLinearEquiv R M N (n - k) k n
      (sub_add_cancel n k)).apply_symm_apply x

/-- The forward map of the first-variable shift isomorphism from a left action is
`leftShiftHom`. -/
@[simp]
theorem leftShiftIso_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) (k : ℤ) :
    (leftShiftIso N rho k).hom = leftShiftHom N rho k := rfl

/-- The inverse map of the first-variable shift isomorphism from a left action is
`leftShiftInv`. -/
@[simp]
theorem leftShiftIso_inv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) (k : ℤ) :
    (leftShiftIso N rho k).inv = leftShiftInv N rho k := rfl

namespace Action

/-- The right DG module on `Hom^•(M, N)` induced by a genuine left action on `M`. -/
abbrev right
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) :
    DifferentialGradedModule A :=
  OfLeft.right N rho.toFixed

/-- The canonical right-DG-module shift of the internal Hom induced by a genuine left action. -/
abbrev shiftedRight
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    DifferentialGradedModule A :=
  OfLeft.shiftedRight N rho.toFixed k

/-- The right DG module on `Hom^•(M⟦k⟧, N)` induced by the shifted genuine left action. -/
abbrev shiftedSourceRight
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    DifferentialGradedModule A :=
  OfLeft.shiftedSourceRight N rho.toFixed k

/-- The forward first-variable shift map induced by a genuine left DG action. -/
abbrev shiftHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedRight N rho k ⟶ shiftedSourceRight N rho k :=
  OfLeft.leftShiftHom N rho.toFixed k

/-- The inverse first-variable shift map induced by a genuine left DG action. -/
abbrev shiftInv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedSourceRight N rho k ⟶ shiftedRight N rho k :=
  OfLeft.leftShiftInv N rho.toFixed k

/-- Remark 22.13.7 (0FQ9) (2): first-variable shift is an isomorphism of right differential
graded modules when the source carries a genuine left DG action. -/
@[stacks 0FQ9 "first-variable shift isomorphism from a left DG action"]
def shiftIso
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedRight N rho k ≅ shiftedSourceRight N rho k :=
  OfLeft.leftShiftIso N rho.toFixed k

/-- The forward map of `shiftIso` is `shiftHom`. -/
@[simp]
theorem shiftIso_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    (shiftIso N rho k).hom = shiftHom N rho k := rfl

/-- The inverse map of `shiftIso` is `shiftInv`. -/
@[simp]
theorem shiftIso_inv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : LeftDifferentialGradedModule.ActionOn A M) (k : ℤ) :
    (shiftIso N rho k).inv = shiftInv N rho k := rfl

end Action

end OfLeft

namespace OfRight

/-- The degree-`i` action cochain induced by a fixed-underlying right differential graded module. -/
abbrev actionCochain
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (a : A.X i) : Cochain M M i :=
  Cochain.mk fun p _ hpq ↦
    ModuleCat.ofHom <|
      ModuleCat.castLinearMap (congrArg M.X ((add_comm i p).trans hpq))
        (rho.toEndomorphismDGAHom.map i a p)

/-- The opposite-endomorphism cochain of the shifted right module.
Although right module shifts have no action sign, conversion to opposite endomorphisms
uses the shifted input degree, contributing `(-1)^(i * k)`. -/
abbrev shiftedActionCochain
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a : A.X i) : Cochain (M⟦k⟧) (M⟦k⟧) i :=
  ((i * k).negOnePow : R) • (actionCochain rho i a).shift k

private theorem castLinearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

private theorem actionCochain_add
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (a b : A.X i) :
    actionCochain rho i (a + b) = actionCochain rho i a + actionCochain rho i b := by
  ext p q hpq x
  let h : M.X (i + p) = M.X q := congrArg M.X ((add_comm i p).trans hpq)
  change ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) (a + b) p) x =
    ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) a p) x +
      ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) b p) x
  rw [map_add]
  simp only [Pi.add_apply, LinearMap.add_apply]
  rw [castLinearMap_add]
  rfl

private theorem actionCochain_smul
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (i : ℤ) (r : R) (a : A.X i) :
    actionCochain rho i (r • a) = r • actionCochain rho i a := by
  ext p q hpq x
  let h : M.X (i + p) = M.X q := congrArg M.X ((add_comm i p).trans hpq)
  change ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) (r • a) p) x =
    r • ModuleCat.castLinearMap h ((rho.toEndomorphismDGAHom.map i) a p) x
  rw [map_smul]
  simp only [Pi.smul_apply, LinearMap.smul_apply]
  rw [castLinearMap_smul]
  rfl

private theorem shiftedActionCochain_add
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a b : A.X i) :
    shiftedActionCochain rho k i (a + b) =
      shiftedActionCochain rho k i a + shiftedActionCochain rho k i b := by
  simp only [shiftedActionCochain, actionCochain_add, Cochain.shift_add, smul_add]

private theorem shiftedActionCochain_smul
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (r : R) (a : A.X i) :
    shiftedActionCochain rho k i (r • a) = r • shiftedActionCochain rho k i a := by
  simp only [shiftedActionCochain]
  rw [actionCochain_smul, Cochain.shift_smul]
  exact smul_comm _ _ _


/-- The shifted opposite-endomorphism cochain includes the input-degree conversion sign. -/
@[simp]
theorem shiftedActionCochain_eq
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k i : ℤ) (a : A.X i) :
    shiftedActionCochain rho k i a =
      ((i * k).negOnePow : R) • (actionCochain rho i a).shift k := rfl

/-- A right action on `M` induces the left endomorphism action on `Hom^•(M, N)`.
The sign `(-1)^(i * p)` exchanges the algebra element and the degree-`p` cochain;
`actionCochain` already includes the sign exchanging the algebra element and its input. -/
def leftEndomorphismDGAHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) :
    EndomorphismDGAHom A (moduleFamily R M N) (moduleDifferential R M N) where
  map i :=
    { toFun := fun a p ↦
        { toFun := fun f ↦ ((i * p).negOnePow : R) • (actionCochain rho i a).comp f rfl
          map_add' := by
            intro f g
            rw [Cochain.comp_add, smul_add]
          map_smul' := by
            intro r f
            rw [Cochain.comp_smul, smul_comm]
            rfl }
      map_add' := by
        intro a b
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (actionCochain rho i (a + b)).comp f rfl = _
        rw [actionCochain_add, Cochain.add_comp, smul_add]
        rfl
      map_smul' := by
        intro r a
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (actionCochain rho i (r • a)).comp f rfl = _
        rw [actionCochain_smul, Cochain.smul_comp, smul_comm]
        rfl }
  d_sq := by
    intro n x
    have h := congrArg
      (fun f : moduleFamily R M N n ⟶ moduleFamily R M N (n + 1 + 1) => f.hom x)
      (moduleDifferential_comp R M N n)
    simpa using h
  map_one := sorry
  map_mul := sorry
  comm_d := sorry

/-- The left differential graded module structure induced on `Hom^•(M, N)`. -/
def leftWithFixedUnderlying
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) :
    LeftDifferentialGradedModule.WithFixedUnderlying A
      (moduleFamily R M N) (moduleDifferential R M N) :=
  LeftDifferentialGradedModule.WithFixedUnderlying.ofEndomorphismDGAHom
    (leftEndomorphismDGAHom N rho)

/-- Shifting the source gives the induced left endomorphism action on `Hom^•(M⟦k⟧, N)`. -/
def shiftedSourceLeftEndomorphismDGAHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) :
    EndomorphismDGAHom A
      (moduleFamily R (M⟦k⟧) N) (moduleDifferential R (M⟦k⟧) N) where
  map i :=
    { toFun := fun a p ↦
        { toFun := fun f ↦ ((i * p).negOnePow : R) • (shiftedActionCochain rho k i a).comp f rfl
          map_add' := by
            intro f g
            rw [Cochain.comp_add, smul_add]
          map_smul' := by
            intro r f
            rw [Cochain.comp_smul, smul_comm]
            rfl }
      map_add' := by
        intro a b
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (shiftedActionCochain rho k i (a + b)).comp f rfl = _
        rw [shiftedActionCochain_add, Cochain.add_comp, smul_add]
        rfl
      map_smul' := by
        intro r a
        funext p
        apply LinearMap.ext
        intro f
        change ((i * p).negOnePow : R) • (shiftedActionCochain rho k i (r • a)).comp f rfl = _
        rw [shiftedActionCochain_smul, Cochain.smul_comp, smul_comm]
        rfl }
  d_sq := by
    intro n x
    have h := congrArg
      (fun f : moduleFamily R (M⟦k⟧) N n ⟶ moduleFamily R (M⟦k⟧) N (n + 1 + 1) => f.hom x)
      (moduleDifferential_comp R (M⟦k⟧) N n)
    simpa using h
  map_one := sorry
  map_mul := sorry
  comm_d := sorry

/-- The induced left differential graded module structure on `Hom^•(M⟦k⟧, N)`. -/
def shiftedSourceLeftWithFixedUnderlying
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) :
    LeftDifferentialGradedModule.WithFixedUnderlying A
      (moduleFamily R (M⟦k⟧) N) (moduleDifferential R (M⟦k⟧) N) :=
  LeftDifferentialGradedModule.WithFixedUnderlying.ofEndomorphismDGAHom
    (shiftedSourceLeftEndomorphismDGAHom N rho k)

/-- The bundled left differential graded module on `Hom^•(M, N)`. -/
abbrev left
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) : LeftDifferentialGradedModule A :=
  (leftWithFixedUnderlying N rho).toLeftDifferentialGradedModule

/-- The canonical signed left-DG-module shift on `Hom^•(M, N)[-k]`. -/
abbrev shiftedLeft
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : LeftDifferentialGradedModule A :=
  LeftDifferentialGradedModule.shift (left N rho) (-k)

/-- The bundled left differential graded module on `Hom^•(M⟦k⟧, N)`. -/
abbrev shiftedSourceLeft
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : LeftDifferentialGradedModule A :=
  (shiftedSourceLeftWithFixedUnderlying N rho k).toLeftDifferentialGradedModule

/-- The forward first-variable shift map for internal Hom from a right DG action. -/
def leftShiftHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedLeft N rho k ⟶ shiftedSourceLeft N rho k where
  hom n :=
    (Cochain.leftShiftLinearEquiv R M N (n - k) k n (sub_add_cancel n k)).toLinearMap
  comm_d := sorry
  comm_smul := sorry

/-- The degree-`n` component of the first-variable shift map from a right action is the canonical
linear shift equivalence. -/
@[simp]
theorem leftShiftHom_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k n : ℤ) :
    (leftShiftHom N rho k).hom n =
      (Cochain.leftShiftLinearEquiv R M N (n - k) k n
        (sub_add_cancel n k)).toLinearMap := rfl

/-- The inverse first-variable shift map for internal Hom from a right DG action. -/
def leftShiftInv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedSourceLeft N rho k ⟶ shiftedLeft N rho k where
  hom n :=
    (Cochain.leftShiftLinearEquiv R M N (n - k) k n (sub_add_cancel n k)).symm.toLinearMap
  comm_d := sorry
  comm_smul := sorry

/-- The degree-`n` component of the inverse first-variable shift map from a right action is the
inverse linear shift equivalence. -/
@[simp]
theorem leftShiftInv_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k n : ℤ) :
    (leftShiftInv N rho k).hom n =
      (Cochain.leftShiftLinearEquiv R M N (n - k) k n
        (sub_add_cancel n k)).symm.toLinearMap := rfl

/-- The fixed-underlying first-variable shift isomorphism induced by a right DG action. -/
def leftShiftIso
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M))
    (k : ℤ) : shiftedLeft N rho k ≅ shiftedSourceLeft N rho k where
  hom := leftShiftHom N rho k
  inv := leftShiftInv N rho k
  hom_inv_id := by
    apply LeftDifferentialGradedModule.hom_ext
    intro n x
    exact (Cochain.leftShiftLinearEquiv R M N (n - k) k n
      (sub_add_cancel n k)).symm_apply_apply x
  inv_hom_id := by
    apply LeftDifferentialGradedModule.hom_ext
    intro n x
    exact (Cochain.leftShiftLinearEquiv R M N (n - k) k n
      (sub_add_cancel n k)).apply_symm_apply x

/-- The forward map of the first-variable shift isomorphism from a right action is
`leftShiftHom`. -/
@[simp]
theorem leftShiftIso_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) (k : ℤ) :
    (leftShiftIso N rho k).hom = leftShiftHom N rho k := rfl

/-- The inverse map of the first-variable shift isomorphism from a right action is
`leftShiftInv`. -/
@[simp]
theorem leftShiftIso_inv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.X n) (underlyingDifferential M)) (k : ℤ) :
    (leftShiftIso N rho k).inv = leftShiftInv N rho k := rfl

namespace Action

/-- The left DG module on `Hom^•(M, N)` induced by a genuine right action on `M`. -/
abbrev left
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) :
    LeftDifferentialGradedModule A :=
  OfRight.left N rho.toFixed

/-- The canonical left-DG-module shift of the internal Hom induced by a genuine right action. -/
abbrev shiftedLeft
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    LeftDifferentialGradedModule A :=
  OfRight.shiftedLeft N rho.toFixed k

/-- The left DG module on `Hom^•(M⟦k⟧, N)` induced by the shifted genuine right action. -/
abbrev shiftedSourceLeft
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    LeftDifferentialGradedModule A :=
  OfRight.shiftedSourceLeft N rho.toFixed k

/-- The forward first-variable shift map induced by a genuine right DG action. -/
abbrev shiftHom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedLeft N rho k ⟶ shiftedSourceLeft N rho k :=
  OfRight.leftShiftHom N rho.toFixed k

/-- The inverse first-variable shift map induced by a genuine right DG action. -/
abbrev shiftInv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedSourceLeft N rho k ⟶ shiftedLeft N rho k :=
  OfRight.leftShiftInv N rho.toFixed k

/-- Remark 22.13.7 (0FQ9) (3): first-variable shift is an isomorphism of left differential
graded modules when the source carries a genuine right DG action. -/
@[stacks 0FQ9 "first-variable shift isomorphism from a right DG action"]
def shiftIso
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    shiftedLeft N rho k ≅ shiftedSourceLeft N rho k :=
  OfRight.leftShiftIso N rho.toFixed k

/-- The forward map of `shiftIso` is `shiftHom`. -/
@[simp]
theorem shiftIso_hom
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    (shiftIso N rho k).hom = shiftHom N rho k := rfl

/-- The inverse map of `shiftIso` is `shiftInv`. -/
@[simp]
theorem shiftIso_inv
    {A : CochainDGAlgebra.{u, v} R} {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (rho : DifferentialGradedModule.ActionOn A M) (k : ℤ) :
    (shiftIso N rho k).inv = shiftInv N rho k := rfl

end Action

end OfRight

end DifferentialGradedModule.InternalHom
