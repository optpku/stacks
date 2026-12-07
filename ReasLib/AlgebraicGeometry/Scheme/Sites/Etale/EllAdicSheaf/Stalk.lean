module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf

/-!
# Geometric stalks of ℚ_[ℓ]-sheaves

The geometric stalk of a `ℤ_[ℓ]`-sheaf is the inverse limit of the component
stalks at a geometric point, with `ℤ_[ℓ]`-action by residue nsmul. The stalk of
`F' ⊗ ℚ_[ℓ]` is that module after extending scalars to `ℚ_[ℓ]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open GrothendieckTopology.Point

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The geometric stalk of a stage at a geometric point, as an abelian group. -/
def componentStalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    AddCommGrpCat.{u} :=
  (GeometricPoint.toSmallEtalePoint x).sheafFiber.obj (F.stage n)

/-- Stage stalks are the fibre functor of the geometric point applied to the stage. -/
theorem componentStalk_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    F.componentStalk x n =
      (GeometricPoint.toSmallEtalePoint x).sheafFiber.obj (F.stage n) := rfl

/-- The inverse system of geometric component stalks at a geometric point. -/
def componentStalkSystem (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    SequentialInverseSystem AddCommGrpCat.{u} :=
  F.system ⋙ (GeometricPoint.toSmallEtalePoint x).sheafFiber

/-- The component-stalk system is the fibre functor applied to the inverse system. -/
theorem componentStalkSystem_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    F.componentStalkSystem x =
      F.system ⋙ (GeometricPoint.toSmallEtalePoint x).sheafFiber := rfl

/-- The geometric stalk of a `ℤ_[ℓ]`-sheaf, as the inverse limit of its component stalks. -/
def stalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) : AddCommGrpCat.{u} :=
  limit (F.componentStalkSystem x)

/-- Unfolding of the geometric `ℤ_[ℓ]`-stalk as an inverse limit. -/
theorem stalk_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    F.stalk x = limit (F.componentStalkSystem x) := rfl

/-- The cone projection from the geometric stalk onto a component stalk. -/
def stalk_π (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    F.stalk x ⟶ F.componentStalk x n :=
  limit.π (F.componentStalkSystem x) (op n)

/-- The stalk projection is the inverse-limit projection of `componentStalkSystem`. -/
theorem stalk_π_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    F.stalk_π x n = limit.π (F.componentStalkSystem x) (op n) := rfl

/-- The annihilator of a stage also annihilates its geometric fibre. -/
theorem componentStalk_pow_nsmul (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ)
    (y : F.componentStalk x n) : (ℓ ^ (n + 1)) • y = 0 := by
  let P := (GeometricPoint.toSmallEtalePoint x).sheafFiber (A := AddCommGrpCat.{u})
  letI : P.Additive := Functor.additive_of_preserves_binary_products P
  have h := congrArg (fun f => P.map f) (F.isKilled n)
  rw [P.map_nsmul, P.map_id, P.map_zero] at h
  exact congrArg (fun f : F.componentStalk x n ⟶ F.componentStalk x n => f y) h

/-- The components of scalar multiplication by a `ℤ_[ℓ]`-integer on a geometric stalk. -/
def stalkSMulπ (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) :
    (Functor.const ℕᵒᵖ).obj (F.stalk x) ⟶ F.componentStalkSystem x where
  app n := (PadicInt.toZModPow (n.unop + 1) a).val • limit.π (F.componentStalkSystem x) n
  naturality := by
    intro i j f
    change 𝟙 (limit (F.componentStalkSystem x)) ≫
        ((PadicInt.toZModPow (j.unop + 1) a).val •
          limit.π (F.componentStalkSystem x) j) =
      ((PadicInt.toZModPow (i.unop + 1) a).val •
        limit.π (F.componentStalkSystem x) i) ≫ (F.componentStalkSystem x).map f
    rw [Category.id_comp, Preadditive.nsmul_comp, limit.w]
    ext y
    change (PadicInt.toZModPow (j.unop + 1) a).val • (limit.π (F.componentStalkSystem x) j y) =
      (PadicInt.toZModPow (i.unop + 1) a).val • (limit.π (F.componentStalkSystem x) j y)
    have hres :
        (PadicInt.toZModPow (i.unop + 1) a).val % (ℓ ^ (j.unop + 1)) =
          (PadicInt.toZModPow (j.unop + 1) a).val := by
      have h := congrArg ZMod.val
        (PadicInt.cast_toZModPow (j.unop + 1) (i.unop + 1)
          (Nat.succ_le_succ (leOfHom f.unop)) a)
      simpa only [ZMod.cast_eq_val, ZMod.val_natCast] using h
    calc
      (PadicInt.toZModPow (j.unop + 1) a).val •
          (limit.π (F.componentStalkSystem x) j y) =
        ((PadicInt.toZModPow (i.unop + 1) a).val % (ℓ ^ (j.unop + 1))) •
          (limit.π (F.componentStalkSystem x) j y) :=
        congrArg (fun k : ℕ => k • (limit.π (F.componentStalkSystem x) j y)) hres.symm
      _ = (PadicInt.toZModPow (i.unop + 1) a).val •
          (limit.π (F.componentStalkSystem x) j y) :=
        (nsmul_eq_mod_nsmul (PadicInt.toZModPow (i.unop + 1) a).val
          (F.componentStalk_pow_nsmul x j.unop
            (limit.π (F.componentStalkSystem x) j y))).symm

/-- Components of padic scalar multiplication on a stalk are residue nsmul of the projections. -/
theorem stalkSMulπ_app (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) (n : ℕᵒᵖ) :
    (F.stalkSMulπ x a).app n =
      (PadicInt.toZModPow (n.unop + 1) a).val • limit.π (F.componentStalkSystem x) n := rfl

/-- The cone presenting scalar multiplication by a `ℤ_[ℓ]`-integer on a geometric stalk. -/
def stalkSMulCone (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) :
    Cone (F.componentStalkSystem x) where
  pt := F.stalk x
  π := F.stalkSMulπ x a

/-- The padic scalar-multiplication cone has apex the stalk and legs `stalkSMulπ`. -/
theorem stalkSMulCone_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) :
    F.stalkSMulCone x a =
      { pt := F.stalk x, π := F.stalkSMulπ x a } := rfl

/-- The endomorphism of a geometric stalk given by scalar multiplication by a
`ℤ_[ℓ]`-integer. -/
def stalkSMulHom (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) :
    F.stalk x ⟶ F.stalk x :=
  limit.lift (F.componentStalkSystem x) (F.stalkSMulCone x a)

/-- Unfolding of padic scalar multiplication on a geometric stalk as a limit lift. -/
theorem stalkSMulHom_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (a : ℤ_[ℓ]) :
    F.stalkSMulHom x a =
      limit.lift (F.componentStalkSystem x) (F.stalkSMulCone x a) := rfl

/-- Scalar multiplication is computed at each finite level by its residue. -/
theorem stalkSMulHom_π_apply (F : ZEllSheaf X ℓ) (x : GeometricPoint X)
    (a : ℤ_[ℓ]) (y : F.stalk x) (n : ℕ) :
    F.stalk_π x n (F.stalkSMulHom x a y) =
      (PadicInt.toZModPow (n + 1) a).val • F.stalk_π x n y := by
  change (limit.lift (F.componentStalkSystem x) (F.stalkSMulCone x a) ≫
    limit.π (F.componentStalkSystem x) (op n)) y = _
  rw [limit.lift_π]
  rfl

/-- The `ℤ_[ℓ]`-module structure on a geometric stalk, via compatible residue actions. -/
instance instModuleStalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    Module ℤ_[ℓ] (F.stalk x) where
  smul a y := F.stalkSMulHom x a y
  one_smul y := by
    apply Concrete.limit_ext (F.componentStalkSystem x)
    intro n
    change F.stalk_π x n.unop (F.stalkSMulHom x 1 y) = F.stalk_π x n.unop y
    rw [stalkSMulHom_π_apply, map_one, ZMod.val_one_eq_one_mod,
      ← nsmul_eq_mod_nsmul 1 (F.componentStalk_pow_nsmul x n.unop _), one_nsmul]
  mul_smul a b y := by
    apply Concrete.limit_ext (F.componentStalkSystem x)
    intro n
    change F.stalk_π x n.unop (F.stalkSMulHom x (a * b) y) =
      F.stalk_π x n.unop (F.stalkSMulHom x a (F.stalkSMulHom x b y))
    rw [stalkSMulHom_π_apply, stalkSMulHom_π_apply, stalkSMulHom_π_apply,
      map_mul, ZMod.val_mul, ← mul_nsmul,
      Nat.mul_comm (PadicInt.toZModPow (n.unop + 1) b).val
        (PadicInt.toZModPow (n.unop + 1) a).val]
    exact (nsmul_eq_mod_nsmul _ (F.componentStalk_pow_nsmul x n.unop _)).symm
  smul_zero a := (F.stalkSMulHom x a).hom.map_zero
  smul_add a y z := (F.stalkSMulHom x a).hom.map_add y z
  add_smul a b y := by
    apply Concrete.limit_ext (F.componentStalkSystem x)
    intro n
    change F.stalk_π x n.unop (F.stalkSMulHom x (a + b) y) =
      F.stalk_π x n.unop (F.stalkSMulHom x a y + F.stalkSMulHom x b y)
    rw [(F.stalk_π x n.unop).hom.map_add, stalkSMulHom_π_apply,
      stalkSMulHom_π_apply, stalkSMulHom_π_apply, map_add, ZMod.val_add, ← add_nsmul]
    exact (nsmul_eq_mod_nsmul _ (F.componentStalk_pow_nsmul x n.unop _)).symm
  zero_smul y := by
    apply Concrete.limit_ext (F.componentStalkSystem x)
    intro n
    change F.stalk_π x n.unop (F.stalkSMulHom x 0 y) = F.stalk_π x n.unop 0
    rw [stalkSMulHom_π_apply, map_zero, ZMod.val_zero, zero_nsmul,
      (F.stalk_π x n.unop).hom.map_zero]

/-- The geometric stalk of `F' ⊗ ℚ_[ℓ]` at a geometric point, as
`F'_x̄ ⊗[ℤ_[ℓ]] ℚ_[ℓ]`. -/
def qellStalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) : ModuleCat.{u} ℚ_[ℓ] :=
  (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
    (ModuleCat.of ℤ_[ℓ] (F.stalk x))

/-- Unfolding of `qellStalk` as extension of scalars of the geometric inverse-limit
`ℤ_[ℓ]`-module. -/
theorem qellStalk_eq (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    F.qellStalk x =
      (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
        (ModuleCat.of ℤ_[ℓ] (F.stalk x)) := rfl

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
