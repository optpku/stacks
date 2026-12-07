module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius

/-!
# Geometric compactly supported ℓ-adic cohomology

Inverse limits of compactly supported cohomology on the geometric fibre,
their integral and rational scalar structures, and geometric Frobenius.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

private theorem compactSupportSheafPullback_additive
    {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K]
    [(G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint] :
    (G.sheafPullback AddCommGrpCat.{u} J K).Additive := by
  letI : (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).Additive :=
    ⟨by intro F H f g; rfl⟩
  exact (G.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).left_adjoint_additive

variable {k : Type u} [Field k] [Fintype k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {X : SchemeOverField k} [Scheme.Hom.FiniteType X.hom] [IsNoetherian X.left]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [Etale (Compactification.Of.ι P)]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension G]
variable [HasWeakSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
variable [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable (F : ZEllSheaf X.left ℓ)

/-- Extension by zero of a stage along the interior of a `k`-compactification. -/
def compactificationExtensionByZeroStage (n : ℕ) :
    Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u} :=
  (etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u}).obj (F.stage n)

/-- Unfolding of extension by zero of a stage. -/
theorem compactificationExtensionByZeroStage_eq (n : ℕ) :
    compactificationExtensionByZeroStage P F n =
      (etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u}).obj
        (F.stage n) :=
  rfl

/-- Compactly supported cohomology of a stage on the geometric fibre, as
`H^i(Ȳ_k̄, (j_! F_n)|_{Ȳ_k̄})`. -/
def geometricStageCohomologyCompactSupport (n i : ℕ) : AddCommGrpCat.{u} :=
  geometricEtaleHq P.obj.right (compactificationExtensionByZeroStage P F n) i

/-- Unfolding of stagewise geometric compactly supported cohomology. -/
theorem geometricStageCohomologyCompactSupport_eq (n i : ℕ) :
    geometricStageCohomologyCompactSupport P F n i =
      geometricEtaleHq P.obj.right (compactificationExtensionByZeroStage P F n) i :=
  rfl

/-- Inverse system of geometric compactly supported cohomology of the stages. -/
def geometricCohomologyCompactSupportSystem (i : ℕ) :
    SequentialInverseSystem AddCommGrpCat.{u} where
  obj n := geometricStageCohomologyCompactSupport P F n.unop i
  map f :=
    (Sheaf.functorH
          (FieldExtension.baseChange k (AlgebraicClosure k)
            P.obj.right.hom).smallEtaleTopology i).map
      ((etaleAbelianSheafPullback
            (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)).map
        ((etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u}).map
          (F.system.map f)))
  map_id := by
    intro n
    exact (F.system ⋙ etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u} ⋙
      etaleAbelianSheafPullback
        (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom) ⋙
      Sheaf.functorH
        (FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom).smallEtaleTopology i).map_id n
  map_comp := by
    intro n m r f g
    exact (F.system ⋙ etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u} ⋙
      etaleAbelianSheafPullback
        (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom) ⋙
      Sheaf.functorH
        (FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom).smallEtaleTopology i).map_comp f g

omit [Fintype k] [Scheme.Hom.FiniteType X.hom]
  [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- The geometric cohomology of stage `n` is killed by `ℓ^(n+1)`. -/
theorem geometricStageCohomologyCompactSupport_isKilled (n i : ℕ)
    (y : geometricStageCohomologyCompactSupport P F n i) :
    (ℓ ^ (n + 1)) • y = 0 := by
  letI : (etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u}).Additive :=
    compactSupportSheafPullback_additive _ _ _
  letI : (etaleAbelianSheafPullback
      (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)).Additive :=
    compactSupportSheafPullback_additive _ _ _
  let K := etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u} ⋙
    etaleAbelianSheafPullback
      (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom) ⋙
    Sheaf.functorH
      (FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom).smallEtaleTopology i
  have h := congrArg (fun f ↦ K.map f) (F.isKilled n)
  rw [K.map_nsmul, K.map_id, K.map_zero] at h
  exact congrArg (fun f : K.obj (F.stage n) ⟶ K.obj (F.stage n) ↦ f y) h

/-- Stage `n` of the geometric compactly supported cohomology inverse system is
`H_c^i(X_k̄, F.stage n)`. -/
theorem geometricCohomologyCompactSupportSystem_obj (i n : ℕ) :
    (geometricCohomologyCompactSupportSystem P F i).obj (op n) =
      geometricStageCohomologyCompactSupport P F n i :=
  rfl

/-- Compactly supported ℓ-adic cohomology `H_c^i(X_k̄, F)` as an inverse limit of
geometric stage cohomology. -/
def geometricCohomologyCompactSupport (i : ℕ) : AddCommGrpCat.{u} :=
  limit (geometricCohomologyCompactSupportSystem P F i)

/-- Unfolding of geometric compactly supported cohomology as an inverse limit. -/
theorem geometricCohomologyCompactSupport_eq (i : ℕ) :
    geometricCohomologyCompactSupport P F i =
      limit (geometricCohomologyCompactSupportSystem P F i) :=
  rfl

/-- Scalar-multiplication components by a `ℤ_[ℓ]`-integer on geometric compactly
supported cohomology. -/
def geometricCohomologyCompactSupportSMulπ (i : ℕ) (a : ℤ_[ℓ]) :
    (Functor.const ℕᵒᵖ).obj (geometricCohomologyCompactSupport P F i) ⟶
      geometricCohomologyCompactSupportSystem P F i where
  app n :=
    (PadicInt.toZModPow (n.unop + 1) a).val •
      limit.π (geometricCohomologyCompactSupportSystem P F i) n
  naturality := by
    intro n m f
    change 𝟙 _ ≫ ((PadicInt.toZModPow (m.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) m) =
      ((PadicInt.toZModPow (n.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) n) ≫
          (geometricCohomologyCompactSupportSystem P F i).map f
    rw [Category.id_comp, Preadditive.nsmul_comp, limit.w]
    ext x
    change (PadicInt.toZModPow (m.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) m x =
      (PadicInt.toZModPow (n.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) m x
    have h := congrArg ZMod.val (PadicInt.cast_toZModPow
      (m.unop + 1) (n.unop + 1) (Nat.succ_le_succ (leOfHom f.unop)) a)
    rw [ZMod.cast_eq_val, ZMod.val_natCast] at h
    exact (congrArg (fun r : ℕ ↦
      r • limit.π (geometricCohomologyCompactSupportSystem P F i) m x) h).symm.trans
        (nsmul_eq_mod_nsmul (PadicInt.toZModPow (n.unop + 1) a).val
          (geometricStageCohomologyCompactSupport_isKilled P F m.unop i
            (limit.π (geometricCohomologyCompactSupportSystem P F i) m x))).symm

/-- Unfolding of the scalar-multiplication components on geometric compactly
supported cohomology. -/
theorem geometricCohomologyCompactSupportSMulπ_app (i : ℕ) (a : ℤ_[ℓ]) (n : ℕᵒᵖ) :
    (geometricCohomologyCompactSupportSMulπ P F i a).app n =
      (PadicInt.toZModPow (n.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) n :=
  rfl

/-- The cone presenting scalar multiplication on geometric compactly supported
cohomology. -/
def geometricCohomologyCompactSupportSMulCone (i : ℕ) (a : ℤ_[ℓ]) :
    Cone (geometricCohomologyCompactSupportSystem P F i) where
  pt := geometricCohomologyCompactSupport P F i
  π := geometricCohomologyCompactSupportSMulπ P F i a

/-- Unfolding of the scalar-multiplication cone on geometric compactly supported
cohomology. -/
theorem geometricCohomologyCompactSupportSMulCone_π (i : ℕ) (a : ℤ_[ℓ]) :
    (geometricCohomologyCompactSupportSMulCone P F i a).π =
      geometricCohomologyCompactSupportSMulπ P F i a :=
  rfl

/-- The endomorphism of geometric compactly supported cohomology given by scalar
multiplication by a `ℤ_[ℓ]`-integer. -/
def geometricCohomologyCompactSupportSMulHom (i : ℕ) (a : ℤ_[ℓ]) :
    geometricCohomologyCompactSupport P F i ⟶ geometricCohomologyCompactSupport P F i :=
  limit.lift (geometricCohomologyCompactSupportSystem P F i)
    (geometricCohomologyCompactSupportSMulCone P F i a)

/-- Unfolding of scalar multiplication on geometric compactly supported
cohomology as an inverse-limit lift. -/
theorem geometricCohomologyCompactSupportSMulHom_eq (i : ℕ) (a : ℤ_[ℓ]) :
    geometricCohomologyCompactSupportSMulHom P F i a =
      limit.lift (geometricCohomologyCompactSupportSystem P F i)
        (geometricCohomologyCompactSupportSMulCone P F i a) :=
  rfl

omit [Fintype k] [Scheme.Hom.FiniteType X.hom]
  [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- Scalar multiplication is computed componentwise under each limit projection. -/
@[simp] theorem geometricCohomologyCompactSupportSMulHom_π_apply (i : ℕ) (a : ℤ_[ℓ])
    (n : ℕᵒᵖ) (x : geometricCohomologyCompactSupport P F i) :
    limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i a x) =
      (PadicInt.toZModPow (n.unop + 1) a).val •
        limit.π (geometricCohomologyCompactSupportSystem P F i) n x := by
  exact congrArg (fun f : geometricCohomologyCompactSupport P F i ⟶
      (geometricCohomologyCompactSupportSystem P F i).obj n ↦ f x)
    (limit.lift_π (geometricCohomologyCompactSupportSMulCone P F i a) n)

/-- The `ℤ_[ℓ]`-module structure on geometric compactly supported cohomology. -/
instance instModule_geometricCohomologyCompactSupport (i : ℕ) :
    Module ℤ_[ℓ] (geometricCohomologyCompactSupport P F i) where
  smul a y := geometricCohomologyCompactSupportSMulHom P F i a y
  one_smul := by
    intro x
    apply Concrete.limit_ext (geometricCohomologyCompactSupportSystem P F i)
    intro n
    change limit.π (geometricCohomologyCompactSupportSystem P F i) n
      (geometricCohomologyCompactSupportSMulHom P F i 1 x) = _
    rw [geometricCohomologyCompactSupportSMulHom_π_apply, map_one,
      ZMod.val_one'' (ne_of_gt (one_lt_pow' (Fact.out : ℓ.Prime).one_lt
        (Nat.succ_ne_zero n.unop))), one_nsmul]
  mul_smul := by
    intro a b x
    apply Concrete.limit_ext (geometricCohomologyCompactSupportSystem P F i)
    intro n
    change limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i (a * b) x) =
      limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i a
          (geometricCohomologyCompactSupportSMulHom P F i b x))
    rw [geometricCohomologyCompactSupportSMulHom_π_apply,
      geometricCohomologyCompactSupportSMulHom_π_apply,
      geometricCohomologyCompactSupportSMulHom_π_apply, map_mul, ZMod.val_mul,
      ← mul_nsmul']
    exact (nsmul_eq_mod_nsmul _
      (geometricStageCohomologyCompactSupport_isKilled P F n.unop i
        (limit.π (geometricCohomologyCompactSupportSystem P F i) n x))).symm
  smul_zero := by
    intro a
    exact (geometricCohomologyCompactSupportSMulHom P F i a).hom.map_zero
  smul_add := by
    intro a x y
    exact (geometricCohomologyCompactSupportSMulHom P F i a).hom.map_add x y
  add_smul := by
    intro a b x
    apply Concrete.limit_ext (geometricCohomologyCompactSupportSystem P F i)
    intro n
    change limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i (a + b) x) =
      limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i a x +
          geometricCohomologyCompactSupportSMulHom P F i b x)
    have h := (limit.π (geometricCohomologyCompactSupportSystem P F i) n).hom.map_add
      (geometricCohomologyCompactSupportSMulHom P F i a x)
      (geometricCohomologyCompactSupportSMulHom P F i b x)
    rw [geometricCohomologyCompactSupportSMulHom_π_apply,
      geometricCohomologyCompactSupportSMulHom_π_apply] at h
    apply Eq.trans _ h.symm
    rw [geometricCohomologyCompactSupportSMulHom_π_apply, map_add, ZMod.val_add,
      ← add_nsmul]
    exact (nsmul_eq_mod_nsmul _
      (geometricStageCohomologyCompactSupport_isKilled P F n.unop i
        (limit.π (geometricCohomologyCompactSupportSystem P F i) n x))).symm
  zero_smul := by
    intro x
    apply Concrete.limit_ext (geometricCohomologyCompactSupportSystem P F i)
    intro n
    change limit.π (geometricCohomologyCompactSupportSystem P F i) n
      (geometricCohomologyCompactSupportSMulHom P F i 0 x) = _
    rw [geometricCohomologyCompactSupportSMulHom_π_apply, map_zero, ZMod.val_zero,
      zero_nsmul]
    exact (limit.π (geometricCohomologyCompactSupportSystem P F i) n).hom.map_zero.symm

/-- Geometric compactly supported cohomology as a `ℤ_[ℓ]`-module. -/
def geometricCohomologyCompactSupportModule (i : ℕ) : ModuleCat.{u} ℤ_[ℓ] :=
  ModuleCat.of ℤ_[ℓ] (geometricCohomologyCompactSupport P F i)

/-- Unfolding of module-valued geometric compactly supported cohomology. -/
theorem geometricCohomologyCompactSupportModule_eq (i : ℕ) :
    geometricCohomologyCompactSupportModule P F i =
      ModuleCat.of ℤ_[ℓ] (geometricCohomologyCompactSupport P F i) :=
  rfl

/-- Compactly supported cohomology `H_c^i(X_k̄, F ⊗ ℚ_[ℓ])`, as extension of
scalars from `ℤ_[ℓ]` to `ℚ_[ℓ]`. -/
def geometricCohomologyCompactSupportQEll (i : ℕ) : ModuleCat.{u} ℚ_[ℓ] :=
  (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
    (geometricCohomologyCompactSupportModule P F i)

/-- Unfolding of geometric `ℚ_[ℓ]` compactly supported cohomology as extension of
scalars. -/
theorem geometricCohomologyCompactSupportQEll_eq (i : ℕ) :
    geometricCohomologyCompactSupportQEll P F i =
      (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
        (ModuleCat.of ℤ_[ℓ] (geometricCohomologyCompactSupport P F i)) :=
  rfl

/-- Geometric compactly supported `ℚ_[ℓ]`-cohomology is finite-dimensional. -/
instance instFiniteDimensional_geometricCohomologyCompactSupportQEll (i : ℕ) :
    FiniteDimensional ℚ_[ℓ] (geometricCohomologyCompactSupportQEll P F i) :=
  sorry

/-- Geometric compactly supported `ℚ_[ℓ]`-cohomology is a projective module. -/
instance instProjective_geometricCohomologyCompactSupportQEll (i : ℕ) :
    Module.Projective ℚ_[ℓ] (geometricCohomologyCompactSupportQEll P F i) :=
  inferInstance

omit [Scheme.Hom.FiniteType X.hom]
  [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
private theorem compactSupportPullback_naturality
    (G H : Sheaf (FieldExtension.baseChange k (AlgebraicClosure k)
      P.obj.right.hom).smallEtaleTopology AddCommGrpCat.{u}) (f : G ⟶ H) (i : ℕ) :
    (Sheaf.functorH _ i).map f ≫
        etaleHq_pullback (FieldExtension.Galois.map k (AlgebraicClosure k)
          P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹) H i =
      etaleHq_pullback (FieldExtension.Galois.map k (AlgebraicClosure k)
          P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹) G i ≫
        (Sheaf.functorH _ i).map ((etaleAbelianSheafPullback
          (FieldExtension.Galois.map k (AlgebraicClosure k)
            P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹)).map f) := by
  let p := FieldExtension.Galois.map k (AlgebraicClosure k)
    P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹
  let A := etaleAbelianSheafPullback p
  let c := constantSheaf_sheafPullback_hom p (AddCommGrpCat.of (ULift.{u} ℤ))
  ext x
  change (Abelian.Ext.mk₀ (inv c)).comp
      ((x.comp (Abelian.Ext.mk₀ f) (add_zero i)).mapExactFunctor A) (zero_add i) =
    ((Abelian.Ext.mk₀ (inv c)).comp (x.mapExactFunctor A) (zero_add i)).comp
      (Abelian.Ext.mk₀ (A.map f)) (add_zero i)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  exact (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (inv c))
    (x.mapExactFunctor A) (Abelian.Ext.mk₀ (A.map f))
    (zero_add i) (add_zero i) (by omega)).symm

omit [Scheme.Hom.FiniteType X.hom]
  [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
private theorem compactSupportGalois_naturality
    (G H : Sheaf P.obj.right.left.smallEtaleTopology AddCommGrpCat.{u})
    (f : G ⟶ H) (i : ℕ) :
    (Sheaf.functorH _ i).map ((etaleAbelianSheafPullback
        (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)).map f) ≫
      galoisEtaleHq P.obj.right H i (FiniteField.arithmeticFrobenius k)⁻¹ =
    galoisEtaleHq P.obj.right G i (FiniteField.arithmeticFrobenius k)⁻¹ ≫
      (Sheaf.functorH _ i).map ((etaleAbelianSheafPullback
        (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)).map f) := by
  let B := etaleAbelianSheafPullback
    (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)
  let A := etaleAbelianSheafPullback (FieldExtension.Galois.map k (AlgebraicClosure k)
    P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹)
  let η : B ⋙ A ≅ B :=
    etaleAbelianSheafPullback_comp
      (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)
      (FieldExtension.Galois.map k (AlgebraicClosure k)
        P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹) ≪≫
      eqToIso (congrArg (fun r ↦ etaleAbelianSheafPullback r)
        (FieldExtension.Galois.map_toSource k (AlgebraicClosure k)
          P.obj.right.hom (FiniteField.arithmeticFrobenius k)⁻¹))
  have hη : A.map (B.map f) ≫ (galoisSheafPastingIso P.obj.right H
        (FiniteField.arithmeticFrobenius k)⁻¹).hom =
      (galoisSheafPastingIso P.obj.right G
        (FiniteField.arithmeticFrobenius k)⁻¹).hom ≫ B.map f :=
    η.hom.naturality f
  dsimp only [galoisEtaleHq]
  rw [← Category.assoc, compactSupportPullback_naturality P _ _ _ i,
    Category.assoc, ← CategoryTheory.Functor.map_comp, hη,
    CategoryTheory.Functor.map_comp, ← Category.assoc]

/-- The cone presenting geometric Frobenius on the inverse system of geometric
compactly supported cohomology, as Galois action of `frob_k⁻¹`. -/
def geometricFrobenius_cohomologyCompactSupportCone (i : ℕ) :
    Cone (geometricCohomologyCompactSupportSystem P F i) where
  pt := geometricCohomologyCompactSupport P F i
  π :=
    { app := fun n ↦
        limit.π (geometricCohomologyCompactSupportSystem P F i) n ≫
          galoisEtaleHq P.obj.right
            (compactificationExtensionByZeroStage P F n.unop) i
            (FiniteField.arithmeticFrobenius k)⁻¹
      naturality := by
        intro n m f
        have h :
            (geometricCohomologyCompactSupportSystem P F i).map f ≫
                galoisEtaleHq P.obj.right
                  (compactificationExtensionByZeroStage P F m.unop) i
                  (FiniteField.arithmeticFrobenius k)⁻¹ =
              galoisEtaleHq P.obj.right
                  (compactificationExtensionByZeroStage P F n.unop) i
                  (FiniteField.arithmeticFrobenius k)⁻¹ ≫
                (geometricCohomologyCompactSupportSystem P F i).map f :=
          compactSupportGalois_naturality P _ _
            ((etaleExtensionByZero (Compactification.Of.ι P) AddCommGrpCat.{u}).map
              (F.system.map f)) i
        let S := geometricCohomologyCompactSupportSystem P F i
        let gn := galoisEtaleHq P.obj.right
          (compactificationExtensionByZeroStage P F n.unop) i
          (FiniteField.arithmeticFrobenius k)⁻¹
        let gm := galoisEtaleHq P.obj.right
          (compactificationExtensionByZeroStage P F m.unop) i
          (FiniteField.arithmeticFrobenius k)⁻¹
        change 𝟙 _ ≫ _ = _
        rw [Category.id_comp]
        change limit.π S m ≫ gm = (limit.π S n ≫ gn) ≫ S.map f
        calc
          _ = (limit.π S n ≫ S.map f) ≫ gm :=
            congrArg (fun t : limit S ⟶ S.obj m ↦ t ≫ gm) (limit.w S f).symm
          _ = limit.π S n ≫ (S.map f ≫ gm) := Category.assoc _ _ _
          _ = limit.π S n ≫ (gn ≫ S.map f) :=
            congrArg (fun t : S.obj n ⟶ S.obj m ↦ limit.π S n ≫ t) h
          _ = _ := (Category.assoc _ _ _).symm }

/-- The cone projection of geometric Frobenius is inverse-limit projection
followed by Galois action of `frob_k⁻¹`. -/
theorem geometricFrobenius_cohomologyCompactSupportCone_π_app (i : ℕ) (n : ℕᵒᵖ) :
    (geometricFrobenius_cohomologyCompactSupportCone P F i).π.app n =
      limit.π (geometricCohomologyCompactSupportSystem P F i) n ≫
        galoisEtaleHq P.obj.right
          (compactificationExtensionByZeroStage P F n.unop) i
          (FiniteField.arithmeticFrobenius k)⁻¹ :=
  rfl

/-- Geometric Frobenius on geometric compactly supported `ℤ_[ℓ]`-cohomology, as
the inverse-limit of the Galois action of `frob_k⁻¹`. -/
def geometricFrobenius_cohomologyCompactSupportZEllHom (i : ℕ) :
    geometricCohomologyCompactSupport P F i ⟶ geometricCohomologyCompactSupport P F i :=
  limit.lift (geometricCohomologyCompactSupportSystem P F i)
    (geometricFrobenius_cohomologyCompactSupportCone P F i)

/-- Unfolding of geometric Frobenius on `ℤ_[ℓ]`-cohomology as an inverse-limit
lift. -/
theorem geometricFrobenius_cohomologyCompactSupportZEllHom_eq (i : ℕ) :
    geometricFrobenius_cohomologyCompactSupportZEllHom P F i =
      limit.lift (geometricCohomologyCompactSupportSystem P F i)
        (geometricFrobenius_cohomologyCompactSupportCone P F i) :=
  rfl

/-- Geometric Frobenius as a `ℤ_[ℓ]`-linear endomorphism of `H_c^i(X_k̄, F)`. -/
def geometricFrobenius_cohomologyCompactSupportZEll (i : ℕ) :
    Module.End ℤ_[ℓ] (geometricCohomologyCompactSupport P F i) where
  toFun := geometricFrobenius_cohomologyCompactSupportZEllHom P F i
  map_add' := by
    intro x y
    exact (geometricFrobenius_cohomologyCompactSupportZEllHom P F i).hom.map_add x y
  map_smul' := by
    intro a x
    apply Concrete.limit_ext (geometricCohomologyCompactSupportSystem P F i)
    intro n
    change limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricFrobenius_cohomologyCompactSupportZEllHom P F i
          (geometricCohomologyCompactSupportSMulHom P F i a x)) =
      limit.π (geometricCohomologyCompactSupportSystem P F i) n
        (geometricCohomologyCompactSupportSMulHom P F i a
          (geometricFrobenius_cohomologyCompactSupportZEllHom P F i x))
    have hπ (y : geometricCohomologyCompactSupport P F i) :
        limit.π (geometricCohomologyCompactSupportSystem P F i) n
            (geometricFrobenius_cohomologyCompactSupportZEllHom P F i y) =
          galoisEtaleHq P.obj.right (compactificationExtensionByZeroStage P F n.unop) i
            (FiniteField.arithmeticFrobenius k)⁻¹
            (limit.π (geometricCohomologyCompactSupportSystem P F i) n y) := by
      exact congrArg (fun f : geometricCohomologyCompactSupport P F i ⟶
          (geometricCohomologyCompactSupportSystem P F i).obj n ↦ f y)
        (limit.lift_π (geometricFrobenius_cohomologyCompactSupportCone P F i) n)
    rw [hπ, geometricCohomologyCompactSupportSMulHom_π_apply,
      geometricCohomologyCompactSupportSMulHom_π_apply, hπ]
    exact (galoisEtaleHq P.obj.right
      (compactificationExtensionByZeroStage P F n.unop) i
      (FiniteField.arithmeticFrobenius k)⁻¹).hom.map_nsmul _ _

/-- Geometric Frobenius on `H_c^i(X_k̄, F)` applies as the inverse-limit Galois
action of `frob_k⁻¹`. -/
theorem geometricFrobenius_cohomologyCompactSupportZEll_apply (i : ℕ)
    (x : geometricCohomologyCompactSupport P F i) :
    geometricFrobenius_cohomologyCompactSupportZEll P F i x =
      geometricFrobenius_cohomologyCompactSupportZEllHom P F i x :=
  rfl

/-- Geometric Frobenius `π_X^*` on `H_c^i(X_k̄, F ⊗ ℚ_[ℓ])`, as extension of
scalars of the inverse-limit Galois action of `frob_k⁻¹`. -/
def geometricFrobenius_cohomologyCompactSupportQEll (i : ℕ) :
    Module.End ℚ_[ℓ] (geometricCohomologyCompactSupportQEll P F i) :=
  ModuleCat.Hom.hom
    ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
      (ModuleCat.ofHom (geometricFrobenius_cohomologyCompactSupportZEll P F i)))

/-- Unfolding of `π_X^*` as extension of scalars of the `ℤ_[ℓ]`-linear inverse-limit
Galois action. -/
theorem geometricFrobenius_cohomologyCompactSupportQEll_spec (i : ℕ) :
    geometricFrobenius_cohomologyCompactSupportQEll P F i =
      ModuleCat.Hom.hom
        ((ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
          (ModuleCat.ofHom (geometricFrobenius_cohomologyCompactSupportZEll P F i))) :=
  rfl

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
