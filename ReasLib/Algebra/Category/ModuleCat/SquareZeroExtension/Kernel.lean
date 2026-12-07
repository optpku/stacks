module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.RingHom.SquareZero.Solution
public import ReasLib.LinearAlgebra.TensorProduct.Surjective
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel of a square-zero ring homomorphism as a module over the target

The kernel of a square-zero surjection `f : R' →+* R` is canonically an `R`-module, since
`I^2 = ⊥` makes `I` an `(R' ⧸ I)`-module and `R' ⧸ I ≃+* R`.  Base change along `R' →+* S'`
produces the comparison `I ⊗[R] S ⟶ J` with `S = S' ⊗[R'] R` and `J = ker(S' → S)`.
-/

@[expose] public section

open TensorProduct CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped ChangeOfRings

noncomputable section

universe u

namespace ModuleCat.SquareZeroExtension

variable {R' R : Type u} [CommRing R'] [CommRing R]

/-- Scalar extension of a free module preserves its specified basis, without a
finiteness hypothesis. Both directions are the explicit tensor/Finsupp comparison. -/
def freeBaseChangeIso (σ : R' →+* R) (ι : Type u) :
    (ModuleCat.extendScalars σ).obj (ModuleCat.of R' (ι →₀ R')) ≅
      ModuleCat.of R (ι →₀ R) := by
  classical
  letI := σ.toAlgebra
  exact (TensorProduct.finsuppScalarRight R' R R ι).toModuleIso

/-- On a pure tensor the free base-change comparison applies the ring map to
each coefficient and multiplies by the scalar in the new ring. -/
theorem freeBaseChangeIso_tmul (σ : R' →+* R) (ι : Type u)
    (s : R) (x : ι →₀ R') (i : ι) :
    (freeBaseChangeIso σ ι).hom.hom (s ⊗ₜ[R', σ] x) i = σ (x i) * s := by
  classical
  letI := σ.toAlgebra
  exact TensorProduct.finsuppScalarRight_apply_tmul_apply s x i

/-- The inverse sends a basis vector to its indicated elementary tensor. -/
theorem freeBaseChangeIso_inv_single (σ : R' →+* R) (ι : Type u)
    (i : ι) (s : R) :
    (freeBaseChangeIso σ ι).inv.hom (Finsupp.single i s) =
      s ⊗ₜ[R', σ] Finsupp.single i 1 := by
  classical
  letI := σ.toAlgebra
  exact TensorProduct.finsuppScalarRight_symm_apply_single i s

/-- A free-module matrix after scalar extension, in the same specified bases. -/
def freeBaseChangeMap (σ : R' →+* R) {ι κ : Type u}
    (φ : ModuleCat.of R' (ι →₀ R') ⟶ ModuleCat.of R' (κ →₀ R')) :
    ModuleCat.of R (ι →₀ R) ⟶ ModuleCat.of R (κ →₀ R) :=
  (freeBaseChangeIso σ ι).inv ≫ (ModuleCat.extendScalars σ).map φ ≫
    (freeBaseChangeIso σ κ).hom

set_option backward.isDefEq.respectTransparency false in
/-- The matrix entries after scalar extension are exactly their images under `σ`. -/
theorem freeBaseChangeMap_single (σ : R' →+* R) {ι κ : Type u}
    (φ : ModuleCat.of R' (ι →₀ R') ⟶ ModuleCat.of R' (κ →₀ R')) (i : ι) (j : κ) :
    (freeBaseChangeMap σ φ).hom (Finsupp.single i 1) j =
      σ (φ.hom (Finsupp.single i 1) j) := by
  dsimp only [freeBaseChangeMap, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [freeBaseChangeIso_inv_single]
  change (freeBaseChangeIso σ κ).hom.hom
    ((1 : R) ⊗ₜ[R', σ] φ.hom (Finsupp.single i 1)) j = _
  rw [freeBaseChangeIso_tmul, mul_one]

/-- Matrix base change respects composition, including for infinitely generated free modules. -/
theorem freeBaseChangeMap_comp (σ : R' →+* R) {ι κ ν : Type u}
    (φ : ModuleCat.of R' (ι →₀ R') ⟶ ModuleCat.of R' (κ →₀ R'))
    (ψ : ModuleCat.of R' (κ →₀ R') ⟶ ModuleCat.of R' (ν →₀ R')) :
    freeBaseChangeMap σ (φ ≫ ψ) = freeBaseChangeMap σ φ ≫ freeBaseChangeMap σ ψ := by
  simp [freeBaseChangeMap, CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]

/-- Matrix base change sends zero to zero. -/
theorem freeBaseChangeMap_zero (σ : R' →+* R) (ι κ : Type u) :
    freeBaseChangeMap σ (0 : ModuleCat.of R' (ι →₀ R') ⟶
      ModuleCat.of R' (κ →₀ R')) = 0 := by
  simp [freeBaseChangeMap]

/-- The displayed free-module bases give a genuine natural scalar-extension comparison. -/
theorem freeBaseChangeIso_naturality (σ : R' →+* R) {ι κ : Type u}
    (φ : ModuleCat.of R' (ι →₀ R') ⟶ ModuleCat.of R' (κ →₀ R')) :
    (ModuleCat.extendScalars σ).map φ ≫ (freeBaseChangeIso σ κ).hom =
      (freeBaseChangeIso σ ι).hom ≫ freeBaseChangeMap σ φ := by
  simp [freeBaseChangeMap, CategoryTheory.Category.assoc]

/-- Compatibility name for the intrinsic square-zero annihilation theorem. -/
theorem isTorsionBySet_ker (f : R' →+* R) [f.IsSquareZeroExtension] :
    Module.IsTorsionBySet R' (RingHom.ker f) (RingHom.ker f) :=
  RingHom.SquareZeroExtension.isTorsionBySet_ker f

/-- Compatibility name for the quotient action owned by the algebraic kernel API. -/
abbrev instModuleKerQuot (f : R' →+* R) [f.IsSquareZeroExtension] :
    Module (R' ⧸ RingHom.ker f) (RingHom.ker f) :=
  RingHom.SquareZeroExtension.instModuleKerQuot f

/-- Compatibility name for the target action owned by the algebraic kernel API. -/
abbrev instModuleKer (f : R' →+* R) [f.IsSquareZeroExtension] :
    Module R (RingHom.ker f) :=
  RingHom.SquareZeroExtension.instModuleKer f

/-- The kernel of a square-zero extension, as an object of `ModuleCat R`. -/
def kernelModule (f : R' →+* R) [f.IsSquareZeroExtension] : ModuleCat.{u} R :=
  ModuleCat.of R (RingHom.ker f)


/-- Scalar multiplication on `kernelModule f` is the transported `R`-action on `ker f`. -/
theorem smul_kernelModule (f : R' →+* R) [f.IsSquareZeroExtension]
    (r : R) (x : RingHom.ker f) :
    r • x =
      (RingHom.quotientKerEquivOfSurjective
          (RingHom.IsSquareZeroExtension.surjective (f := f))).symm r • x :=
  RingHom.SquareZeroExtension.smul_ker_eq_quotient f r x

/-- Multiplication by the image of a source scalar is the original source action.
Thus the target action can be computed using any lift, independently of the lift. -/
theorem smul_kernelModule_image (f : R' →+* R) [f.IsSquareZeroExtension]
    (r : R') (x : RingHom.ker f) :
    f r • x = r • x :=
  RingHom.SquareZeroExtension.smul_ker_image f r x


variable {S' : Type u} [CommRing S']

/-- The base-changed target `S' ⊗[R'] R` of a square-zero extension along `R' →+* S'`. -/
abbrev tensorCodomain (f : R' →+* R) (g : R' →+* S') : Type u :=
  @TensorProduct R' _ S' R _ _ g.toAlgebra.toModule f.toAlgebra.toModule

/-- The commutative ring structure on `S' ⊗[R'] R`. -/
instance instCommRing_tensorCodomain (f : R' →+* R) (g : R' →+* S') :
    CommRing (tensorCodomain f g) :=
  @Algebra.TensorProduct.instCommRing R' S' R _ _ g.toAlgebra _ f.toAlgebra

/-- The canonical ring map `S' →+* S' ⊗[R'] R`. -/
def tensorCodomainRingHom (f : R' →+* R) (g : R' →+* S') :
    S' →+* tensorCodomain f g :=
  @Algebra.TensorProduct.includeLeftRingHom R' S' R _ _ g.toAlgebra _ f.toAlgebra

/-- The canonical ring map `R →+* S' ⊗[R'] R`. -/
def tensorCodomainIncludeRight (f : R' →+* R) (g : R' →+* S') :
    R →+* tensorCodomain f g :=
  @AlgHom.toRingHom R' R (tensorCodomain f g) _ _ _
    f.toAlgebra
    (@Algebra.TensorProduct.instAlgebra R' S' R _ _ g.toAlgebra _ f.toAlgebra)
    (@Algebra.TensorProduct.includeRight R' S' R _ _ g.toAlgebra _ f.toAlgebra)

/-- The `R`-algebra structure on `S' ⊗[R'] R` via the right tensor factor. -/
instance instAlgebra_tensorCodomain (f : R' →+* R) (g : R' →+* S') :
    Algebra R (tensorCodomain f g) :=
  (tensorCodomainIncludeRight f g).toAlgebra

/-- The two maps from the original source into the tensor pushout agree. -/
theorem tensorCodomain_commutes (f : R' →+* R) (g : R' →+* S') (r : R') :
    tensorCodomainRingHom f g (g r) = tensorCodomainIncludeRight f g (f r) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  exact congrArg (fun h : R' →+* tensorCodomain f g ↦ h r)
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R') (A := S') (B := R))

/-- The kernel after tensor base change is the extended original kernel `IS'`.
No flatness assumption on `g` is needed. -/
theorem ker_tensorCodomainRingHom (f : R' →+* R) (g : R' →+* S')
    (hf : Function.Surjective f) :
    RingHom.ker (tensorCodomainRingHom f g) = (RingHom.ker f).map g := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  have hker := LinearMap.ker_tensorProductMk_of_surjective
    (R := R') (K := R) (M := S') hf
  rw [Ideal.smul_top_eq_map] at hker
  ext x
  change x ⊗ₜ[R'] (1 : R) = 0 ↔ x ∈ (RingHom.ker f).map g
  have hx : x ⊗ₜ[R'] (1 : R) = 0 ↔ (1 : R) ⊗ₜ[R'] x = 0 := by
    constructor
    · intro h
      simpa using congrArg (TensorProduct.comm R' S' R) h
    · intro h
      simpa using congrArg (TensorProduct.comm R' R S') h
  rw [hx]
  change x ∈ LinearMap.ker (TensorProduct.mk R' R S' (1 : R)) ↔ _
  rw [hker]
  rfl

/-- Base change of a square-zero extension along `R' →+* S'` remains square-zero. -/
instance instIsSquareZero_tensor (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') :
    (tensorCodomainRingHom f g).IsSquareZeroExtension where
  surjective := by
    letI := f.toAlgebra
    letI := g.toAlgebra
    exact Algebra.TensorProduct.includeLeft_surjective R' S'
      (RingHom.IsSquareZeroExtension.surjective (f := f))
  ker_sq_eq_bot := by
    rw [ker_tensorCodomainRingHom f g (RingHom.IsSquareZeroExtension.surjective (f := f)),
      ← Ideal.map_pow,
      RingHom.IsSquareZeroExtension.ker_sq_eq_bot (f := f), Ideal.map_bot]

/-- Restriction of scalars of the base-changed kernel along `R → S`. -/
noncomputable instance instModuleKer_restrict (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') :
    Module R (RingHom.ker (tensorCodomainRingHom f g)) :=
  Module.compHom (RingHom.ker (tensorCodomainRingHom f g))
    (tensorCodomainIncludeRight f g)

/-- The `R`-action on the base-changed kernel is compatible with the `S`-action. -/
instance instIsScalarTower_ker (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') :
    IsScalarTower R (tensorCodomain f g)
      (RingHom.ker (tensorCodomainRingHom f g)) where
  smul_assoc r s x := by
    change (tensorCodomainIncludeRight f g r * s) • x =
      tensorCodomainIncludeRight f g r • (s • x)
    exact mul_smul _ _ _

/-- The image of `i : ker f` in `S'` lies in the kernel of `S' → S' ⊗[R'] R`. -/
theorem mem_ker_tensorCodomainRingHom (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (i : RingHom.ker f) :
    tensorCodomainRingHom f g (g i.val) = 0 := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  have h := congrArg (fun h : R' →+* tensorCodomain f g ↦ h i.val)
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R') (A := S') (B := R))
  change tensorCodomainRingHom f g (g i.val) =
    tensorCodomainIncludeRight f g (f i.val) at h
  rw [show f i.val = 0 from i.property, map_zero] at h
  exact h

/-- The canonical `R`-linear map sending `i : ker f` to its image in
`ker(S' → S' ⊗[R'] R)`. -/
def kernelToBaseChange (f : R' →+* R) [f.IsSquareZeroExtension] (g : R' →+* S') :
    RingHom.ker f →ₗ[R] RingHom.ker (tensorCodomainRingHom f g) :=
  { RingHom.SquareZeroExtension.kernelLinearMap g (tensorCodomainIncludeRight f g)
      (by ext r; exact tensorCodomain_commutes f g r) with }


/-- The comparison morphism `S ⊗[R] I ⟶ J` in `ModuleCat S`, where `S = S' ⊗[R'] R`
and `J = ker(S' → S)`. -/
def kernelBaseChange (f : R' →+* R) [f.IsSquareZeroExtension] (g : R' →+* S') :
    ModuleCat.of (tensorCodomain f g)
        (tensorCodomain f g ⊗[R] RingHom.ker f) ⟶
      kernelModule (tensorCodomainRingHom f g) :=
  ModuleCat.ofHom
    (LinearMap.liftBaseChange (tensorCodomain f g) (kernelToBaseChange f g))

/-- `kernelBaseChange` on elementary tensors is the `S`-action on the image of `i`. -/
theorem kernelBaseChange_tmul (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (s : tensorCodomain f g) (i : RingHom.ker f) :
    (kernelBaseChange f g).hom (s ⊗ₜ[R] i) =
      s • kernelToBaseChange f g i := rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a flat source base change, the specified kernel comparison is invertible.
The proof tensors the inclusion `I → R'`, uses flatness for injectivity, and
identifies its image with the extended ideal `IS'`. -/
theorem kernelBaseChange_isIso_of_flat (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (hg : g.Flat) : IsIso (kernelBaseChange f g) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI : Module.Flat R' S' := hg
  let S := tensorCodomain f g
  let I := RingHom.ker f
  letI : IsScalarTower R' R I :=
    IsScalarTower.of_algebraMap_smul (fun r i ↦ smul_kernelModule_image f r i)
  letI : IsScalarTower R' R S := IsScalarTower.of_algebraMap_smul (fun r s ↦ by
    change tensorCodomainIncludeRight f g (f r) * s = r • s
    rw [← tensorCodomain_commutes]
    change (algebraMap R' S r) * s = r • s
    exact (Algebra.smul_def r s).symm)
  let q : S' ⊗[R'] I →ₗ[R'] S ⊗[R] I := TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun i ↦ tensorCodomainRingHom f g s ⊗ₜ[R] i
          map_add' := fun i j ↦ TensorProduct.tmul_add _ _ _
          map_smul' := by
            intro r i
            rw [← smul_kernelModule_image f r i, TensorProduct.tmul_smul]
            exact IsScalarTower.algebraMap_smul (R := R') (A := R) r _ }
      map_add' := by
        intro s t
        ext i
        change tensorCodomainRingHom f g (s + t) ⊗ₜ[R] i =
          tensorCodomainRingHom f g s ⊗ₜ[R] i + tensorCodomainRingHom f g t ⊗ₜ[R] i
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := by
        intro r s
        ext i
        change tensorCodomainRingHom f g (g r * s) ⊗ₜ[R] i =
          r • (tensorCodomainRingHom f g s ⊗ₜ[R] i)
        rw [map_mul, tensorCodomain_commutes]
        change f r • (tensorCodomainRingHom f g s ⊗ₜ[R] i) = _
        exact IsScalarTower.algebraMap_smul (R := R') (A := R) r _ }
  have hq : Function.Surjective q := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero q⟩
    | tmul s i =>
        obtain ⟨s', hs'⟩ := RingHom.IsSquareZeroExtension.surjective
          (f := tensorCodomainRingHom f g) s
        exact ⟨s' ⊗ₜ[R'] i, by change _ ⊗ₜ[R] i = _; rw [hs']⟩
    | add x y hx hy =>
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x' + y', map_add q _ _⟩
  let m : S' ⊗[R'] I →ₗ[S'] S' :=
    (AlgebraTensorModule.rid R' S' S').toLinearMap.comp
      ((RingHom.ker f).subtype.baseChange S')
  have hm : Function.Injective m :=
    (AlgebraTensorModule.rid R' S' S').injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap
        (RingHom.ker f).subtype Subtype.val_injective)
  have heq (x : S' ⊗[R'] I) : ((kernelBaseChange f g).hom (q x)).val = m x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul s i =>
        change ((tensorCodomainRingHom f g s) • kernelToBaseChange f g i).val = _
        rw [smul_kernelModule_image]
        change s * g i.val = g i.val * s
        exact mul_comm _ _
    | add x y hx hy =>
        simp only [map_add]
        change _ + _ = _ + _
        exact congrArg₂ (· + ·) hx hy
  have hinj : Function.Injective (kernelBaseChange f g).hom := by
    intro x y h
    obtain ⟨x', rfl⟩ := hq x
    obtain ⟨y', rfl⟩ := hq y
    exact congrArg q (hm (by rw [← heq, ← heq, h]))
  have hsurj : Function.Surjective (kernelBaseChange f g).hom := by
    intro j
    have hj : j.val ∈ (RingHom.ker f).map g := by
      rw [← ker_tensorCodomainRingHom f g
        (RingHom.IsSquareZeroExtension.surjective (f := f))]
      exact j.property
    have hr : (RingHom.ker f).map g ≤ LinearMap.range m := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨1 ⊗ₜ[R'] (⟨i, hi⟩ : I), by change g i * 1 = g i; exact mul_one _⟩
    obtain ⟨x, hx⟩ := hr hj
    exact ⟨q x, Subtype.ext ((heq x).trans hx)⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

/-- The ordinary scalar-extension/tensor comparison followed by the canonical
kernel map. Neither the module nor the kernel is required to be flat. -/
def kernelTensorBaseChange (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj (M ⊗ kernelModule f) ⟶
      (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M ⊗
        kernelModule (tensorCodomainRingHom f g) :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars (tensorCodomainIncludeRight f g))
    M (kernelModule f)).inv ≫
      ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M ◁
        kernelBaseChange f g)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary comparison sends `s ⊗ (m ⊗ i)` to `(s ⊗ m) ⊗ g(i)`.
This formula also specifies it for modules of arbitrary rank. -/
theorem kernelTensorBaseChange_tmul (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (M : ModuleCat.{u} R)
    (s : tensorCodomain f g) (m : M) (i : RingHom.ker f) :
    (kernelTensorBaseChange f g M).hom (s ⊗ₜ[R] (m ⊗ₜ[R] i)) =
      (s ⊗ₜ[R] m) ⊗ₜ[tensorCodomain f g] kernelToBaseChange f g i := by
  letI := (tensorCodomainIncludeRight f g).toAlgebra
  change (_root_.TensorProduct.map (LinearMap.id) (kernelBaseChange f g).hom)
    (AlgebraTensorModule.distribBaseChange R (tensorCodomain f g) M
      (RingHom.ker f) (s ⊗ₜ[R] (m ⊗ₜ[R] i))) = _
  rw [AlgebraTensorModule.distribBaseChange_tmul, _root_.TensorProduct.map_tmul,
    kernelBaseChange_tmul, one_smul]
  rfl

/-- The ordinary kernel tensor comparison is natural in the left module. -/
theorem kernelTensorBaseChange_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') {M N : ModuleCat.{u} R} (α : M ⟶ N) :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map (α ▷ kernelModule f) ≫
        kernelTensorBaseChange f g N =
      kernelTensorBaseChange f g M ≫
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map α ▷
          kernelModule (tensorCodomainRingHom f g)) := by
  letI := (tensorCodomainIncludeRight f g).toAlgebra
  apply ((ModuleCat.extendRestrictScalarsAdj
    (tensorCodomainIncludeRight f g)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m i
  change (kernelTensorBaseChange f g N).hom
      ((1 : tensorCodomain f g) ⊗ₜ[R] (α.hom m ⊗ₜ[R] i)) =
    ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map α ▷
      kernelModule (tensorCodomainRingHom f g)).hom
      ((kernelTensorBaseChange f g M).hom
        ((1 : tensorCodomain f g) ⊗ₜ[R] (m ⊗ₜ[R] i)))
  rw [kernelTensorBaseChange_tmul, kernelTensorBaseChange_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal tensor comparison is invertible under source flatness alone. -/
theorem kernelTensorBaseChange_isIso_of_flat (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (hg : g.Flat) (M : ModuleCat.{u} R) :
    IsIso (kernelTensorBaseChange f g M) := by
  letI := kernelBaseChange_isIso_of_flat f g hg
  dsimp only [kernelTensorBaseChange]
  infer_instance

/-- Source flatness makes the ordinary kernel tensor comparison injective. -/
theorem kernelTensorBaseChange_injective_of_flat (f : R' →+* R)
    [f.IsSquareZeroExtension] (g : R' →+* S') (hg : g.Flat) (M : ModuleCat.{u} R) :
    Function.Injective (kernelTensorBaseChange f g M).hom := by
  letI := kernelTensorBaseChange_isIso_of_flat f g hg M
  exact ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1

/-- A flat source base change permits cancellation of the specified comparison. -/
theorem kernelTensorBaseChange_eq_zero_iff_of_flat (f : R' →+* R)
    [f.IsSquareZeroExtension] (g : R' →+* S') (hg : g.Flat) (M : ModuleCat.{u} R)
    (x : (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj
      (M ⊗ kernelModule f)) :
    (kernelTensorBaseChange f g M).hom x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact kernelTensorBaseChange_injective_of_flat f g hg M (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _


/-- Postcomposition with the canonical comparison detects zero under source flatness. -/
theorem comp_kernelTensorBaseChange_eq_zero_iff_of_flat (f : R' →+* R)
    [f.IsSquareZeroExtension] (g : R' →+* S') (hg : g.Flat) (M : ModuleCat.{u} R)
    {X : ModuleCat.{u} (tensorCodomain f g)}
    (α : X ⟶ (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj
      (M ⊗ kernelModule f)) :
    α ≫ kernelTensorBaseChange f g M = 0 ↔ α = 0 := by
  letI := kernelTensorBaseChange_isIso_of_flat f g hg M
  constructor
  · intro h
    apply (cancel_mono (kernelTensorBaseChange f g M)).1
    simpa using h
  · rintro rfl
    simp

end ModuleCat.SquareZeroExtension
