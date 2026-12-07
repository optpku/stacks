module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing
import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

/-- The canonical map from a base-changed finite model `B ⊗[R] C'` to its open
subalgebra `C`. -/
def Algebra.RelativeDual.baseChangeHom
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C] :
    (B ⊗[R] C') →ₐ[B] C :=
  Algebra.TensorProduct.lift (Algebra.ofId B C)
    (IsScalarTower.toAlgHom R C' C) (fun _ _ ↦ mul_comm _ _)

/-- The canonical algebra structure on `C` over the base-changed finite model
`B ⊗[R] C'`. -/
scoped instance Algebra.RelativeDual.baseChangeAlgebra
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C] :
    Algebra (B ⊗[R] C') C :=
  (Algebra.RelativeDual.baseChangeHom R B C' C).toAlgebra

open scoped Algebra.RelativeDual

/-- The canonical base-change algebra structure is compatible with the map
`B → C`. -/
scoped instance Algebra.RelativeDual.baseChangeIsScalarTower
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C] :
    IsScalarTower B (B ⊗[R] C') C := by
  apply IsScalarTower.of_algebraMap_eq
  intro b
  change algebraMap B C b = baseChangeHom R B C' C (algebraMap B (B ⊗[R] C') b)
  simp [baseChangeHom]

open CategoryTheory in
/-- If both `Spec B → Spec R` and `Spec C → Spec C'` are open immersions,
the canonical map `Spec C → Spec (B ⊗[R] C')` is an open immersion.

The projection of the fiber product to `Spec C'` is an open immersion by base change.
The given map `Spec C → Spec C'` factors through that open subscheme, so its factor
is again an open immersion. No finiteness or flatness hypothesis is added. -/
theorem Algebra.RelativeDual.baseChange_isOpenImmersion
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C]
    (h_openB : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C' C)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (B ⊗[R] C') C))) := by
  letI := h_openB
  let i := (pullbackSpecIso R B C').inv ≫ Limits.pullback.snd _ _
  have hi : i = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C' →ₐ[R] B ⊗[R] C').toRingHom) :=
    pullbackSpecIso_inv_snd R B C'
  haveI : IsOpenImmersion i := by dsimp [i]; infer_instance
  let f := Spec.map (CommRingCat.ofHom (algebraMap (B ⊗[R] C') C))
  have hf : f ≫ i = Spec.map (CommRingCat.ofHom (algebraMap C' C)) := by
    rw [hi]
    dsimp [f]
    rw [← Spec.map_comp]
    congr 1
    ext x
    change baseChangeHom R B C' C (1 ⊗ₜ[R] x) = algebraMap C' C x
    simp [baseChangeHom]
  haveI : IsOpenImmersion (f ≫ i) := by
    rw [hf]
    exact h_open
  exact IsOpenImmersion.of_comp f i

/-- The scalar action of an extension ring on its relative dual commutes with the
scalar action of the base ring. -/
instance Algebra.RelativeDual.instSMulCommClass
    (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    SMulCommClass A B (Module.Dual A B) := by
  constructor
  intro a b f
  ext x
  rfl

/-- The right-factor formula, proved directly from transport by tensor symmetry. -/
private theorem right_smul_tmul
    {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module S N] [SMulCommClass R S N]
    (s : S) (m : M) (n : N) :
    letI : Module S (M ⊗[R] N) := TensorProduct.Right.module
    s • (m ⊗ₜ[R] n) = m ⊗ₜ[R] (s • n) := by
  change (TensorProduct.comm R N M)
    (s • (TensorProduct.comm R M N) (m ⊗ₜ[R] n)) = _
  simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul']

/-- A chosen relative dualizing module over `T` carries the compatible action of
the base ring `R` through its right tensor factor. -/
scoped instance Algebra.RelativeDual.relativeDualizingBaseModule
    (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] [IsNoetherianRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite R T) [Module.Finite R S]
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S T)))) :
    Module R (Algebra.RelativeDualizingModule.of R S T h_quasiFinite h_open) :=
  TensorProduct.Right.module

/-- The base-ring and extension-ring actions on a chosen relative dualizing
module commute. -/
scoped instance Algebra.RelativeDual.relativeDualizingSMulCommClass
    (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] [IsNoetherianRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite R T) [Module.Finite R S]
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S T)))) :
    SMulCommClass R T
      (Algebra.RelativeDualizingModule.of R S T h_quasiFinite h_open) := by
  let e := (_root_.TensorProduct.comm S (Module.Dual R S) T).toAddEquiv
  constructor
  intro r t x
  change e.symm (r • e (e.symm (t • e x))) =
    e.symm (t • e (e.symm (r • e x)))
  rw [e.apply_symm_apply, e.apply_symm_apply, smul_comm r t]

/-- Finite-dual base change intertwines the precomposition actions. -/
theorem Algebra.RelativeDual.toDual_smul
    {A A₁ B B₁ : Type*}
    [CommRing A] [CommRing A₁] [CommRing B] [CommRing B₁]
    [Algebra A A₁] [Algebra A B] [Algebra A B₁]
    [Algebra A₁ B₁] [Algebra B B₁]
    [IsScalarTower A A₁ B₁] [IsScalarTower A B B₁]
    (h : IsBaseChange A₁ (IsScalarTower.toAlgHom A B B₁).toLinearMap)
    (b : B) (f : Module.Dual A B) :
    h.toDual (b • f) = algebraMap B B₁ b • h.toDual f := by
  apply h.algHom_ext
  intro x
  change h.toDual (b • f) (algebraMap B B₁ x) =
    h.toDual f (algebraMap B B₁ b * algebraMap B B₁ x)
  rw [← map_mul]
  change h.toDual (b • f) ((IsScalarTower.toAlgHom A B B₁).toLinearMap x) =
    h.toDual f ((IsScalarTower.toAlgHom A B B₁).toLinearMap (b * x))
  rw [h.toDual_comp_apply, h.toDual_comp_apply]
  rfl

namespace Algebra.RelativeDualizingModule

set_option backward.isDefEq.respectTransparency false in
/-- The base-change map between relative dualizing modules for chosen finite
factorizations, when both the ambient algebra and its finite model are related by
base change. -/
noncomputable def baseChangeOf
    (A A₁ : Type u) (B' B B₁' B₁ : Type v)
    [CommRing A] [CommRing A₁] [CommRing B'] [CommRing B]
    [CommRing B₁'] [CommRing B₁]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing A₁] [IsNoetherianRing B₁]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A₁ B₁'] [Algebra B₁' B₁] [Algebra A₁ B₁]
    [IsScalarTower A₁ B₁' B₁]
    [Algebra A A₁] [Algebra B' B₁'] [Algebra B B₁]
    [Algebra A B₁'] [IsScalarTower A B' B₁'] [IsScalarTower A A₁ B₁']
    [Algebra A B₁] [IsScalarTower A B B₁] [IsScalarTower A A₁ B₁]
    [Algebra B' B₁] [IsScalarTower B' B B₁] [IsScalarTower B' B₁' B₁]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (h_quasiFinite₁ : Algebra.FiniteType.QuasiFinite A₁ B₁)
    [Module.Finite A B'] [Module.Finite A₁ B₁']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁))))
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B B₁).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' B₁').toLinearMap) :
    RelativeDualizingModule.of A B' B h_quasiFinite h_open →ₛₗ[algebraMap B B₁]
      RelativeDualizingModule.of A₁ B₁' B₁ h_quasiFinite₁ h_open₁ where
  toFun := TensorProduct.liftAddHom
    ({ toFun := fun f ↦
        { toFun := fun b ↦
            h_finiteModel.toDual f ⊗ₜ[B₁'] algebraMap B B₁ b
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
       map_zero' := by ext; simp
       map_add' := by intros; ext; simp [TensorProduct.add_tmul] } :
      Module.Dual A B' →+
        (B →+ (Module.Dual A₁ B₁' ⊗[B₁'] B₁)))
    (by
      intro r f b
      change h_finiteModel.toDual (r • f) ⊗ₜ[B₁'] algebraMap B B₁ b =
        h_finiteModel.toDual f ⊗ₜ[B₁'] algebraMap B B₁ (r • b)
      rw [Algebra.RelativeDual.toDual_smul]
      rw [TensorProduct.smul_tmul]
      congr 1
      simp only [Algebra.smul_def, map_mul]
      rw [← IsScalarTower.algebraMap_apply B' B B₁,
        ← IsScalarTower.algebraMap_apply B' B₁' B₁])
  map_add' := by
    intros
    exact map_add _ _ _
  map_smul' := by
    intro r x
    dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at x ⊢
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp_all [smul_add]
    | tmul f b =>
      simp only [right_smul_tmul, TensorProduct.liftAddHom_tmul,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp [map_mul]

/-- On a pure tensor, `baseChangeOf` applies finite-dual base change to the first
factor and the ring base-change map to the second factor. -/
theorem baseChangeOf_tmul
    (A A₁ : Type u) (B' B B₁' B₁ : Type v)
    [CommRing A] [CommRing A₁] [CommRing B'] [CommRing B]
    [CommRing B₁'] [CommRing B₁]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing A₁] [IsNoetherianRing B₁]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A₁ B₁'] [Algebra B₁' B₁] [Algebra A₁ B₁]
    [IsScalarTower A₁ B₁' B₁]
    [Algebra A A₁] [Algebra B' B₁'] [Algebra B B₁]
    [Algebra A B₁'] [IsScalarTower A B' B₁'] [IsScalarTower A A₁ B₁']
    [Algebra A B₁] [IsScalarTower A B B₁] [IsScalarTower A A₁ B₁]
    [Algebra B' B₁] [IsScalarTower B' B B₁] [IsScalarTower B' B₁' B₁]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (h_quasiFinite₁ : Algebra.FiniteType.QuasiFinite A₁ B₁)
    [Module.Finite A B'] [Module.Finite A₁ B₁']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁))))
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B B₁).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' B₁').toLinearMap)
    (f : Module.Dual A B') (b : B) :
    baseChangeOf A A₁ B' B B₁' B₁ h_quasiFinite h_quasiFinite₁
        h_open h_open₁ h_baseChange h_finiteModel (f ⊗ₜ[B'] b) =
      h_finiteModel.toDual f ⊗ₜ[B₁'] algebraMap B B₁ b := by
  rfl

end Algebra.RelativeDualizingModule
