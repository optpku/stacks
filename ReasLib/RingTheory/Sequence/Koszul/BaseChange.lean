module

public import ReasLib.RingTheory.Sequence.Koszul.Power
public import ReasLib.LinearAlgebra.ExteriorPower.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Scalar extension of powered Koszul complexes

The comparison is the usual exterior-power base-change map, followed by the
coordinatewise identification of the scalar extension of a finite free module.
Both maps of every term are specified before the differential compatibility.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace KoszulComplex.BaseChange

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The exterior-power comparison in the standard coordinates of a finite free module. -/
def poweredExteriorEquiv (r k : ℕ) :
    B ⊗[A] (⋀[A]^k (Fin r → A)) ≃ₗ[B] (⋀[B]^k (Fin r → B)) :=
  (exteriorPower.baseChangeEquiv A B (Fin r → A) k).trans
    (exteriorPower.mapEquiv k (TensorProduct.piScalarRight A B B (Fin r)))

/-- The comparison sends a pure tensor of a wedge to its entrywise image. -/
theorem poweredExteriorEquiv_tmul (r k : ℕ) (b : B) (v : Fin k → (Fin r → A)) :
    poweredExteriorEquiv (A := A) (B := B) r k
        (b ⊗ₜ[A] exteriorPower.ιMulti A k v) =
      b • exteriorPower.ιMulti B k (fun t j ↦ algebraMap A B (v t j)) := by
  simp [poweredExteriorEquiv, exteriorPower.mapEquiv,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, exteriorPower.map_apply_ιMulti,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, Function.comp_def]

/-- The powered linear form is compatible with the coefficient homomorphism. -/
theorem poweredLinearForm_map {r : ℕ} (f : Fin r → A) (n : ℕ) (v : Fin r → A) :
    KoszulComplex.powerLinearForm (fun j ↦ algebraMap A B (f j)) n
        (fun j ↦ algebraMap A B (v j)) =
      algebraMap A B (KoszulComplex.powerLinearForm f n v) := by
  simp [KoszulComplex.powerLinearForm, KoszulComplex.powLinearForm,
    koszulLinearForm, Module.piEquiv, smul_eq_mul]

/-- The exterior-power comparison intertwines the original contraction differentials. -/
theorem poweredExteriorEquiv_d {r : ℕ} (f : Fin r → A) (n k : ℕ) :
    (koszulDifferentialLinearMap
      (KoszulComplex.powerLinearForm (fun j ↦ algebraMap A B (f j)) n) k).comp
        (poweredExteriorEquiv (A := A) (B := B) r (k + 1)).toLinearMap =
      (poweredExteriorEquiv (A := A) (B := B) r k).toLinearMap.comp
        ((koszulDifferentialLinearMap (KoszulComplex.powerLinearForm f n) k).baseChange B) := by
  letI : Module A (⋀[B]^k (Fin r → B)) := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (⋀[B]^k (Fin r → B)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro b
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change koszulDifferentialLinearMap _ k
      (poweredExteriorEquiv r (k + 1)
        (b ⊗ₜ[A] exteriorPower.ιMulti A (k + 1) v)) =
    poweredExteriorEquiv r k
      ((koszulDifferentialLinearMap (KoszulComplex.powerLinearForm f n) k).baseChange B
        (b ⊗ₜ[A] exteriorPower.ιMulti A (k + 1) v))
  rw [poweredExteriorEquiv_tmul, map_smul,
    koszulDifferentialLinearMap_apply_ιMulti_eq_sum, LinearMap.baseChange_tmul,
    koszulDifferentialLinearMap_apply_ιMulti_eq_sum]
  simp only [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← TensorProduct.smul_tmul, Algebra.smul_def,
    poweredExteriorEquiv_tmul, poweredLinearForm_map]
  simp [smul_smul, mul_comm]

/-- The specified term comparison in the categorical scalar-extension model. -/
def poweredTermIso (r k : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (ModuleCat.of A (⋀[A]^k (Fin r → A))) ≅
      ModuleCat.of B (⋀[B]^k (Fin r → B)) :=
  ModuleCat.ExtendScalars.tensorIso _ ≪≫
    (poweredExteriorEquiv (A := A) (B := B) r k).toModuleIso

/-- Differential compatibility on the actual powered chain-complex terms. -/
theorem poweredTermIso_comm {r : ℕ} (f : Fin r → A) (n k : ℕ) :
    (poweredTermIso (A := A) (B := B) r (k + 1)).hom ≫
        (KoszulComplex.powerComplex (fun j ↦ algebraMap A B (f j)) n).d (k + 1) k =
      (ModuleCat.extendScalars (algebraMap A B)).map
          ((KoszulComplex.powerComplex f n).d (k + 1) k) ≫
        (poweredTermIso (A := A) (B := B) r k).hom := by
  simp only [KoszulComplex.powerComplex, KoszulComplex.family,
    koszulComplex, ChainComplex.of_d]
  have hd :
      (poweredExteriorEquiv (A := A) (B := B) r (k + 1)).toModuleIso.hom ≫
          koszulDifferential (KoszulComplex.powerLinearForm
            (fun j ↦ algebraMap A B (f j)) n) k =
        ModuleCat.ofHom ((koszulDifferentialLinearMap
          (KoszulComplex.powerLinearForm f n) k).baseChange B) ≫
            (poweredExteriorEquiv (A := A) (B := B) r k).toModuleIso.hom :=
    ModuleCat.hom_ext (poweredExteriorEquiv_d f n k)
  have hn := ModuleCat.ExtendScalars.tensorIso_naturality (R := A) (S := B)
    (ModuleCat.ofHom (koszulDifferentialLinearMap
      (KoszulComplex.powerLinearForm f n) k))
  simp only [poweredTermIso, Iso.trans_hom, Category.assoc]
  calc
    _ = (ModuleCat.ExtendScalars.tensorIso
          (R := A) (S := B) (ModuleCat.of A (⋀[A]^(k + 1) (Fin r → A)))).hom ≫
        ModuleCat.ofHom ((koszulDifferentialLinearMap
          (KoszulComplex.powerLinearForm f n) k).baseChange B) ≫
            (poweredExteriorEquiv (A := A) (B := B) r k).toModuleIso.hom := by rw [hd]
    _ = _ := by
      simpa only [Category.assoc, ModuleCat.hom_ofHom, koszulDifferential,
        KoszulComplex.powerLinearForm, KoszulComplex.powLinearForm,
        ModuleCat.exteriorPower] using congrArg
        (fun z ↦ z ≫ (poweredExteriorEquiv (A := A) (B := B) r k).toModuleIso.hom) hn.symm

/-- Scalar extension of the actual powered Koszul chain complex. -/
def poweredChainIso {r : ℕ} (f : Fin r → A) (n : ℕ) :
    ((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex
      (.down ℕ)).obj (KoszulComplex.powerComplex f n) ≅
      KoszulComplex.powerComplex (fun j ↦ algebraMap A B (f j)) n :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ poweredTermIso (A := A) (B := B) r k) (by
      intro p q hpq
      have hp : p = q + 1 := by simpa using hpq.symm
      subst p
      exact poweredTermIso_comm f n q)

end KoszulComplex.BaseChange
