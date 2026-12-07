module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Raw kernel and cokernel for descent into a base-changed module

The descent, its square, the raw R-module kernel/cokernel isomorphisms and
ideal-power-torsion conclusions refer to one joint existential witness.
The inverse raw comparisons are the tensor units followed by the existing
explicit base-change comparisons. No descended map or inverse is selected
as a public definition. Only the named Prop proof below is deferred.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Lemma 15.90.17 (1), including its final clause. The gluing descent
can be chosen so that its kernel and cokernel are I-power torsion and
agree, as R-modules, with the original kernel and cokernel.
The torsion conditions are conclusions for this same witness. -/
@[stacks 0ALK "(1) descent with raw R-module kernel and cokernel comparisons"]
theorem exists_mapToBaseChangeDescent_with_raw_kernel_cokernel
    (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
    (hquot : Function.Bijective (σ.quotientByIdeal I))
    (N : ModuleCat.{u} R) (M' : ModuleCat.{u} S)
    (α : M' ⟶ (ModuleCat.extendScalars σ).obj N)
    (hker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (kernel α : ModuleCat.{u} S))
    (hcoker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (cokernel α : ModuleCat.{u} S)) :
    ∃ (M₀ : ModuleCat.{u} R) (ψ₀ : M₀ ⟶ N)
      (e₀ : (ModuleCat.extendScalars σ).obj M₀ ≅ M')
      (hcomm₀ : CommSq e₀.hom ((ModuleCat.extendScalars σ).map ψ₀) α (𝟙 _))
      (rawKernelIso :
        (ModuleCat.restrictScalars σ).obj (kernel α) ≅ kernel ψ₀)
      (rawCokernelIso :
        (ModuleCat.restrictScalars σ).obj (cokernel α) ≅ cokernel ψ₀),
      Module.IsIdealPowerTorsion I (kernel ψ₀ : ModuleCat.{u} R) ∧
      Module.IsIdealPowerTorsion I (cokernel ψ₀ : ModuleCat.{u} R) ∧
      rawKernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (kernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapToBaseChangeKernelIso σ hflat ψ₀ α e₀ hcomm₀).hom ∧
      rawCokernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (cokernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapToBaseChangeCokernelIso σ ψ₀ α e₀ hcomm₀).hom := sorry

/-- Elementwise form of the joint map-to descent statement. Each element
of the descended kernel and cokernel is killed by a positive power of `I`.
The two inverse comparison formulas use exactly the same `ψ₀` and `hcomm₀`
as these torsion conclusions; no arbitrary descent square is upgraded. -/
theorem exists_mapToBaseChangeDescent_with_raw_kernel_cokernel_elementwise
    (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
    (hquot : Function.Bijective (σ.quotientByIdeal I))
    (N : ModuleCat.{u} R) (M' : ModuleCat.{u} S)
    (α : M' ⟶ (ModuleCat.extendScalars σ).obj N)
    (hker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (kernel α : ModuleCat.{u} S))
    (hcoker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (cokernel α : ModuleCat.{u} S)) :
    ∃ (M₀ : ModuleCat.{u} R) (ψ₀ : M₀ ⟶ N)
      (e₀ : (ModuleCat.extendScalars σ).obj M₀ ≅ M')
      (hcomm₀ : CommSq e₀.hom ((ModuleCat.extendScalars σ).map ψ₀) α (𝟙 _))
      (rawKernelIso :
        (ModuleCat.restrictScalars σ).obj (kernel α) ≅ kernel ψ₀)
      (rawCokernelIso :
        (ModuleCat.restrictScalars σ).obj (cokernel α) ≅ cokernel ψ₀),
      Module.IsIdealPowerTorsion I (kernel ψ₀ : ModuleCat.{u} R) ∧
      Module.IsIdealPowerTorsion I (cokernel ψ₀ : ModuleCat.{u} R) ∧
      (∀ x : (kernel ψ₀ : ModuleCat.{u} R), ∃ n : ℕ+, ∀ a : R,
        a ∈ I ^ (n : ℕ) → a • x = 0) ∧
      (∀ x : (cokernel ψ₀ : ModuleCat.{u} R), ∃ n : ℕ+, ∀ a : R,
        a ∈ I ^ (n : ℕ) → a • x = 0) ∧
      rawKernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (kernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapToBaseChangeKernelIso σ hflat ψ₀ α e₀ hcomm₀).hom ∧
      rawCokernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (cokernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapToBaseChangeCokernelIso σ ψ₀ α e₀ hcomm₀).hom := by
  obtain ⟨M₀, ψ₀, e₀, hcomm₀, k, c, hk, hc, hkformula, hcformula⟩ :=
    exists_mapToBaseChangeDescent_with_raw_kernel_cokernel
      σ I hI hflat hquot N M' α hker hcoker
  exact ⟨M₀, ψ₀, e₀, hcomm₀, k, c, hk, hc,
    (Module.isIdealPowerTorsion_iff I).mp hk,
    (Module.isIdealPowerTorsion_iff I).mp hc, hkformula, hcformula⟩

end LocalizedModule.Away.FormalGluing
