module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Raw kernel and cokernel for descent from a base-changed module

The descent, its square, the raw R-module kernel/cokernel isomorphisms and
ideal-power-torsion conclusions refer to one joint existential witness.
The inverse raw comparisons are the tensor units followed by the existing
explicit base-change comparisons. No descended map or inverse is selected as
a public definition. Only the named Prop proof below is deferred.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Lemma 15.90.17 (4), including the raw R-module kernel and cokernel
comparisons. The descent, comparison square, torsion conclusions, and raw
comparisons are one joint witness. -/
@[stacks 0ALK "(4) descent with raw R-module kernel and cokernel comparisons"]
theorem exists_mapFromBaseChangeDescent_with_raw_kernel_cokernel
    (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
    (hquot : Function.Bijective (σ.quotientByIdeal I))
    (M : ModuleCat.{u} R) (N' : ModuleCat.{u} S)
    (β : (ModuleCat.extendScalars σ).obj M ⟶ N')
    (hker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (kernel β : ModuleCat.{u} S))
    (hcoker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (cokernel β : ModuleCat.{u} S)) :
    ∃ (N₀ : ModuleCat.{u} R) (ψ₀ : M ⟶ N₀)
      (e₀ : (ModuleCat.extendScalars σ).obj N₀ ≅ N')
      (hcomm₀ : CommSq ((ModuleCat.extendScalars σ).map ψ₀) β e₀.hom (𝟙 _))
      (rawKernelIso :
        (ModuleCat.restrictScalars σ).obj (kernel β) ≅ kernel ψ₀)
      (rawCokernelIso :
        (ModuleCat.restrictScalars σ).obj (cokernel β) ≅ cokernel ψ₀),
      Module.IsIdealPowerTorsion I (kernel ψ₀ : ModuleCat.{u} R) ∧
      Module.IsIdealPowerTorsion I (cokernel ψ₀ : ModuleCat.{u} R) ∧
      rawKernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (kernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapFromBaseChangeKernelIso σ hflat ψ₀ β e₀ hcomm₀).hom ∧
      rawCokernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (cokernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapFromBaseChangeCokernelIso σ ψ₀ β e₀ hcomm₀).hom := sorry

/-- Elementwise form of the joint map-from descent statement. The elementwise
bounds use the same descended map and comparison square as the raw comparisons
and torsion conclusions. -/
theorem exists_mapFromBaseChangeDescent_with_raw_kernel_cokernel_elementwise
    (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
    (hquot : Function.Bijective (σ.quotientByIdeal I))
    (M : ModuleCat.{u} R) (N' : ModuleCat.{u} S)
    (β : (ModuleCat.extendScalars σ).obj M ⟶ N')
    (hker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (kernel β : ModuleCat.{u} S))
    (hcoker : Module.IsIdealPowerTorsion
      (Ideal.map σ I) (cokernel β : ModuleCat.{u} S)) :
    ∃ (N₀ : ModuleCat.{u} R) (ψ₀ : M ⟶ N₀)
      (e₀ : (ModuleCat.extendScalars σ).obj N₀ ≅ N')
      (hcomm₀ : CommSq ((ModuleCat.extendScalars σ).map ψ₀) β e₀.hom (𝟙 _))
      (rawKernelIso :
        (ModuleCat.restrictScalars σ).obj (kernel β) ≅ kernel ψ₀)
      (rawCokernelIso :
        (ModuleCat.restrictScalars σ).obj (cokernel β) ≅ cokernel ψ₀),
      Module.IsIdealPowerTorsion I (kernel ψ₀ : ModuleCat.{u} R) ∧
      Module.IsIdealPowerTorsion I (cokernel ψ₀ : ModuleCat.{u} R) ∧
      (∀ x : (kernel ψ₀ : ModuleCat.{u} R), ∃ n : ℕ+, ∀ a : R,
        a ∈ I ^ (n : ℕ) → a • x = 0) ∧
      (∀ x : (cokernel ψ₀ : ModuleCat.{u} R), ∃ n : ℕ+, ∀ a : R,
        a ∈ I ^ (n : ℕ) → a • x = 0) ∧
      rawKernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (kernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapFromBaseChangeKernelIso σ hflat ψ₀ β e₀ hcomm₀).hom ∧
      rawCokernelIso.inv =
        (ModuleCat.extendRestrictScalarsAdj σ).unit.app (cokernel ψ₀) ≫
          (ModuleCat.restrictScalars σ).map
            (mapFromBaseChangeCokernelIso σ ψ₀ β e₀ hcomm₀).hom := by
  obtain ⟨N₀, ψ₀, e₀, hcomm₀, k, c, hk, hc, hkformula, hcformula⟩ :=
    exists_mapFromBaseChangeDescent_with_raw_kernel_cokernel
      σ I hI hflat hquot M N' β hker hcoker
  exact ⟨N₀, ψ₀, e₀, hcomm₀, k, c, hk, hc,
    (Module.isIdealPowerTorsion_iff I).mp hk,
    (Module.isIdealPowerTorsion_iff I).mp hc, hkformula, hcformula⟩

end LocalizedModule.Away.FormalGluing
