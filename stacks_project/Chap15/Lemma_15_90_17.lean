module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent.Raw.MapTo
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent.RawMapFrom
import StacksCheckRecall

/-!
@stack 0ALK

# Lemma 15.90.17

Maps whose kernel and cokernel are ideal-power torsion descend through flat
base change when the map is an isomorphism modulo the finitely generated
ideal.  The recalls below retain both orientations of the map and the
canonical kernel and cokernel comparisons attached to a chosen descent.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]

/- Lemma 15.90.17 (0ALK), first orientation: a map into a base-changed
module descends, and its kernel and cokernel are the base changes of those
of the descended map. -/

variable (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
variable (hquot : Function.Bijective (σ.quotientByIdeal I))
variable (N : ModuleCat.{u} R) (M' : ModuleCat.{u} S)
variable (α : M' ⟶ (ModuleCat.extendScalars σ).obj N)
variable (hker : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (kernel α : ModuleCat.{u} S))
variable (hcoker : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (cokernel α : ModuleCat.{u} S))

@[stacks 0ALK "Lemma 15.90.17 (1)"]
#check (exists_mapToBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion
    σ I hI hflat hquot N M' α hker hcoker :
  ∃ (M : ModuleCat.{u} R) (ψ : M ⟶ N)
    (e : (ModuleCat.extendScalars σ).obj M ≅ M'),
    CommSq e.hom ((ModuleCat.extendScalars σ).map ψ) α (𝟙 _))

/- The final clause of (1) concerns one gluing witness, including its
raw R-module comparisons. The original comparisons for arbitrary descent
squares remain available below. -/

#check (exists_mapToBaseChangeDescent_with_raw_kernel_cokernel
    σ I hI hflat hquot N M' α hker hcoker :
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
            (mapToBaseChangeCokernelIso σ ψ₀ α e₀ hcomm₀).hom )

#check (exists_mapToBaseChangeDescent_with_raw_kernel_cokernel_elementwise
    σ I hI hflat hquot N M' α hker hcoker :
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
            (mapToBaseChangeCokernelIso σ ψ₀ α e₀ hcomm₀).hom )

variable {M : ModuleCat.{u} R} (ψ : M ⟶ N)
variable (e : (ModuleCat.extendScalars σ).obj M ≅ M')
variable (hcomm :
  CommSq e.hom ((ModuleCat.extendScalars σ).map ψ) α (𝟙 _))

@[stacks 0ALK "Lemma 15.90.17 (2)"]
#check (mapToBaseChangeKernelIso σ hflat ψ α e hcomm :
  (ModuleCat.extendScalars σ).obj (kernel ψ) ≅ kernel α)

#check (mapToBaseChangeKernelIso_comm σ hflat ψ α e hcomm :
  CommSq ((ModuleCat.extendScalars σ).map (kernel.ι ψ))
    (mapToBaseChangeKernelIso σ hflat ψ α e hcomm).hom
    e.hom (kernel.ι α))

@[stacks 0ALK "Lemma 15.90.17 (3)"]
#check (mapToBaseChangeCokernelIso σ ψ α e hcomm :
  (ModuleCat.extendScalars σ).obj (cokernel ψ) ≅ cokernel α)

#check (mapToBaseChangeCokernelIso_comm σ ψ α e hcomm :
  CommSq ((ModuleCat.extendScalars σ).map (cokernel.π ψ)) (𝟙 _)
    (mapToBaseChangeCokernelIso σ ψ α e hcomm).hom (cokernel.π α))

/- Lemma 15.90.17 (0ALK), second orientation: a map out of a base-changed
module descends, with the analogous kernel and cokernel comparisons. -/

variable (N' : ModuleCat.{u} S)
variable (β : (ModuleCat.extendScalars σ).obj M ⟶ N')
variable (hker' : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (kernel β : ModuleCat.{u} S))
variable (hcoker' : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (cokernel β : ModuleCat.{u} S))

@[stacks 0ALK "Lemma 15.90.17 (4)"]
#check (exists_mapFromBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion
    σ I hI hflat hquot M N' β hker' hcoker' :
  ∃ (N : ModuleCat.{u} R) (ψ : M ⟶ N)
    (e : (ModuleCat.extendScalars σ).obj N ≅ N'),
    CommSq ((ModuleCat.extendScalars σ).map ψ) β e.hom (𝟙 _))

#check (exists_mapFromBaseChangeDescent_with_raw_kernel_cokernel
    σ I hI hflat hquot M N' β hker' hcoker' :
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
            (mapFromBaseChangeCokernelIso σ ψ₀ β e₀ hcomm₀).hom )

variable {N₀ : ModuleCat.{u} R} (ψ' : M ⟶ N₀)
variable (e' : (ModuleCat.extendScalars σ).obj N₀ ≅ N')
variable (hcomm' :
  CommSq ((ModuleCat.extendScalars σ).map ψ') β e'.hom (𝟙 _))

@[stacks 0ALK "Lemma 15.90.17 (5)"]
#check (mapFromBaseChangeKernelIso σ hflat ψ' β e' hcomm' :
  (ModuleCat.extendScalars σ).obj (kernel ψ') ≅ kernel β)

#check (mapFromBaseChangeKernelIso_comm σ hflat ψ' β e' hcomm' :
  CommSq ((ModuleCat.extendScalars σ).map (kernel.ι ψ'))
    (mapFromBaseChangeKernelIso σ hflat ψ' β e' hcomm').hom
    (𝟙 _) (kernel.ι β))

@[stacks 0ALK "Lemma 15.90.17 (6)"]
#check (mapFromBaseChangeCokernelIso σ ψ' β e' hcomm' :
  (ModuleCat.extendScalars σ).obj (cokernel ψ') ≅ cokernel β)

#check (mapFromBaseChangeCokernelIso_comm σ ψ' β e' hcomm' :
  CommSq ((ModuleCat.extendScalars σ).map (cokernel.π ψ')) e'.hom
    (mapFromBaseChangeCokernelIso σ ψ' β e' hcomm').hom (cokernel.π β))

end LocalizedModule.Away.FormalGluing
