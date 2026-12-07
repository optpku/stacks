module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import stacks_project.Chap60.Lemma_60_17_3_Pair
public import stacks_project.Chap60.Definition_60_11_1_ModuleProperties
public import stacks_project.Chap60.«60_23_2_1_Eval»

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf
open DividedPowerEnvelope.Coordinates

universe u
noncomputable section

variable {S : Scheme.{u}} {IS : S.IdealSheafData}
variable {γS : ∀ V : S.affineOpens, DividedPowers (IS.ideal V)}
variable {h_compatible :
    ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γS V).IsDPMorphism (γS (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ IS.subscheme}

namespace CrystallineModuleSheaf

/-- A crystal in locally quasi-coherent `𝒪_{X/S}`-modules on `Cris(X/S)`. -/
class IsQuasiCoherentCrystal
    (F : CrisModuleSheaf S IS γS h_compatible X x₀) : Prop where
  /-- The crystal comparison-isomorphism property. -/
  isCrystal : CrisModuleSheaf.IsCrystal F
  /-- Local quasi-coherence of the underlying module sheaf. -/
  isLocallyQuasiCoherent : CrisModuleSheaf.IsLocallyQuasiCoherent F

/-- Crystals in quasi-coherent modules are crystals. -/
instance IsQuasiCoherentCrystal.toIsCrystal
    (F : CrisModuleSheaf S IS γS h_compatible X x₀)
    [h : IsQuasiCoherentCrystal F] : CrisModuleSheaf.IsCrystal F :=
  h.isCrystal

/-- Crystals in quasi-coherent modules are locally quasi-coherent. -/
instance IsQuasiCoherentCrystal.toIsLocallyQuasiCoherent
    (F : CrisModuleSheaf S IS γS h_compatible X x₀)
    [h : IsQuasiCoherentCrystal F] :
    CrisModuleSheaf.IsLocallyQuasiCoherent F :=
  h.isLocallyQuasiCoherent

/-- Characterization of crystals in quasi-coherent `𝒪_{X/S}`-modules. -/
theorem IsQuasiCoherentCrystal.iff
    (F : CrisModuleSheaf S IS γS h_compatible X x₀) :
    IsQuasiCoherentCrystal F ↔
      CrisModuleSheaf.IsCrystal F ∧ CrisModuleSheaf.IsLocallyQuasiCoherent F :=
  ⟨fun h ↦ ⟨h.isCrystal, h.isLocallyQuasiCoherent⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The full subcategory of crystals in quasi-coherent `𝒪_{X/S}`-modules. -/
abbrev QuasiCoherentCrystal
    (S : Scheme.{u}) (IS : S.IdealSheafData)
    (γS : ∀ V : S.affineOpens, DividedPowers (IS.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γS V).IsDPMorphism (γS (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ IS.subscheme) :=
  ObjectProperty.FullSubcategory
    (fun F : CrisModuleSheaf S IS γS h_compatible X x₀ ↦ IsQuasiCoherentCrystal F)

end CrystallineModuleSheaf

namespace CrystallineConnectionPair

variable {A ι : Type u} [CommRing A] {I : Ideal A} {γ : DividedPowers I}
variable {J : Ideal (MvPolynomial ι A)}
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}

/-- Bundled complete integrable quasi-nilpotent connections on a polynomial envelope. -/
structure ConnectionPairCat (p : ℕ)
    (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E) where
  M : Type u
  addCommGroup : AddCommGroup M
  module : Module (completedRing E p) M
  pair : CrystallineConnectionPair p E hE M

variable (p : ℕ)
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)

/-- Bundle a supplied completed connection pair. -/
def ConnectionPairCat.of {M : Type u} [AddCommGroup M] [Module (completedRing E p) M]
    (P : CrystallineConnectionPair p E hE M) : ConnectionPairCat p E hE :=
  ⟨M, inferInstance, inferInstance, P⟩

/-- Bundling preserves the supplied pair. -/
theorem ConnectionPairCat.of_pair {M : Type u} [AddCommGroup M] [Module (completedRing E p) M]
    (P : CrystallineConnectionPair p E hE M) :
    (ConnectionPairCat.of p E hE P).pair = P := rfl

/-- The category has actual horizontal linear maps as morphisms. -/
instance connectionPairCatCategory : Category (ConnectionPairCat p E hE) where
  Hom P Q :=
    letI := P.addCommGroup
    letI := Q.addCommGroup
    letI := P.module
    letI := Q.module
    Hom p E hE P.pair Q.pair
  id P :=
    letI := P.addCommGroup
    letI := P.module
    Hom.id p E hE P.pair
  comp {P Q R} f g :=
    letI := P.addCommGroup
    letI := Q.addCommGroup
    letI := R.addCommGroup
    letI := P.module
    letI := Q.module
    letI := R.module
    Hom.comp p E hE f g
  id_comp := by intros; apply Connection.Adic.Hom.ext; rfl
  comp_id := by intros; apply Connection.Adic.Hom.ext; rfl
  assoc := by intros; apply Connection.Adic.Hom.ext; rfl

end CrystallineConnectionPair
