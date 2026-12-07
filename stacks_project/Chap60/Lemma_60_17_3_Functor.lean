module

public import stacks_project.Chap60.Lemma_60_17_3_Pair
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.EnvelopeConnection

@[expose] public section

noncomputable section
set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf
open DividedPowerEnvelope.Coordinates
open CrystallineConnectionPair

universe u
variable (p : ℕ) [Fact p.Prime]
variable {A C ι : Type u} [CommRing A] [CommRing C]
variable [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (π : MvPolynomial ι A →ₐ[A] C) (hπ : Function.Surjective π)
variable {J : Ideal (MvPolynomial ι A)} (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = ⊥) (hpnil : IsNilpotent (p : C))
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)

variable {X : Scheme.{u}} (IS : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (IS.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ IS.subscheme) (eX : Spec (.of C) ≅ X)
variable (heX : eX.hom ≫ x₀ ≫ IS.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (hI : IS = DividedPowers.affineIdeal (I := I))
variable (hγ : DividedPowers.IsDPMorphism γ
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (F : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀)

/-- The carrier is the inverse limit of the actual envelope coefficient modules. -/
abbrev crystalCarrier := CrisModuleSheaf.Completed.Envelope.coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F

/-- The carrier is definitionally the actual envelope coefficient limit. -/
theorem crystalCarrier_eq :
    crystalCarrier p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F =
      CrisModuleSheaf.Completed.Envelope.coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F := rfl

/-- The connection is induced by the genuine quotient-stage differentials. -/
abbrev crystalNabla [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F] :=
  CrisModuleSheaf.Completed.Envelope.connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F

/-- A crystal morphism acts by its actual section maps at every envelope stage. -/
abbrev crystalCarrier.map [CrisModuleSheaf.IsCrystal F]
    [CrisModuleSheaf.IsLocallyQuasiCoherent F] {G : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀} (φ : F ⟶ G) :=
  CrisModuleSheaf.Completed.Envelope.coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ

variable [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F]

/-- The actual envelope connection is topologically quasi-nilpotent in polynomial coordinates.
This is the coefficient comparison from the convergent crystalline stratification. -/
theorem crystalNabla_isTopologicallyQuasiNilpotent :
    letI := baseAlgebra E
    Connection.Adic.IsTopologicallyQuasiNilpotent (crystalNabla p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
      (CrisModuleSheaf.Completed.Envelope.coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
      (DividedPowerEnvelope.Coordinates.completedCoord E hE p) := by
  exact CrisModuleSheaf.Completed.Envelope.connection_isTopologicallyQuasiNilpotent
    p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F

/-- Evaluate the crystal on its envelope stages, retaining the actual connection. -/
def crystalToConnectionPair :
    letI := baseAlgebra E
    CrystallineConnectionPair p E hE (crystalCarrier p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :=
  letI := baseAlgebra E
  CrystallineConnectionPair.of p E hE _ (crystalNabla p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
    (CrisModuleSheaf.Completed.Envelope.coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
    (CrisModuleSheaf.Completed.Envelope.connection_leibniz p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
    (CrisModuleSheaf.Completed.Envelope.connection_isIntegrable p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
    (crystalNabla_isTopologicallyQuasiNilpotent p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)

/-- The actual crystal connection has jointly finite polynomial indices and
positive iteration counts modulo `p`, as in Stacks 07JE. -/
theorem crystalNabla_finite_positiveIterates
    (m : crystalCarrier p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    letI := baseAlgebra E
    let conn := crystalNabla p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := CrisModuleSheaf.Completed.Envelope.coefficientModule_isAdicComplete
      p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    Set.Finite {ik : ι × ℕ | 0 < ik.2 ∧
      (Connection.Adic.«partial» conn hcomplete (DividedPowerEnvelope.Coordinates.completedCoord E hE p ik.1))^[ik.2] m ∉
        AdicCompletion.principalIdeal (completedRing E p) p •
          (⊤ : Submodule (completedRing E p) _)} := by
  exact CrystallineConnectionPair.isTopologicallyQuasiNilpotent_positiveIterates p E hE
    (crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) m

variable {G : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀}
variable [CrisModuleSheaf.IsCrystal G] [CrisModuleSheaf.IsLocallyQuasiCoherent G]

/-- The crystal map is horizontal by naturality of the actual stage connections. -/
def crystalToConnectionPair_map (φ : F ⟶ G) :
    Hom p E hE (crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) (crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G) :=
  Hom.of p E hE (crystalCarrier.map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)
    (by
      intro m
      exact CrisModuleSheaf.Completed.Envelope.connection_map_commutes p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ m)

/-- Evaluation preserves the identity on the actual coefficient module. -/
theorem crystalToConnectionPair_map_id :
    crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (𝟙 F) =
      Hom.id p E hE (crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :=
  by
    letI := baseAlgebra E
    apply Connection.Adic.Hom.ext
    exact congrArg Connection.Adic.Hom.toLinearMap
      (CrisModuleSheaf.Completed.Envelope.connectionMap_id p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)

/-- Evaluation composes the actual coefficient maps. -/
theorem crystalToConnectionPair_map_comp
    {H : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀}
    [CrisModuleSheaf.IsCrystal H] [CrisModuleSheaf.IsLocallyQuasiCoherent H]
    (φ : F ⟶ G) (ψ : G ⟶ H) :
    crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (φ ≫ ψ) =
      Hom.comp p E hE (crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)
        (crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G ψ) :=
  by
    letI := baseAlgebra E
    apply Connection.Adic.Hom.ext
    exact congrArg Connection.Adic.Hom.toLinearMap
      (CrisModuleSheaf.Completed.Envelope.connectionMap_comp p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ ψ)
