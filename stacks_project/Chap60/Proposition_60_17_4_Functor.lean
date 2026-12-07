module

public import stacks_project.Chap60.Proposition_60_17_4_Categories
public import stacks_project.Chap60.Lemma_60_17_3_Functor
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
namespace CrystallineModuleSheaf

/-- Evaluation on the genuine envelope tower defines the functor to completed pairs. -/
def crystalsToConnectionPairs :
    QuasiCoherentCrystal (Spec (.of A)) IS γS hc X x₀ ⥤ ConnectionPairCat p E hE where
  obj (F : QuasiCoherentCrystal (Spec (.of A)) IS γS hc X x₀) :=
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    ConnectionPairCat.of p E hE (crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)
  map {F G} φ :=
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    letI : CrisModuleSheaf.IsCrystal G.obj := G.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent G.obj := G.property.isLocallyQuasiCoherent
    crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj φ.hom
  map_id F :=
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    crystalToConnectionPair_map_id p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj
  map_comp {F G H} φ ψ :=
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    letI : CrisModuleSheaf.IsCrystal G.obj := G.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent G.obj := G.property.isLocallyQuasiCoherent
    letI : CrisModuleSheaf.IsCrystal H.obj := H.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent H.obj := H.property.isLocallyQuasiCoherent
    crystalToConnectionPair_map_comp p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj φ.hom ψ.hom

/-- The bundled functor retains its actual envelope pair on objects. -/
theorem crystalsToConnectionPairs_obj
    (F : QuasiCoherentCrystal (Spec (.of A)) IS γS hc X x₀) :
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    ((crystalsToConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).obj F).pair =
      crystalToConnectionPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj := rfl

/-- The bundled functor retains the actual horizontal coefficient map. -/
theorem crystalsToConnectionPairs_map
    {F G : QuasiCoherentCrystal (Spec (.of A)) IS γS hc X x₀} (φ : F ⟶ G) :
    letI : CrisModuleSheaf.IsCrystal F.obj := F.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent F.obj := F.property.isLocallyQuasiCoherent
    letI : CrisModuleSheaf.IsCrystal G.obj := G.property.isCrystal
    letI : CrisModuleSheaf.IsLocallyQuasiCoherent G.obj := G.property.isLocallyQuasiCoherent
    (crystalsToConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).map φ =
      crystalToConnectionPair_map p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj φ.hom := rfl

end CrystallineModuleSheaf
