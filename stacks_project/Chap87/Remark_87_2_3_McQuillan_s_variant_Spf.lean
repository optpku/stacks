module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.WeaklyAdmissible
public import stacks_project.Chap87.«87_2_0_1_Spf»

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace

namespace AlgebraicGeometry.McQuillan

/- Weak formal spectra use the same subtype of open prime ideals as EGA
formal spectra. The identity homeomorphism supplies the space parameter. -/
section
variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
#check (FormalSpectrum.pullbackOpens (Homeomorph.refl _) :
  Opens (AlgebraicGeometry.FormalSpectrum.OpenPrime A) →
    (I : Ideal A) → TopologicalRing.Ideal.IsWeakIdealOfDefinition I →
      Opens (PrimeSpectrum (A ⧸ I)))
end

#check (AlgebraicGeometry.McQuillan.FormalSpectrum.OpenPrime.homeomorphQuotient :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (I : Ideal A), TopologicalRing.Ideal.IsWeakIdealOfDefinition I →
    AlgebraicGeometry.FormalSpectrum.OpenPrime A ≃ₜ PrimeSpectrum (A ⧸ I))

#check (AlgebraicGeometry.McQuillan.FormalSpectrum.Sections.ofCompatible :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {T : Type u} [TopologicalSpace T]
    (e : T ≃ₜ AlgebraicGeometry.FormalSpectrum.OpenPrime A)
    (U : Opens T) (s : FormalSpectrum.ComponentFamily e U),
    FormalSpectrum.IsCompatible e U s → FormalSpectrum.Sections e U)

#check (AlgebraicGeometry.McQuillan.spf :
  ∀ (A : TopCommRingCat.{u}), TopologicalRing.IsWeaklyAdmissibleRing A →
    LocallyTopologicallyRingedSpaceCat.{u})

end AlgebraicGeometry.McQuillan
