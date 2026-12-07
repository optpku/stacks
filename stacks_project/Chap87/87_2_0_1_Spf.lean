module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Hom

/-!
# Formal spectra of admissible topological rings (Stacks, Section 0AHY)

The open primes, inverse-limit sections of the pseudo-discrete quotient structure
sheaves, and locally topologically ringed formal spectrum are owned by
`AlgebraicGeometry.FormalSpectrum`. This chapter uses that presentation directly.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

#check (FormalSpectrum.OpenPrime :
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A], Type u)

#check (FormalSpectrum.OpenPrime.homeomorphQuotient :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (I : Ideal A), TopologicalRing.Ideal.IsIdealOfDefinition I →
    FormalSpectrum.OpenPrime A ≃ₜ PrimeSpectrum (A ⧸ I))

/- Sections are the compatible inverse-limit families, with their inherited
commutative ring structure and inverse-limit topology. -/
#check FormalSpectrum.Sections
#check FormalSpectrum.Sections.component
#check FormalSpectrum.ofCompatible
#check FormalSpectrum.structurePresheaf
#check FormalSpectrum.isDiscrete_componentType_of_isCompact

/- The cone and its inverse retain their quotient-component specifications. -/
#check FormalSpectrum.globalSectionsHom
#check FormalSpectrum.globalSectionsInvHom
#check FormalSpectrum.globalSectionsInvHom_mk
#check FormalSpectrum.globalSectionsInvHom_unique
#check FormalSpectrum.globalSectionsHom_bijective
#check FormalSpectrum.globalSectionsHom_continuous
#check FormalSpectrum.globalSectionsInvHom_continuous

#check (FormalSpectrum.spf :
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsAdmissibleRing A], LocallyTopologicallyRingedSpaceCat.{u})

#check FormalSpectrum.map
#check FormalSpectrum.sectionsMap_apply_of_le
#check FormalSpectrum.homEquiv
