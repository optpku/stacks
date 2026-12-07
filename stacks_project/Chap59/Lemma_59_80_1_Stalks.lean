module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselian

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

#check (AlgebraicGeometry.Scheme.HasStrictlyHenselianStalks : Scheme.{u} → Prop)

#check (AlgebraicGeometry.Scheme.HasStrictlyHenselianStalks.spec :
  ∀ (S : Scheme.{u}) [HasStrictlyHenselianStalks S] (x : S),
    StrictHenselianLocalRing (S.presheaf.stalk x))

-- Tag 09AX requires strict henselianity at every local ring of the spectrum.
#check (AlgebraicGeometry.Scheme.instHasStrictlyHenselianStalks_of_strictHenselianLocalRing :
  ∀ {R : Type u} [CommRing R]
    [∀ p : PrimeSpectrum R, StrictHenselianLocalRing (Localization.AtPrime p.asIdeal)],
    HasStrictlyHenselianStalks (Spec (.of R)))

end AlgebraicGeometry.Scheme
