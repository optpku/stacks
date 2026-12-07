module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.UniversalHomeomorphism

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The relative Frobenius of a weakly étale morphism in prime characteristic is weakly
étale. -/
instance relativeFrobenius_weaklyEtale {p : ℕ} [Fact p.Prime] {U X : Scheme.{u}}
    (f : U ⟶ X) [Scheme.IsCharP X p] [WeaklyEtale f] :
    WeaklyEtale (relativeFrobenius (p := p) f) := by
  letI : WeaklyEtale (relativeFrobenius (p := p) f ≫
      CategoryTheory.Limits.pullback.snd f (Scheme.absoluteFrobenius p X)) := by
    simpa only [relativeFrobenius, CategoryTheory.Limits.pullback.lift_snd] using
      (inferInstance : WeaklyEtale f)
  exact WeaklyEtale.of_comp (relativeFrobenius (p := p) f)
    (CategoryTheory.Limits.pullback.snd f (Scheme.absoluteFrobenius p X))

/-- The relative Frobenius of a weakly étale morphism in prime characteristic is an
isomorphism. -/
instance relativeFrobenius_isIso {p : ℕ} [Fact p.Prime] {U X : Scheme.{u}}
    (f : U ⟶ X) [Scheme.IsCharP X p] [WeaklyEtale f] :
    IsIso (relativeFrobenius (p := p) f) :=
  AlgebraicGeometry.WeaklyEtale.instIsIsoOfUniversalHomeomorphism
    (relativeFrobenius (p := p) f)

end AlgebraicGeometry.Scheme.Hom
