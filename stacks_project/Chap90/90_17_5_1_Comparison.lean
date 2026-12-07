module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SelfPullbackComparison

open scoped Module.CommOpposite

open CategoryTheory

universe u

/- 90.17.5.1 The residue-plus-difference comparison identifies the self-pullback
with the square-zero pullback and preserves the first projection. -/
#check (ArtinianLocalAlgCat.selfPullbackIso :
  ∀ {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
    [Module.Finite Λ k] {A A' : ArtinianLocalAlgCat Λ k} (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥),
    ArtinianLocalAlgCat.selfPullback f ≅
      ArtinianLocalAlgCat.squareZeroPullback A' (ArtinianLocalAlgCat.kerModule f hI))
