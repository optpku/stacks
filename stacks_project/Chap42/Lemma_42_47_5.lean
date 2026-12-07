module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.ProperPushforward

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 42.47.5 (1): for nested set-theoretic closed covers, proper pushforward from
`X₂'` to `X₂` of the localized Newton class of `E₂|X₂'` is the original
localized Newton class of `E₂`. -/
@[stacks 0FAI]
#check
  (AlgebraicGeometry.LocalizedChern.properPushforward_restrictedLocalizedNewtonClass :
    ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
      {X : Over S} [LocallyOfFiniteType X.hom] {X₁ X₁' X₂ X₂' : Scheme.{u}}
      (j₁ : X₁ ⟶ X₁') (i₁' : X₁' ⟶ X.left)
      (j₂ : X₂' ⟶ X₂) (i₂ : X₂ ⟶ X.left)
      [IsClosedImmersion j₁] [IsClosedImmersion i₁']
      [IsClosedImmersion j₂] [IsClosedImmersion i₂]
      (cover : Set.range (j₁ ≫ i₁').base ∪ Set.range i₂.base = Set.univ)
      (cover' : Set.range i₁'.base ∪ Set.range (j₂ ≫ i₂).base = Set.univ)
      (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
      (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
      (restrictionZero : IsZero
        ((RingedSpace.modulePullbackDerived (pullback.snd (j₁ ≫ i₁') i₂).toShHom).obj E₂))
      (restrictionZero' : IsZero
        ((RingedSpace.modulePullbackDerived (pullback.snd i₁' i₂).toShHom).obj E₂))
      (localized : AlgebraicGeometry.BivariantClass δ
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
      (localized' : AlgebraicGeometry.BivariantClass δ
        (Over.homMk (j₂ ≫ i₂) : Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ X) (p : ℤ))
      (hlocalized : AlgebraicGeometry.BivariantClass.IsLocalizedExtension δ X
        (j₁ ≫ i₁') i₂ (p : ℤ) (LocalizedChern.EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined false p) localized)
      (hlocalized' : AlgebraicGeometry.BivariantClass.IsLocalizedExtension δ X
        i₁' (j₂ ≫ i₂) (p : ℤ)
        (LocalizedChern.EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk ((j₂ ≫ i₂) ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived j₂.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect j₂.toShHom E₂ perfect)
        (LocalizedChern.EnvelopeCaps.defined_pullback j₂ E₂ defined) false p) localized'),
      AlgebraicGeometry.BivariantClass.properPushforward δ
          (Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
            Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
          (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ)
          ((Over.homMk_eta
            ((Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
                Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom)) ≫
              (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X))
            (Eq.refl ((j₂ ≫ i₂) ≫ X.hom))) ▸ localized') = localized)

/- Lemma 42.47.5 (2): for nested set-theoretic closed covers, proper pushforward from
`X₂'` to `X₂` of the localized Chern class of `E₂|X₂'` is the original localized Chern
class of `E₂`. The source prints the right-hand side as `c_p(E₂)`, which is ill-typed:
the left-hand side lies in `A^p(X₂ → X)`. As in the parallel Newton clause and the
one-line proof via the characterization in Lemma 0F9H, the intended
right-hand side is the localized class `c'_p(E₂) ∈ A^p(X₂ → X)`. -/
@[stacks 0FAI]
#check
  (AlgebraicGeometry.LocalizedChern.properPushforward_restrictedLocalizedChernClass :
    ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
      {X : Over S} [LocallyOfFiniteType X.hom] {X₁ X₁' X₂ X₂' : Scheme.{u}}
      (j₁ : X₁ ⟶ X₁') (i₁' : X₁' ⟶ X.left)
      (j₂ : X₂' ⟶ X₂) (i₂ : X₂ ⟶ X.left)
      [IsClosedImmersion j₁] [IsClosedImmersion i₁']
      [IsClosedImmersion j₂] [IsClosedImmersion i₂]
      (cover : Set.range (j₁ ≫ i₁').base ∪ Set.range i₂.base = Set.univ)
      (cover' : Set.range i₁'.base ∪ Set.range (j₂ ≫ i₂).base = Set.univ)
      (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
      (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
      (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
        ((RingedSpace.modulePullbackDerived
          (pullback.snd (j₁ ≫ i₁') i₂).toShHom).obj E₂) 0 p)
      (restrictionRank' : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
        ((RingedSpace.modulePullbackDerived (pullback.snd i₁' i₂).toShHom).obj E₂) 0 p)
      (localized : AlgebraicGeometry.BivariantClass δ
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
      (localized' : AlgebraicGeometry.BivariantClass δ
        (Over.homMk (j₂ ≫ i₂) : Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ X) (p : ℤ))
      (hlocalized : AlgebraicGeometry.BivariantClass.IsLocalizedExtension δ X
        (j₁ ≫ i₁') i₂ (p : ℤ) (LocalizedChern.EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined true p) localized)
      (hlocalized' : AlgebraicGeometry.BivariantClass.IsLocalizedExtension δ X
        i₁' (j₂ ≫ i₂) (p : ℤ)
        (LocalizedChern.EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk ((j₂ ≫ i₂) ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived j₂.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect j₂.toShHom E₂ perfect)
        (LocalizedChern.EnvelopeCaps.defined_pullback j₂ E₂ defined) true p) localized'),
      AlgebraicGeometry.BivariantClass.properPushforward δ
          (Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
            Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
          (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ)
          ((Over.homMk_eta
            ((Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
                Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom)) ≫
              (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X))
            (Eq.refl ((j₂ ≫ i₂) ≫ X.hom))) ▸ localized') = localized)

end AlgebraicGeometry
