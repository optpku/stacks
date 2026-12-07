module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.BaseChange

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.3 (1): the localized Newton class constructed after a locally finite-type
base change is the bivariant restriction of the original localized Newton class. -/
@[stacks 0GUG]
#check (AlgebraicGeometry.LocalizedChern.localizedNewtonClass_eq_restrict :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X X' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    {X₁ X₂ X₁' X₂' : Scheme.{u}}
    (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    (i₁' : X₁' ⟶ X'.left) (i₂' : X₂' ⟶ X'.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsClosedImmersion i₁'] [IsClosedImmersion i₂']
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (cover' : Set.range i₁'.base ∪ Set.range i₂'.base = Set.univ)
    (g : X' ⟶ X) [LocallyOfFiniteType g.left]
    (g₁ : Over.mk (i₁' ≫ X'.hom) ⟶ Over.mk (i₁ ≫ X.hom))
    (g₂ : Over.mk (i₂' ≫ X'.hom) ⟶ Over.mk (i₂ ≫ X.hom))
    [LocallyOfFiniteType g₁.left] [LocallyOfFiniteType g₂.left]
    (square₁ : IsPullback g₁.left i₁' i₁ g.left)
    (square₂ : IsPullback g₂.left
      (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X').left
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X).left g.left)
    (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom)
    (p : ℕ)
    (restrictionZero : IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂))
    (restrictionZero' : IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁' i₂').toShHom).obj
        ((RingedSpace.modulePullbackDerived g₂.left.toShHom).obj E₂)))
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (localized' : BivariantClass δ
      (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined false p) localized)
    (hlocalized' : BivariantClass.IsLocalizedExtension δ X' i₁' i₂' (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂' ≫ X'.hom)))
        ((RingedSpace.modulePullbackDerived g₂.left.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect g₂.left.toShHom E₂ perfect)
        (EnvelopeCaps.defined_pullback g₂.left E₂ defined) false p) localized'),
    localized' =
      BivariantClass.restrict δ g₂
        (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') g
        square₂ (p : ℤ) localized)

/- Lemma 42.47.3 (2): the localized Chern class constructed after a locally finite-type
base change is the bivariant restriction of the original localized Chern class. -/
@[stacks 0GUG]
#check (AlgebraicGeometry.LocalizedChern.localizedChernClass_eq_restrict :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X X' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    {X₁ X₂ X₁' X₂' : Scheme.{u}}
    (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    (i₁' : X₁' ⟶ X'.left) (i₂' : X₂' ⟶ X'.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsClosedImmersion i₁'] [IsClosedImmersion i₂']
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (cover' : Set.range i₁'.base ∪ Set.range i₂'.base = Set.univ)
    (g : X' ⟶ X) [LocallyOfFiniteType g.left]
    (g₁ : Over.mk (i₁' ≫ X'.hom) ⟶ Over.mk (i₁ ≫ X.hom))
    (g₂ : Over.mk (i₂' ≫ X'.hom) ⟶ Over.mk (i₂ ≫ X.hom))
    [LocallyOfFiniteType g₁.left] [LocallyOfFiniteType g₂.left]
    (square₁ : IsPullback g₁.left i₁' i₁ g.left)
    (square₂ : IsPullback g₂.left
      (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X').left
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X).left g.left)
    (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom)
    (p : ℕ)
    (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂) 0 p)
    (restrictionRank' : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁' i₂').toShHom).obj
        ((RingedSpace.modulePullbackDerived g₂.left.toShHom).obj E₂)) 0 p)
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (localized' : BivariantClass δ
      (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined true p) localized)
    (hlocalized' : BivariantClass.IsLocalizedExtension δ X' i₁' i₂' (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂' ≫ X'.hom)))
        ((RingedSpace.modulePullbackDerived g₂.left.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect g₂.left.toShHom E₂ perfect)
        (EnvelopeCaps.defined_pullback g₂.left E₂ defined) true p) localized'),
    localized' =
      BivariantClass.restrict δ g₂
        (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') g
        square₂ (p : ℤ) localized)

end AlgebraicGeometry.LocalizedChern
