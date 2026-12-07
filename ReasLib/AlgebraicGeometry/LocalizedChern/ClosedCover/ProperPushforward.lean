module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover

/-!
# Proper pushforward for localized classes on closed covers

This file records the behavior of localized Newton and Chern bivariant classes when the
second member of a set-theoretic closed cover is replaced by a closed subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- For nested set-theoretic closed covers, proper pushforward of the localized Newton
class on the smaller second member is the localized Newton class on the larger member. -/
theorem properPushforward_restrictedLocalizedNewtonClass
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (localized' : BivariantClass δ
      (Over.homMk (j₂ ≫ i₂) : Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ X) (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X (j₁ ≫ i₁') i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined false p) localized)
    (hlocalized' : BivariantClass.IsLocalizedExtension δ X i₁' (j₂ ≫ i₂) (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk ((j₂ ≫ i₂) ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived j₂.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect j₂.toShHom E₂ perfect)
        (EnvelopeCaps.defined_pullback j₂ E₂ defined) false p) localized') :
    BivariantClass.properPushforward δ
        (Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
          Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ)
        ((Over.homMk_eta
          ((Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
              Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom)) ≫
            (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X))
          (Eq.refl ((j₂ ≫ i₂) ≫ X.hom))) ▸ localized') = localized := sorry

/-- For nested set-theoretic closed covers, proper pushforward of the localized Chern
class on the smaller second member is the localized Chern class on the larger member. -/
theorem properPushforward_restrictedLocalizedChernClass
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (localized' : BivariantClass δ
      (Over.homMk (j₂ ≫ i₂) : Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ X) (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X (j₁ ≫ i₁') i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined true p) localized)
    (hlocalized' : BivariantClass.IsLocalizedExtension δ X i₁' (j₂ ≫ i₂) (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk ((j₂ ≫ i₂) ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived j₂.toShHom).obj E₂)
        (RingedSpace.modulePullbackDerived_isPerfect j₂.toShHom E₂ perfect)
        (EnvelopeCaps.defined_pullback j₂ E₂ defined) true p) localized') :
    BivariantClass.properPushforward δ
        (Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
          Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ)
        ((Over.homMk_eta
          ((Over.homMk j₂ (Category.assoc j₂ i₂ X.hom).symm :
              Over.mk ((j₂ ≫ i₂) ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom)) ≫
            (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X))
          (Eq.refl ((j₂ ≫ i₂) ≫ X.hom))) ▸ localized') = localized := sorry

end AlgebraicGeometry.LocalizedChern
