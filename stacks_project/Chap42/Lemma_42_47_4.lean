module

public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.4 (1): if a perfect complex `E` on `X` restricts to zero on `X₁`,
then proper pushforward of its localized Newton class from `X₂` is the ambient Newton
class of `E`. -/
@[stacks 0F9I]
#check (AlgebraicGeometry.LocalizedChern.properPushforward_localizedNewtonClass :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {X₁ X₂ : Scheme.{u}}
    (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (E : RingedSpace.ModuleDerived X.left.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X.left), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
    (restrictionZero : IsZero
      ((RingedSpace.modulePullbackDerived i₁.toShHom).obj E))
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived i₂.toShHom).obj E)
        (RingedSpace.modulePullbackDerived_isPerfect i₂.toShHom E perfect)
        (EnvelopeCaps.defined_pullback i₂ E defined) false p) localized),
    @BivariantClass.properPushforwardToTarget S _ δ _
        (Over.mk (i₂ ≫ X.hom)) X _ _
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X)
        (@AlgebraicGeometry.instIsProperOverHomMk X₂ X.left i₂
          ((IsClosedImmersion.iff_isProper_and_mono (f := i₂)).mp inferInstance).1
          S X.hom) (p : ℤ) localized = EnvelopeCaps.derivedClass δ classes E perfect defined false p)

/- Lemma 42.47.4 (2): if a perfect complex `E` on `X` restricts on `X₁` to a
degree-zero finite locally free module of rank less than `p`, then proper pushforward of
its localized Chern class from `X₂` is the ambient Chern class of `E`. -/
@[stacks 0F9I]
#check (AlgebraicGeometry.LocalizedChern.properPushforward_localizedChernClass :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {X₁ X₂ : Scheme.{u}}
    (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (E : RingedSpace.ModuleDerived X.left.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X.left), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
    (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived i₁.toShHom).obj E) 0 p)
    (localized : BivariantClass δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ))
    (hlocalized : BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        ((RingedSpace.modulePullbackDerived i₂.toShHom).obj E)
        (RingedSpace.modulePullbackDerived_isPerfect i₂.toShHom E perfect)
        (EnvelopeCaps.defined_pullback i₂ E defined) true p) localized),
    @BivariantClass.properPushforwardToTarget S _ δ _
        (Over.mk (i₂ ≫ X.hom)) X _ _
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X)
        (@AlgebraicGeometry.instIsProperOverHomMk X₂ X.left i₂
          ((IsClosedImmersion.iff_isProper_and_mono (f := i₂)).mp inferInstance).1
          S X.hom) (p : ℤ) localized = EnvelopeCaps.derivedClass δ classes E perfect defined true p)

end AlgebraicGeometry.LocalizedChern
