module

public import stacks_project.Chap42.Lemma_42_35_3_Vanishing
public import stacks_project.Chap42.Lemma_42_47_1_LocalizedClass
public import stacks_project.Chap42.Situation_42_50_1_LocalizedChern
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.1 (1): if a perfect complex on the second member of a set-theoretic closed
cover restricts to zero on the intersection, then it has a unique localized Newton
bivariant class characterized on both cover components after every locally finite-type
base change. -/
@[stacks 0F9H]
#check (AlgebraicGeometry.LocalizedChern.existsUniqueLocalizedNewtonClass :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom]
    {X₁ X₂ : Scheme.{u}} (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
    (restrictionZero : IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂)),
    ∃! localized : BivariantClass δ
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ),
      BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
        (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined false p) localized)

/- Lemma 42.47.1 (2): if the restriction of a perfect complex on the second member of a
set-theoretic closed cover is a degree-zero vector bundle of pointwise rank less than `p`,
then it has a unique localized Chern bivariant class characterized on both cover components
after every locally finite-type base change. -/
@[stacks 0F9H]
#check (AlgebraicGeometry.LocalizedChern.existsUniqueLocalizedChernClass :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom]
    {X₁ X₂ : Scheme.{u}} (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
    (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
      RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
        ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
    (classes : ChernClass.Theory δ X.hom) (p : ℕ)
    (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂) 0 p),
    ∃! localized : BivariantClass δ
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ),
      BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
        (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined true p) localized)

end AlgebraicGeometry.LocalizedChern
