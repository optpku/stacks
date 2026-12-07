module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.Pushforward
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- If a perfect complex restricts to zero on the first member of a set-theoretic closed
cover, the localized Newton class on the second member pushes forward to its ambient
Newton class. -/
theorem properPushforward_localizedNewtonClass
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
        (EnvelopeCaps.defined_pullback i₂ E defined) false p) localized) :
    @BivariantClass.properPushforwardToTarget S _ δ _
        (Over.mk (i₂ ≫ X.hom)) X _ _
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X)
        (@AlgebraicGeometry.instIsProperOverHomMk X₂ X.left i₂
          ((IsClosedImmersion.iff_isProper_and_mono (f := i₂)).mp inferInstance).1
          S X.hom) (p : ℤ) localized = EnvelopeCaps.derivedClass δ classes E perfect defined false p := by
  apply BivariantClass.IsLocalizedExtension.properPushforwardToTarget_eq
    i₁ i₂ cover hlocalized
  · exact (EnvelopeCaps.derivedClass_restrict δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) classes E
      perfect defined false p).symm
  · rw [← EnvelopeCaps.derivedClass_restrict δ
      (Over.homMk i₁ : Over.mk (i₁ ≫ X.hom) ⟶ X) classes E
      perfect defined false p]
    exact EnvelopeCaps.derivedClass_newton_vanishes δ
      (classes.reanchor (Over.mk (i₁ ≫ X.hom))) _
      (RingedSpace.modulePullbackDerived_isPerfect i₁.toShHom E perfect)
      (EnvelopeCaps.defined_pullback i₁ E defined) p restrictionZero

/-- If a perfect complex restricts on the first member of a set-theoretic closed cover to
a degree-zero vector bundle of rank below the specified degree, the localized Chern class
on the second member pushes forward to its ambient Chern class. -/
theorem properPushforward_localizedChernClass
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
        (EnvelopeCaps.defined_pullback i₂ E defined) true p) localized) :
    @BivariantClass.properPushforwardToTarget S _ δ _
        (Over.mk (i₂ ≫ X.hom)) X _ _
        (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X)
        (@AlgebraicGeometry.instIsProperOverHomMk X₂ X.left i₂
          ((IsClosedImmersion.iff_isProper_and_mono (f := i₂)).mp inferInstance).1
          S X.hom) (p : ℤ) localized = EnvelopeCaps.derivedClass δ classes E perfect defined true p := by
  apply BivariantClass.IsLocalizedExtension.properPushforwardToTarget_eq
    i₁ i₂ cover hlocalized
  · exact (EnvelopeCaps.derivedClass_restrict δ
      (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) classes E
      perfect defined true p).symm
  · rw [← EnvelopeCaps.derivedClass_restrict δ
      (Over.homMk i₁ : Over.mk (i₁ ≫ X.hom) ⟶ X) classes E
      perfect defined true p]
    exact EnvelopeCaps.derivedClass_chern_vanishes δ
      (classes.reanchor (Over.mk (i₁ ≫ X.hom))) _
      (RingedSpace.modulePullbackDerived_isPerfect i₁.toShHom E perfect)
      (EnvelopeCaps.defined_pullback i₁ E defined) p restrictionRank

end AlgebraicGeometry.LocalizedChern
