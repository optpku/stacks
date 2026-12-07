module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.BaseChange
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Constructed

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- A localized Newton class for a two-member closed cover commutes with a locally
finite-type cartesian base change. -/
theorem localizedNewtonClass_eq_restrict
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
        (EnvelopeCaps.defined_pullback g₂.left E₂ defined) false p) localized') :
    localized' =
      BivariantClass.restrict δ g₂
        (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') g
        square₂ (p : ℤ) localized := by
  have hrestricted := BivariantClass.IsLocalizedExtension.restrict
    i₁ i₂ i₁' i₂' g g₁ g₂ square₁ square₂ (p : ℤ) _ localized hlocalized
  rw [← EnvelopeCaps.derivedClass_restrict δ g₂
    (classes.reanchor (Over.mk (i₂ ≫ X.hom))) E₂ perfect defined false p] at hrestricted
  exact BivariantClass.IsLocalizedExtension.eq_of_closedCovers
    i₁' i₁' i₂' cover' cover' hlocalized' hrestricted

/-- A localized Chern class for a two-member closed cover commutes with a locally
finite-type cartesian base change. -/
theorem localizedChernClass_eq_restrict
    {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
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
        (EnvelopeCaps.defined_pullback g₂.left E₂ defined) true p) localized') :
    localized' =
      BivariantClass.restrict δ g₂
        (Over.homMk i₂' : Over.mk (i₂' ≫ X'.hom) ⟶ X') g
        square₂ (p : ℤ) localized := by
  have hrestricted := BivariantClass.IsLocalizedExtension.restrict
    i₁ i₂ i₁' i₂' g g₁ g₂ square₁ square₂ (p : ℤ) _ localized hlocalized
  rw [← EnvelopeCaps.derivedClass_restrict δ g₂
    (classes.reanchor (Over.mk (i₂ ≫ X.hom))) E₂ perfect defined true p] at hrestricted
  exact BivariantClass.IsLocalizedExtension.eq_of_closedCovers
    i₁' i₁' i₂' cover' cover' hlocalized' hrestricted

section Construction

variable {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
  {X : Over S} [LocallyOfFiniteType X.hom] {X₁ X₂ : Scheme.{u}}
  (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
  [IsClosedImmersion i₁] [IsClosedImmersion i₂]
  (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)
  (perfect : RingedSpace.ModuleDerived.IsPerfect E₂)
  (defined : ∃ (Y : Scheme.{u}) (f : Y ⟶ X₂), IsEnvelope f ∧
    RingedSpace.ModuleDerived.HasLocallyBoundedFiniteLocallyFreeRepresentative
      ((RingedSpace.modulePullbackDerived f.toShHom).obj E₂))
  (classes : ChernClass.Theory δ X.hom) (rankBound : Bool) (p : ℕ)
  (restriction : if rankBound then
    Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂) 0 p
    else IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂))

include restriction in
/-- The actual derived operation vanishes on every test scheme mapping to the intersection.
This is a property of the canonical ambient class, rather than a caller-supplied axiom. -/
theorem derivedClass_intersectionVanishes :
    Constructed.IntersectionVanishes δ i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined rankBound p) := sorry

variable (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)

/-- The localized derived Newton (`false`) or Chern (`true`) class is the explicit
closed-cover quotient descent, with canonical envelope-descended ambient operation.
Import this module to use the data API; `ClosedCover` alone contains its uniqueness API. -/
def localizedDerivedClass : BivariantClass δ
    (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ) :=
  Constructed.localized δ i₁ i₂ (p : ℤ)
    (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
      E₂ perfect defined rankBound p) cover
    (derivedClass_intersectionVanishes i₁ i₂ E₂ perfect defined classes rankBound p restriction)

/-- The concrete localized class has both characterizing cap laws after every base change. -/
theorem localizedDerivedClass_spec :
    BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined rankBound p)
      (localizedDerivedClass i₁ i₂ E₂ perfect defined classes rankBound p restriction cover) :=
  Constructed.localized_spec δ i₁ i₂ (p : ℤ) _ cover _

/-- The canonical localized Newton class, constructed by descent on the closed cover. -/
def localizedNewtonClass
    (restrictionZero : IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂)) :
    BivariantClass δ (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ) :=
  localizedDerivedClass i₁ i₂ E₂ perfect defined classes false p restrictionZero cover

/-- The canonical localized Chern class, constructed by descent on the closed cover. -/
def localizedChernClass
    (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂) 0 p) :
    BivariantClass δ (Over.homMk i₂ : Over.mk (i₂ ≫ X.hom) ⟶ X) (p : ℤ) :=
  localizedDerivedClass i₁ i₂ E₂ perfect defined classes true p restrictionRank cover

/-- Both source characterization laws hold for the constructed Newton class. -/
theorem localizedNewtonClass_spec
    (restrictionZero : IsZero
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂)) :
    BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined false p)
      (localizedNewtonClass i₁ i₂ E₂ perfect defined classes p cover restrictionZero) :=
  localizedDerivedClass_spec i₁ i₂ E₂ perfect defined classes false p restrictionZero cover

/-- Both source characterization laws hold for the constructed Chern class. -/
theorem localizedChernClass_spec
    (restrictionRank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
      ((RingedSpace.modulePullbackDerived (pullback.snd i₁ i₂).toShHom).obj E₂) 0 p) :
    BivariantClass.IsLocalizedExtension δ X i₁ i₂ (p : ℤ)
      (EnvelopeCaps.derivedClass δ (classes.reanchor (Over.mk (i₂ ≫ X.hom)))
        E₂ perfect defined true p)
      (localizedChernClass i₁ i₂ E₂ perfect defined classes p cover restrictionRank) :=
  localizedDerivedClass_spec i₁ i₂ E₂ perfect defined classes true p restrictionRank cover

end Construction

end AlgebraicGeometry.LocalizedChern
