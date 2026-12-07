module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.ChernClassCap
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry.ChowGroup

/-- The intrinsic values denoted by `c_j(E) ∩ α`, characterized by their zeroth
component, the projective-bundle relation, and vanishing above the rank of `E`. -/
structure ChernClassCap.{u}
    {S X : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k) where
  component : (j : ℕ) →
    @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction delta) inferInstance (k - j)
  component_zero :
    component 0 = @reindex X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction delta) inferInstance k (k - (0 : ℕ))
      (sub_zero k).symm
      (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction delta) inferInstance k alpha)
  projectiveBundleRelation :
    ∀ {P : Scheme.{u}} (pi : P ⟶ X)
      (hpi : Scheme.ProjectiveBundle.Representation pi E),
      ProjectiveBundle.ChernClassCapRelation delta p E r pi hpi k
        (fun j ↦ component (j : ℕ))
  component_eq_zero : ∀ j : ℕ, r < j → component j = 0

universe u

namespace ChernClassCap

/-- Build a Chern-class cap from its explicit components and their characterizing laws. -/
def ofComponents
    {S X : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k)
    (component : (j : ℕ) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction delta) inferInstance (k - j))
    (component_zero :
      component 0 = @reindex X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction delta) inferInstance k (k - (0 : ℕ))
        (sub_zero k).symm
        (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction delta) inferInstance k alpha))
    (projectiveBundleRelation :
      ∀ {P : Scheme.{u}} (pi : P ⟶ X)
        (hpi : Scheme.ProjectiveBundle.Representation pi E),
        ProjectiveBundle.ChernClassCapRelation delta p E r pi hpi k
          (fun j ↦ component (j : ℕ)))
    (component_eq_zero : ∀ j : ℕ, r < j → component j = 0) :
    ChernClassCap delta p E r k alpha :=
  { component := component
    component_zero := component_zero
    projectiveBundleRelation := projectiveBundleRelation
    component_eq_zero := component_eq_zero }

/-- The component family satisfies normalization, every projective-bundle relation,
and vanishing above the rank. -/
theorem spec
    {S X : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k)
    (c : ChernClassCap delta p E r k alpha) :
    c.component 0 = @reindex X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction delta) inferInstance k (k - (0 : ℕ))
        (sub_zero k).symm
        (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction delta) inferInstance k alpha) ∧
      (∀ {P : Scheme.{u}} (pi : P ⟶ X)
        (hpi : Scheme.ProjectiveBundle.Representation pi E),
        ProjectiveBundle.ChernClassCapRelation delta p E r pi hpi k
          (fun j ↦ c.component (j : ℕ))) ∧
      ∀ j : ℕ, r < j → c.component j = 0 :=
  ⟨c.component_zero, c.projectiveBundleRelation, c.component_eq_zero⟩

/-- Restricting an intrinsic cap to the rank range satisfies the common characterization. -/
theorem isChernClassCapValue
    {S X P : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k)
    (c : ChernClassCap delta p E r k alpha)
    (pi : P ⟶ X) (hpi : Scheme.ProjectiveBundle.Representation pi E) :
    ProjectiveBundle.IsChernClassCapValue delta p E r pi hpi k alpha
      (fun j ↦ c.component (j : ℕ)) :=
  ⟨c.component_zero, c.projectiveBundleRelation pi hpi⟩

/-- Chern-class caps satisfying the intrinsic projective-bundle characterization exist. -/
theorem nonempty
    {S X : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k) :
    Nonempty (ChernClassCap delta p E r k alpha) := sorry

/-- The intrinsic characterization makes the Chern-class cap independent of its realization. -/
theorem unique
    {S X : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (k : ℤ)
    (alpha : CycleGroup X (p.relativeDimensionFunction delta) k)
    (c d : ChernClassCap delta p E r k alpha) :
    c = d := sorry

end ChernClassCap

end AlgebraicGeometry.ChowGroup
