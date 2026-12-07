module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Reanchor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree.Pullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Vanishing
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace AlgebraicGeometry.ChernClass.Derived.EnvelopeCaps

/-- Existence of an envelope with a locally bounded finite locally free representative
is preserved by derived pullback along a morphism of schemes. -/
theorem defined_pullback {X X' : Scheme.{u}} (h : X' ⟶ X)
    (Q : RingedSpace.ModuleDerived X.toRingedSpace)
    (defined : IsChernDefined Q) :
    IsChernDefined ((RingedSpace.modulePullbackDerived h.toShHom).obj Q) := by
  rcases defined with ⟨Y, f, hf, K, hRep, hAbove, hBelow, hFree⟩
  refine ⟨pullback f h, pullback.snd f h, envelope_pullback f hf h,
    ChernClass.Complex.pullbackComplex (pullback.fst f h) K, ?_,
    ChernClass.Complex.pullbackComplex_isLocallyBoundedAbove _ K hAbove,
    ChernClass.Complex.pullbackComplex_isLocallyBoundedBelow _ K hBelow,
    ChernClass.Complex.pullbackComplex_isFiniteLocallyFree _ K hFree⟩
  exact ChernClass.Complex.pullbackComplex_represents_baseChange f h Q K
    hRep hAbove hBelow hFree

/-- The envelope-descended Newton and Chern operations commute with locally finite-type
restriction, using the pulled-back complex and the reanchored Chern-class theory. -/
theorem derivedClass_restrict
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X X' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    (h : X' ⟶ X) [LocallyOfFiniteType h.left]
    (classes : ChernClass.Theory δ X.hom)
    (Q : RingedSpace.ModuleDerived X.left.toRingedSpace)
    (perfect : RingedSpace.ModuleDerived.IsPerfect Q)
    (defined : IsChernDefined Q)
    (rankBound : Bool) (p : ℕ) :
    derivedClass δ (classes.reanchor X')
        ((RingedSpace.modulePullbackDerived h.left.toShHom).obj Q)
        (RingedSpace.modulePullbackDerived_isPerfect h.left.toShHom Q perfect)
        (defined_pullback h.left Q defined) rankBound p =
      BivariantClass.restrict δ h (𝟙 X') h IsPullback.of_id_snd (p : ℤ)
        (derivedClass δ classes Q perfect defined rankBound p) := sorry

section Properties

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
  {X : Over S} [LocallyOfFiniteType X.hom] (classes : ChernClass.Theory δ X.hom)
  (E : RingedSpace.ModuleDerived X.left.toRingedSpace)
  (perfect : RingedSpace.ModuleDerived.IsPerfect E)
  (defined : IsChernDefined E)

/-- The Newton operation of the zero derived object vanishes, including in degree zero. -/
theorem derivedClass_newton_vanishes (p : ℕ) (zero : IsZero E) :
    BivariantClass.Vanishes δ (derivedClass δ classes E perfect defined false p) := sorry

/-- A degree-zero vector bundle has no Chern component above its pointwise rank. -/
theorem derivedClass_chern_vanishes (p : ℕ)
    (rank : Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree E 0 p) :
    BivariantClass.Vanishes δ (derivedClass δ classes E perfect defined true p) := sorry

/-- Both envelope-descended operations commute with every homogeneous bivariant class. -/
theorem derivedClass_commute (rankBound : Bool) (p : ℕ)
    {Y : Over S} [LocallyOfFiniteType Y.hom]
    (g : Y ⟶ X) [LocallyOfFiniteType g.left] (q : ℤ) (c : BivariantClass δ g q) :
    BivariantClass.Commute δ g (𝟙 X) c
      (derivedClass δ classes E perfect defined rankBound p) := sorry

end Properties

end AlgebraicGeometry.ChernClass.Derived.EnvelopeCaps

namespace AlgebraicGeometry
namespace ChernClass
namespace Derived
namespace IsDefined

/-- Definedness of derived Chern classes is preserved by derived pullback. -/
theorem pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : RingedSpace.ModuleDerived Y.toRingedSpace} (defined : IsDefined E) :
    IsDefined ((RingedSpace.modulePullbackDerived f.toShHom).obj E) := EnvelopeCaps.defined_pullback f E defined

end IsDefined
end Derived
end ChernClass
end AlgebraicGeometry

/-! Definitionally equal compatibility names for existing chapter facades. -/

namespace AlgebraicGeometry.LocalizedChern.EnvelopeCaps

export ChernClass.Derived.EnvelopeCaps
  (defined_pullback derivedClass_restrict derivedClass_newton_vanishes derivedClass_chern_vanishes derivedClass_commute)

end AlgebraicGeometry.LocalizedChern.EnvelopeCaps
