module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Pullback
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Identity

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ChernClass.Derived

/-- A derived module represented by a bounded complex of finite locally free modules has
defined Chern classes. -/
theorem isDefined_of_boundedRepresentative
    {X : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (K : CochainComplex X.Modules ℤ)
    (hRep : IsIsomorphic (DerivedCategory.Q.obj K) E)
    (hK : SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree K) :
    IsDefined E := by
  rw [isDefined_iff]
  refine ⟨X, 𝟙 X, inferInstance, ?_⟩
  rw [RingedSpace.ModuleDerived.hasLocallyBoundedFiniteLocallyFreeRepresentative_iff]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · rcases hRep with ⟨e⟩
    exact ⟨e ≪≫ ((RingedSpace.modulePullbackDerived.idIso X.toRingedSpace).app E).symm⟩
  · obtain ⟨⟨a, b, ha, hb⟩, _⟩ :=
      (SheafOfModules.CochainComplex.isBoundedFiniteLocallyFree_iff K).mp hK
    exact RingedSpace.CochainComplex.isLocallyBoundedAbove_of_minus ⟨b, hb⟩
  · obtain ⟨⟨a, b, ha, hb⟩, _⟩ :=
      (SheafOfModules.CochainComplex.isBoundedFiniteLocallyFree_iff K).mp hK
    exact RingedSpace.CochainComplex.isLocallyBoundedBelow_of_plus ⟨a, ha⟩
  · exact (SheafOfModules.CochainComplex.isBoundedFiniteLocallyFree_iff K).mp hK |>.2

/-- A perfect derived module on a locally Noetherian scheme with quasi-compact irreducible
components has defined Chern classes. -/
theorem isDefined_of_compactComponents
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hPerfect : RingedSpace.ModuleDerived.IsPerfect E)
    (hComponents : ∀ Z : irreducibleComponents X, IsCompact (Z : Set X)) :
    IsDefined E := sorry

/-- A perfect derived module on a quasi-compact locally Noetherian scheme has defined
Chern classes. -/
theorem isDefined_of_compactSpace
    {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hPerfect : RingedSpace.ModuleDerived.IsPerfect E) :
    IsDefined E := by
  apply isDefined_of_compactComponents E hPerfect
  intro C
  exact IsCompact.of_isClosed_subset isCompact_univ
    (isClosed_of_mem_irreducibleComponents (C : Set X) C.2) (Set.subset_univ _)

/-- A derived module isomorphic to the derived pullback of an object with defined Chern
classes has defined Chern classes. -/
theorem isDefined_of_pullback
    {X X' : Scheme.{u}} (g : X ⟶ X')
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (E' : RingedSpace.ModuleDerived X'.toRingedSpace)
    (hDefined' : IsDefined E')
    (hPullback : IsIsomorphic
      ((RingedSpace.modulePullbackDerived g.toShHom).obj E') E) :
    IsDefined E := by
  rcases hPullback with ⟨e⟩
  exact CategoryTheory.ObjectProperty.prop_of_iso (defined X) e
    (IsDefined.pullback g hDefined')

end AlgebraicGeometry.ChernClass.Derived
