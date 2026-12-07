module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import Mathlib.Algebra.Homology.LocalCohomology

/-!
# Derived ideal-power torsion

The primary-component coreflector admits a K-injective total right-derived functor, which is
right adjoint to the derived inclusion of ideal-power-torsion modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

variable {A : Type u} [CommRing A]

/-- Ideal-power-torsion modules use the standard unbounded derived-category model. -/
@[reducible, instance]
noncomputable def hasDerivedCategory (I : Ideal A) : HasDerivedCategory (category I) :=
  HasDerivedCategory.standard (category I)

/-- The derived inclusion of ideal-power-torsion modules. -/
noncomputable abbrev derivedInclusion (I : Ideal A) :
    DerivedCategory (category I) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (exactInclusion I).obj.mapDerivedCategory

/-- The K-injective total right-derived primary-component functor `RΓ_I`. -/
noncomputable abbrev derivedTorsion (I : Ideal A) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (category I) :=
  Functor.RightDerived.KInjective.functor (coreflector I)

/-- The derived inclusion is left adjoint to the total right-derived primary-component
functor. -/
noncomputable def derivedAdjunction (I : Ideal A) :
    derivedInclusion I ⊣ derivedTorsion I :=
  CategoryTheory.Adjunction.Derived.KInjective.adjunction
    (exactInclusion I) (coreflector I) (adjunction I)

/-- For a finitely generated ideal, the derived inclusion is left adjoint to the total
right-derived primary-component functor. -/
noncomputable def derivedAdjunctionOfFG (I : Ideal A) (_ : I.FG) :
    derivedInclusion I ⊣ derivedTorsion I :=
  derivedAdjunction I

/--
Over a Noetherian ring, the cohomology of the canonical derived torsion functor on a
degree-zero module agrees functorially with Mathlib's Ext-colimit local cohomology.  The
functor-level statement records the naturality in the module, rather than only an
objectwise existence of an isomorphism.
-/
theorem derivedTorsion_homologyFunctor_isomorphic_localCohomology
    [IsNoetherianRing A] (I : Ideal A) (i : ℕ) :
    IsIsomorphic
      (ModuleCat.single0Functor ⋙ (derivedTorsion I) ⋙ (derivedInclusion I) ⋙
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i : ℤ)))
      (localCohomology I i) := sorry

/-- The corresponding degree-`i` cohomology modules are isomorphic on every degree-zero module. -/
theorem derivedTorsion_homology_isomorphic_localCohomology
    [IsNoetherianRing A] (I : Ideal A) (M : ModuleCat.{u} A) (i : ℕ) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i : ℤ)).obj
        ((derivedInclusion I).obj ((derivedTorsion I).obj (ModuleCat.single0 M))))
      ((localCohomology I i).obj M) := by
  rcases derivedTorsion_homologyFunctor_isomorphic_localCohomology I i with ⟨e⟩
  exact ⟨e.app M⟩

/-- The total right-derived primary-component functor is canonically a right adjoint. -/
instance derivedTorsionIsRightAdjoint (I : Ideal A) :
    (derivedTorsion I).IsRightAdjoint := sorry

/-- The Hom equivalence induced by the derived ideal-power-torsion adjunction. -/
noncomputable def homEquiv (I : Ideal A)
    (K : DerivedCategory (category I)) (L : DerivedCategory (ModuleCat.{u} A)) :
    ((derivedInclusion I).obj K ⟶ L) ≃ (K ⟶ (derivedTorsion I).obj L) :=
  (derivedAdjunction I).homEquiv K L

end CategoryTheory.ModuleCat.IdealPowerTorsion

end
