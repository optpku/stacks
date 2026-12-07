module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Associated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Associated modules and sequential inverse limits

This file constructs the canonical comparison from the associated module of a sequential inverse
limit to the quasicoherent coreflection of the inverse limit of the associated modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Module.Associated

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DerivedQCoh.Associated

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- The adjunct of the degree-zero image of the canonical map from the associated module of an
inverse limit to the inverse limit of the associated modules. -/
noncomputable def limitComparison (f : X ⟶ Spec (CommRingCat.of R))
    [Scheme.Hom.FinitePresentation f] (M : SequentialInverseSystem (ModuleCat.{u} R)) :
    single f (limit M) ⟶
      (DerivedQCoh.inclusionCoheratorOfIsLeftAdjoint X
        (@DerivedQCoh.inclusionIsLeftAdjoint X
          (Scheme.Hom.compactSpace_of_finitePresentation f)
          (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).obj
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
          (limit (M ⋙ functor (Scheme.Hom.globalSectionsMap f)))) :=
  (DerivedQCoh.inclusionCoheratorAdjunctionOfIsLeftAdjoint X
    (@DerivedQCoh.inclusionIsLeftAdjoint X
      (Scheme.Hom.compactSpace_of_finitePresentation f)
      (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).homEquiv
      (single f (limit M))
      ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
        (limit (M ⋙ functor (Scheme.Hom.globalSectionsMap f))))
      ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
        (limit.post M (functor (Scheme.Hom.globalSectionsMap f))))

/-- Under the inclusion–coreflector adjunction, `limitComparison f M` corresponds to the
degree-zero image of the canonical map from the associated module of the limit. -/
theorem limitComparison_adjunct (f : X ⟶ Spec (CommRingCat.of R))
    [Scheme.Hom.FinitePresentation f] (M : SequentialInverseSystem (ModuleCat.{u} R)) :
    ((DerivedQCoh.inclusionCoheratorAdjunctionOfIsLeftAdjoint X
      (@DerivedQCoh.inclusionIsLeftAdjoint X
        (Scheme.Hom.compactSpace_of_finitePresentation f)
        (Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f))).homEquiv
        (single f (limit M))
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
          (limit (M ⋙ functor (Scheme.Hom.globalSectionsMap f))))).symm
        (limitComparison f M) =
      (DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
        (limit.post M (functor (Scheme.Hom.globalSectionsMap f))) := by
  exact Equiv.symm_apply_apply _ _

/-- Transport of the actual associated-limit comparison to the specified Brown
adjunction preserves the degree-zero canonical comparison whose adjunct it is. -/
theorem limitComparison_brown (f : X ⟶ Spec (CommRingCat.of R))
    [Scheme.Hom.FinitePresentation f] (M : SequentialInverseSystem (ModuleCat.{u} R))
    {I : Type u} (G : I → Scheme.ModuleDerived.Quasicoherent X)
    (hcompact : ∀ i, IsCompactObject (G i)) (hgen : IsGeneratingFamily G) :
    letI : CompactSpace X := Scheme.Hom.compactSpace_of_finitePresentation f
    letI : QuasiSeparatedSpace X := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f
    limitComparison f M ≫
        (DerivedQCoh.inclusionRightAdjointIsoOfGeneratingFamily X G hcompact hgen).hom.app
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (M ⋙ functor (Scheme.Hom.globalSectionsMap f)))) =
      (DerivedQCoh.inclusionCoheratorAdjunctionOfGeneratingFamily X G hcompact hgen).homEquiv
        (single f (limit M))
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
          (limit (M ⋙ functor (Scheme.Hom.globalSectionsMap f))))
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
          (limit.post M (functor (Scheme.Hom.globalSectionsMap f)))) := by
  letI : CompactSpace X := Scheme.Hom.compactSpace_of_finitePresentation f
  letI : QuasiSeparatedSpace X := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f
  exact DerivedQCoh.inclusionRightAdjointIsoOfGeneratingFamily_homEquiv X G hcompact hgen _ _ _

/-- For a proper, flat, finitely presented morphism to an affine scheme and a sequential inverse
system of modules with epimorphic transitions, the associated-module limit comparison is an
isomorphism. -/
theorem limitComparison_isIso (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [IsProper f]
    [Scheme.Hom.FinitePresentation f] (M : SequentialInverseSystem (ModuleCat.{u} R))
    [∀ n : ℕ, Epi (SequentialInverseSystem.transitionMap M (Nat.le_succ n))] :
    IsIso (limitComparison f M) := sorry

end Scheme.DerivedQCoh.Associated
end AlgebraicGeometry
