module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.AffineQCoh

/-!
# The absolute affine comparison

This file records the comparison from the exact affine model to the
abelian-valued derived global-sections functor.  The comparison is the
specified affine model comparison followed by the existing coefficient
forgetful comparison, and then the inverse of the specified
`A`-linear/abelian comparison.  In particular, no absolute spectrum or
auxiliary choice of a quasi-inverse is introduced here.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-- The specified absolute comparison of the affine exact model with
abelian-valued derived global sections. -/
def affineGlobalSectionsAbsoluteComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSectionsAbModel X ≅ Modules.moduleDerivedQCohGlobalSectionsAb X :=
  affineGlobalSectionsAbModelIso X

/-- Component formula for the absolute comparison.  Its three factors are
the affine model comparison, derived coefficient-forget, and the inverse of
the fixed linear/abelian comparison. -/
theorem affineGlobalSectionsAbsoluteComparison_hom_app {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (E : DerivedQCoh X) :
    (affineGlobalSectionsAbsoluteComparison X).hom.app E =
      (ModuleCat.forgetDerived (globalSectionsRing X)).map
          ((affineGlobalSectionsModelComparison X).app E) ≫
        (Modules.moduleDerivedGlobalSectionsAbIso X).inv.app E.obj :=
  affineGlobalSectionsAbModelIso_hom_app X E

/-- The absolute comparison is natural on every derived QCoh morphism. -/
@[reassoc]
theorem affineGlobalSectionsAbsoluteComparison_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {E F : DerivedQCoh X} (f : E ⟶ F) :
    (affineGlobalSectionsAbModel X).map f ≫
        (affineGlobalSectionsAbsoluteComparison X).hom.app F =
      (affineGlobalSectionsAbsoluteComparison X).hom.app E ≫
        (Modules.moduleDerivedQCohGlobalSectionsAb X).map f :=
  (affineGlobalSectionsAbsoluteComparison X).hom.naturality f

/-- The unit used by the abelian-valued derived sections is the specified
forgetful unit; this is the unit compatibility of the absolute comparison. -/
@[reassoc]
theorem affineGlobalSectionsAbsoluteComparison_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    Modules.moduleDerivedGlobalSectionsAb.unit X ≫
        whiskerLeft DerivedCategory.Q
          (Modules.moduleDerivedGlobalSectionsAbIso X).hom =
      Modules.moduleDerivedGlobalSectionsAbForgetUnit X :=
  Modules.moduleDerivedGlobalSectionsAbComparison_unit X

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

