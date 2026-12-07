module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian.Core
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.AffineQCoh
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward.Coproduct

/-!
# Abelian-valued derived global sections and preservation of coproducts

The constructions and comparisons are exported from `Abelian.Core`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ComplexShape

noncomputable section

universe u w

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/-! On `D_QCoh(𝒪_X)`, H⁰ of derived global sections preserves every coproduct
for which the source and target derived categories already provide that
coproduct. The explicit `HasColimitsOfShape` binders avoid claiming that
arbitrary larger-index coproducts exist. -/
theorem moduleDerivedGlobalSectionsAb_h0_preservesCoproducts_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    (I : Type w)
    [HasColimitsOfShape (Discrete I) (DerivedQCoh X)]
    [HasColimitsOfShape (Discrete I) (DerivedCategory AddCommGrpCat.{u})] :
    PreservesColimitsOfShape (Discrete I)
      (moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0) := by
  sorry

theorem moduleDerivedGlobalSectionsAb_preservesCoproductsOfAnySize
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    (I : Type w)
    [HasColimitsOfShape (Discrete I) (DerivedQCoh X)]
    [HasColimitsOfShape (Discrete I) (DerivedCategory AddCommGrpCat.{u})] :
    PreservesColimitsOfShape (Discrete I)
      (moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0) :=
  moduleDerivedGlobalSectionsAb_h0_preservesCoproducts_qcqs X I

end AlgebraicGeometry.AlgebraicSpace.Modules
