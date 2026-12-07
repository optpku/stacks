module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OpenRestriction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

universe u

/- Compatibility check of the promoted open-restriction comparison of compactly
supported pushforwards. -/
#check (AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.restrictionComparisons_eq :
  ∀ {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S}
    {i : U ⟶ X} [IsOpenImmersion i.hom.left] {f : X ⟶ Y}
    (P_g : AlgebraicGeometry.Scheme.Compactification.Of
      (Over.left Y.obj) (Over.mk f.hom.left))
    (A_g : AlgebraicGeometry.Scheme.DerivedQCoh.PlusRightAdjoint
      (AlgebraicGeometry.Scheme.Compactification.Of.ambientMorphism P_g)),
    ∃ (M : AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel i f P_g A_g)
      (composition :
        AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel.CompositionModel M),
      composition.comparison = M.comparison ∧
        ∀ (P : AlgebraicGeometry.Scheme.Compactification.Of
          (Over.left Y.obj) (Over.mk f.hom.left)),
          ∃ (compactification :
            AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel.FixedCompactificationModel M),
            compactification.compactification = P ∧
              compactification.comparison = M.comparison)

#check (AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel.CompositionModel.comparison_eq)
#check (AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel.FixedCompactificationModel.comparison_eq)

/- Identity-open normalization uses the canonical identity comparison of derived
pullback in the restricted-compactification model. -/
#check @AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.RestrictionModel.shriekRestrictionIso_id
