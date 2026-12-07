module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OpenRestriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

universe u

/- Remark 48.32.7: in Situation 48.16.1, for an open immersion `i : U ⟶ X` and
`f : X ⟶ Y`, the restriction transformation `Rg_! (K|_U) ⟶ Rf_! K`, natural in
`K`, obtained from represented Hom agrees both with the construction through
`Rf_! ∘ Ri_!` and with the construction using any fixed compactification. -/
@[stacks 0G56]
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
