module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/- Proposition 35.9.3 (1): Scheme cohomology of a quasi-coherent module agrees with
cohomology of its associated additive sheaf on each of the five standard big sites. -/
@[stacks 03DW] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.cohomology_isomorphic_big_large :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
      (q : ℕ),
      IsIsomorphic
        ((largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
        ((largeBigSiteCohomologyFunctor τ S q).obj ⟨F, inferInstance⟩))

/- Proposition 35.9.3 (2): the two small sites use the same canonical
coefficient lift, with no extra low-universe Ext assumption. -/
@[stacks 03DW] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.cohomology_isomorphic_small_large :
    ∀ (σ : SmallStandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
      (q : ℕ),
      IsIsomorphic
        ((largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
        ((largeSmallSiteCohomologyFunctor σ S q).obj ⟨F, inferInstance⟩))

/- The small-Zariski clause also has a specified comparison at the native
coefficient universe, with no extra sheafification or Ext hypotheses. -/
@[stacks 03DW] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.cohomology_isomorphic_zariski :
    ∀ (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (q : ℕ),
      IsIsomorphic
        ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
          (Scheme.Modules.cohomology F q))
        ((Sheaf.functorH.{u, u} S.smallZariskiTopology q).obj
          ((SheafOfModules.toSheaf (smallStructureSheaf .zariski S)).obj
            (small .zariski S F))))

#check AlgebraicGeometry.Scheme.AssociatedModule.zariskiCohomologyComparison
#check AlgebraicGeometry.Scheme.AssociatedModule.zariskiCohomologyComparison_isIso
#check AlgebraicGeometry.Scheme.AssociatedModule.zariskiCohomologyComparison_zero
#check AlgebraicGeometry.Scheme.AssociatedModule.zariskiCohomologyComparison_smul

/- The seven lifted comparisons are specified maps, invertible in every
degree and normalized on sections in degree zero. Their linear maps use
the native action of global functions on the associated coefficient. -/
#check cohomologyComparison_big_large
#check cohomologyComparison_small_large
#check cohomologyIso_big_large
#check cohomologyIso_small_large
#check cohomologyIso_big_large_hom
#check cohomologyIso_small_large_hom
#check cohomologyComparison_big_large_isIso
#check cohomologyComparison_small_large_isIso
#check cohomologyComparison_big_large_zero
#check zariskiCohomologyComparisonLarge_zero
#check cohomologyComparison_small_large_zero_etale
#check cohomologyComparison_big_large_smul
#check cohomologyComparison_small_large_smul
#check cohomologyLinearComparison_big_large
#check cohomologyLinearComparison_small_large

end AlgebraicGeometry.Scheme.AssociatedModule
