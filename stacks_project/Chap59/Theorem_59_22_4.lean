module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

/- Theorem 59.22.4 (1): scheme cohomology of a quasi-coherent module agrees with
cohomology of its associated additive sheaf on each of the five standard big sites. -/
@[stacks 03P2] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.cohomology_isomorphic_big_large :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
      (q : ℕ),
      IsIsomorphic
        ((Scheme.AssociatedModule.largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
        ((Scheme.AssociatedModule.largeBigSiteCohomologyFunctor τ S q).obj
          ⟨F, inferInstance⟩))

/- Theorem 59.22.4 (2): the small étale comparison uses the canonical
coefficient lift and standard Ext universe. -/
@[stacks 03P2] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.cohomology_isomorphic_small_large .etale :
    ∀ (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (q : ℕ),
      IsIsomorphic
        ((Scheme.AssociatedModule.largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
        ((Scheme.AssociatedModule.largeSmallSiteCohomologyFunctor .etale S q).obj
          ⟨F, inferInstance⟩))

/- Check the final maps and their normalization and linearity contracts,
in addition to their objectwise isomorphism consequences above. -/
#check Scheme.AssociatedModule.cohomologyComparison_big_large
#check Scheme.AssociatedModule.cohomologyComparison_small_large
#check Scheme.AssociatedModule.cohomologyIso_big_large
#check Scheme.AssociatedModule.cohomologyIso_small_large
#check Scheme.AssociatedModule.cohomologyIso_big_large_hom
#check Scheme.AssociatedModule.cohomologyIso_small_large_hom
#check Scheme.AssociatedModule.cohomologyComparison_big_large_isIso
#check Scheme.AssociatedModule.cohomologyComparison_small_large_isIso
#check Scheme.AssociatedModule.cohomologyComparison_big_large_zero
#check Scheme.AssociatedModule.cohomologyComparison_small_large_zero_etale
#check Scheme.AssociatedModule.cohomologyComparison_big_large_smul
#check Scheme.AssociatedModule.cohomologyComparison_small_large_smul
#check Scheme.AssociatedModule.cohomologyLinearComparison_big_large
#check Scheme.AssociatedModule.cohomologyLinearComparison_small_large
