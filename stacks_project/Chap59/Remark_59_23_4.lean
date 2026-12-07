module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/- Remark 59.23.4 (1): structure-sheaf cohomology on the big fppf
site, represented using the canonical coefficient lift. -/
@[stacks 03P6] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.structureSheaf_cohomology_isomorphic_big_large .fppf :
    ∀ (X : Scheme.{u}) (p : ℕ),
      IsIsomorphic
        ((Scheme.AssociatedModule.largeSchemeCohomologyFunctor X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩)
        ((Scheme.AssociatedModule.largeBigSiteCohomologyFunctor .fppf X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩))

/- Remark 59.23.4 (2): structure-sheaf cohomology on the big etale
site, represented using the canonical coefficient lift. -/
@[stacks 03P6] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.structureSheaf_cohomology_isomorphic_big_large .etale :
    ∀ (X : Scheme.{u}) (p : ℕ),
      IsIsomorphic
        ((Scheme.AssociatedModule.largeSchemeCohomologyFunctor X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩)
        ((Scheme.AssociatedModule.largeBigSiteCohomologyFunctor .etale X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩))

/- Remark 59.23.4 (3): structure-sheaf cohomology on the big zariski
site, represented using the canonical coefficient lift. -/
@[stacks 03P6] #check
  (AlgebraicGeometry.Scheme.AssociatedModule.structureSheaf_cohomology_isomorphic_big_large .zariski :
    ∀ (X : Scheme.{u}) (p : ℕ),
      IsIsomorphic
        ((Scheme.AssociatedModule.largeSchemeCohomologyFunctor X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩)
        ((Scheme.AssociatedModule.largeBigSiteCohomologyFunctor .zariski X p).obj
          ⟨(SheafOfModules.unit X.ringCatSheaf : X.Modules), inferInstance⟩))

/- The structure-sheaf specializations inherit the specified final map,
its invertibility, its degree-zero section formula and its native linearity. -/
#check AssociatedModule.cohomologyIso_big_large .fppf
#check AssociatedModule.cohomologyIso_big_large .etale
#check AssociatedModule.cohomologyIso_big_large .zariski
#check AssociatedModule.cohomologyComparison_big_large_isIso .fppf
#check AssociatedModule.cohomologyComparison_big_large_isIso .etale
#check AssociatedModule.cohomologyComparison_big_large_isIso .zariski
#check AssociatedModule.cohomologyComparison_big_large_zero .fppf
#check AssociatedModule.cohomologyComparison_big_large_zero .etale
#check AssociatedModule.cohomologyComparison_big_large_zero .zariski
#check AssociatedModule.cohomologyLinearComparison_big_large .fppf
#check AssociatedModule.cohomologyLinearComparison_big_large .etale
#check AssociatedModule.cohomologyLinearComparison_big_large .zariski

end AlgebraicGeometry.Scheme
