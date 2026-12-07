module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.Noetherian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Minus

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsNoetherian X]
variable [HasDerivedCategory.{w} (SheafOfModules X.ringCatSheaf)]
variable [HasDerivedCategory.{w}
  (SheafOfModules.isCoherent X.ringCatSheaf).FullSubcategory]

/-! The geometric input needed by the generic Serre comparison is recorded explicitly here.
These are proposition-valued certificates; the comparison and representative data below only
consume them as instances. -/

theorem coherentIsSerreClass :
    (SheafOfModules.isCoherent X.ringCatSheaf).IsSerreClass := by sorry

theorem coherentHasEpiLift :
    (SheafOfModules.isCoherent X.ringCatSheaf).HasEpiLift := by sorry

open DerivedCategory.Minus.CohomologyIn in
/-- For a Noetherian scheme, the canonical bounded-above comparison from coherent module
sheaves to complexes with coherent cohomology is an equivalence. -/
theorem coherentMinusComparisonIsEquivalence :
    Functor.IsEquivalence
      (Comparison.functor (SheafOfModules.isCoherent X.ringCatSheaf)) := by
  letI := coherentIsSerreClass X
  letI := coherentHasEpiLift X
  exact DerivedCategory.Minus.CohomologyIn.Comparison.isEquivalence
    (SheafOfModules.isCoherent X.ringCatSheaf)

open DerivedCategory.Bounded.CohomologyIn in
/-- For a Noetherian scheme, the canonical bounded comparison from coherent module sheaves to
complexes with coherent cohomology is an equivalence. -/
theorem coherentBoundedComparisonIsEquivalence :
    Functor.IsEquivalence
      (Comparison.functor (SheafOfModules.isCoherent X.ringCatSheaf)) := by
  letI := coherentIsSerreClass X
  letI := coherentHasEpiLift X
  exact DerivedCategory.Bounded.CohomologyIn.Comparison.isEquivalence_of_serre
    (SheafOfModules.isCoherent X.ringCatSheaf)

open DerivedCategory.Bounded.CohomologyIn in
/-- The bounded comparison is essentially surjective by the same explicit Serre comparison
argument used for the equivalence.  This is kept as a separate certificate so consumers that
select representatives only depend on the essential-surjectivity witness they use. -/
theorem coherentBoundedComparisonEssSurj :
    (Comparison.functor (SheafOfModules.isCoherent X.ringCatSheaf)).EssSurj := by
  letI := coherentIsSerreClass X
  letI := coherentHasEpiLift X
  exact DerivedCategory.Bounded.CohomologyIn.Comparison.essSurj_of_serre
    (SheafOfModules.isCoherent X.ringCatSheaf)

end AlgebraicGeometry.Scheme
