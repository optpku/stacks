module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselization

import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

universe u v

@[expose] public section

/- Lemma 59.33.1: the stalk of the étale structure sheaf at a geometric point is identified with
the strict henselization of the local ring at its image. -/
@[stacks 04HX] #check
  (AlgebraicGeometry.Scheme.strictHenselization_iso_etaleStructureSheafStalk :
    ∀ (S : Scheme.{u}) (s : Scheme.GeometricPoint S)
      (Rsh : Type v) [CommRing Rsh]
      [Algebra (S.presheaf.stalk s.image) Rsh]
      [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh],
      Nonempty (Rsh ≃+*
        ((@Scheme.pointSmallEtale S s.K inferInstance
          (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber :
          (S.Etaleᵒᵖ ⥤ RingCat) ⥤ RingCat).obj
          (Scheme.Etale.Small.structureSheaf S).obj))

/- The source-specified separable closure is the one inside the geometric point field.
The canonical section-germ comparison uses an actual affine chart and its pointed
factorization.  The intrinsic existence statement above does not select it. -/
@[stacks 04HX "geometric residue embedding"] #check
  AlgebraicGeometry.Scheme.GeometricPoint.residueSeparableClosure_comp
@[stacks 04HX "section-germ comparison with the geometric residue coordinate"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.comparison
@[stacks 04HX "computation on pointed-etale stages"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.comparison_ι
@[stacks 04HX "compatibility in the geometric point field"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.evaluation_comp_comparison
@[stacks 04HX "invertibility of the specified section-germ comparison"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.comparison_bijective

/- The same pointed diagram now has an actual map to a supplied, coordinated
strict henselization.  These checks expose the chart-residue compatibility
hypothesis and the commutative comparison in the geometric point field. -/
@[stacks 04HX "pointed colimit to a coordinated strict henselization"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.strictHenselizationComparison
@[stacks 04HX "coordinated strict-henselization stage computation"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.strictHenselizationComparison_ι
@[stacks 04HX "both comparison legs respect the geometric residue embedding"] #check
  @AlgebraicGeometry.Scheme.GeometricPoint.EtaleStalkComparison.evaluation_comp_strictHenselizationComparison
