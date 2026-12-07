module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesianDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperHypercovering

/-! # Étale cohomological descent for proper hypercoverings -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

/-- For a proper hypercovering, the derived unit of total étale augmentation is
invertible on bounded-below complexes with locally torsion cohomology sheaves. -/
theorem properPlusDerivedUnit_app_isIso (ha : IsProperHypercovering a)
    (K : DerivedCategory.Plus (Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) K) :
    IsIso ((EtaleDerived.plusDerivedUnit a).app K) :=
  sorry

/-- The derived unit is invertible after restriction to torsion cohomology. -/
theorem properPlusDerivedUnit_isIso (ha : IsProperHypercovering a) :
    IsIso (Functor.whiskerLeft
      (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).ι
      (EtaleDerived.plusDerivedUnit a)) :=
  (NatTrans.isIso_iff_isIso_app (Functor.whiskerLeft
    (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).ι
    (EtaleDerived.plusDerivedUnit a))).2
    (fun K ↦ properPlusDerivedUnit_app_isIso a ha K.obj K.property)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
