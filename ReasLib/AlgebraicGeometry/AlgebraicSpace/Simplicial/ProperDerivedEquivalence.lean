module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesianDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperCohomologicalDescent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperDescent

/-! # Bounded-below cartesian derived descent for proper hypercoverings

Total étale inverse image along a proper hypercovering identifies the bounded-below
derived category with torsion cohomology on the base with objects having cartesian torsion cohomology on the
simplicial algebraic space. Its quasi-inverse is total étale derived direct image.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

namespace EtaleDerived

/-- Inverse image preserves locally torsion cohomology and has cartesian cohomology. -/
theorem plusInverseImage_mem_cartesianTorsion
    (K : DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X))) :
    DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)
      ((plusInverseImage a).obj K.obj) := sorry

/-- Canonical inverse image restricted to torsion cohomology. -/
def plusCartesianTorsionFunctor :
    DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) ⥤
      DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U) :=
  (DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)).lift
    ((DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).ι ⋙
      plusInverseImage a)
    (plusInverseImage_mem_cartesianTorsion a)

/-- Proper descent sends cartesian torsion cohomology to torsion cohomology. -/
theorem plusDirectImage_mem_torsion (ha : IsProperHypercovering a)
    (K : DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)) :
    DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))
      ((plusDirectImage a).obj K.obj) := sorry

/-- Canonical derived direct image restricted to cartesian torsion cohomology. -/
def plusCartesianTorsionInverse (ha : IsProperHypercovering a) :
    DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U) ⥤
      DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) :=
  (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).lift
    ((DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)).ι ⋙
      plusDirectImage a)
    (plusDirectImage_mem_torsion a ha)

end EtaleDerived

theorem properPlusDerivedCounit_app_isIso (ha : IsProperHypercovering a)
    (K : DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)) :
    IsIso ((EtaleDerived.plusAdjunction a).counit.app K.obj) := sorry

theorem properPlusCartesianUnitIso_naturality (ha : IsProperHypercovering a)
    {K L : DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X))} (f : K ⟶ L) :
    (𝟭 (DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X)))).map f ≫ (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).homMk (Y := (EtaleDerived.plusCartesianTorsionFunctor a ⋙ EtaleDerived.plusCartesianTorsionInverse a ha).obj L) ((EtaleDerived.plusDerivedUnit a).app L.obj) =
      (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).homMk (Y := (EtaleDerived.plusCartesianTorsionFunctor a ⋙ EtaleDerived.plusCartesianTorsionInverse a ha).obj K) ((EtaleDerived.plusDerivedUnit a).app K.obj) ≫ (EtaleDerived.plusCartesianTorsionFunctor a ⋙ EtaleDerived.plusCartesianTorsionInverse a ha).map f := sorry

def properPlusCartesianUnitIso (ha : IsProperHypercovering a) :
    𝟭 (DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X))) ≅ EtaleDerived.plusCartesianTorsionFunctor a ⋙ EtaleDerived.plusCartesianTorsionInverse a ha :=
  NatIso.ofComponents
    (fun K ↦ (DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X))).isoMk
      (@asIso _ _ _ _ ((EtaleDerived.plusDerivedUnit a).app K.obj) (properPlusDerivedUnit_app_isIso a ha K.obj K.property)))
    (fun f ↦ properPlusCartesianUnitIso_naturality a ha f)

theorem properPlusCartesianUnitIso_hom_app (ha : IsProperHypercovering a)
    (K : DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X))) :
    ((properPlusCartesianUnitIso a ha).hom.app K).hom = (EtaleDerived.plusDerivedUnit a).app K.obj := rfl

theorem properPlusCartesianCounitIso_naturality (ha : IsProperHypercovering a)
    {K L : DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)} (f : K ⟶ L) :
    (EtaleDerived.plusCartesianTorsionInverse a ha ⋙ EtaleDerived.plusCartesianTorsionFunctor a).map f ≫ (DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)).homMk ((EtaleDerived.plusAdjunction a).counit.app L.obj) =
      (DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)).homMk ((EtaleDerived.plusAdjunction a).counit.app K.obj) ≫ (𝟭 (DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U))).map f := sorry

def properPlusCartesianCounitIso (ha : IsProperHypercovering a) :
    EtaleDerived.plusCartesianTorsionInverse a ha ⋙ EtaleDerived.plusCartesianTorsionFunctor a ≅ 𝟭 (DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)) :=
  NatIso.ofComponents
    (fun K ↦ (DerivedCategory.Plus.cohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)).isoMk
      (@asIso _ _ _ _ ((EtaleDerived.plusAdjunction a).counit.app K.obj) (properPlusDerivedCounit_app_isIso a ha K)))
    (fun f ↦ properPlusCartesianCounitIso_naturality a ha f)

theorem properPlusCartesianCounitIso_hom_app_hom (ha : IsProperHypercovering a)
    (K : DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U)) :
    ((properPlusCartesianCounitIso a ha).hom.app K).hom = (EtaleDerived.plusAdjunction a).counit.app K.obj := rfl

def properPlusCartesianEquivalence (ha : IsProperHypercovering a) :
    DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) ≌ DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U) :=
  CategoryTheory.Equivalence.mk (EtaleDerived.plusCartesianTorsionFunctor a) (EtaleDerived.plusCartesianTorsionInverse a ha)
    (properPlusCartesianUnitIso a ha) (properPlusCartesianCounitIso a ha)

theorem properPlusCartesianEquivalence_functor (ha : IsProperHypercovering a) :
    (properPlusCartesianEquivalence a ha).functor = EtaleDerived.plusCartesianTorsionFunctor a := rfl

theorem properPlusCartesianEquivalence_inverse (ha : IsProperHypercovering a) :
    (properPlusCartesianEquivalence a ha).inverse = EtaleDerived.plusCartesianTorsionInverse a ha := rfl

end AlgebraicGeometry.AlgebraicSpace.Simplicial
end
