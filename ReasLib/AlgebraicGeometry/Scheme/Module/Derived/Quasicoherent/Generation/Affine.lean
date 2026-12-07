module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Generation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal

/-!
# The affine structure sheaf generates

Transport the regular module generator along the specified affine derived equivalence.
The structure sheaf is the actual single complex on the unit module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The specified affine comparison sends the regular module to the structure sheaf.
The ambient identification uses exact functors on single complexes. -/
noncomputable def affineComparisonStructureSheafIso (A : CommRingCat.{u}) :
    (affineAssociatedComparison A).obj (CategoryTheory.ModuleCat.ringSingle A) ≅
      structureSheaf (Spec A) :=
  (ModuleDerived.quasicoherentProperty (Spec A)).fullyFaithfulι.preimageIso
    ((affineAssociatedComparisonInclusionIso A).app
        (CategoryTheory.ModuleCat.ringSingle A) ≪≫
      ((affineAssociatedExact A).obj.mapDerivedCategorySingleFunctor 0).app
        (ModuleCat.of A A) ≪≫
      (DerivedCategory.singleFunctor (Spec A).toRingedSpace.Modules 0).mapIso
        (tildeSelf (R := A)))

/-- The unit source used by the powered Koszul tower is the same specified
structure sheaf. The extension-of-single comparison supplies both maps. -/
noncomputable def affineUnitDerivedStructureSheafIso (A : CommRingCat.{u}) :
    RingedSpace.ModuleDerived.Koszul.affineUnitDerived A ≅
      (structureSheaf (Spec A)).obj :=
  (RingedSpace.ModuleDerived.Koszul.affineDerivedTilde A).mapIso
    (DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
        (ModuleCat.of A A) 0 0 rfl)) ≪≫
    ((tilde.functor A).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of A A) ≪≫
    (DerivedCategory.singleFunctor (Spec A).Modules 0).mapIso (tildeSelf (R := A))

/-- On an affine scheme, the specified structure sheaf weakly generates derived modules
with quasicoherent cohomology. No nonempty index or nonempty spectrum is required. -/
theorem affineStructureSheaf_isWeakGenerator (A : CommRingCat.{u}) :
    IsWeakGenerator (structureSheaf (Spec A)) := by
  let e := affineExplicitEquivalence A
  let F := e.functor
  have hF : F.CommShift ℤ := by
    change
      (((Equivalence.MapDerivedCategory.forwardExact
        (tildeEquiv.trans (QCoh.ringedSpaceEquivalence (Spec A)))).mapDerivedCategory) ⋙
        DerivedCategory.CohomologyIn.Comparison.functor
          (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).CommShift ℤ
    exact Functor.CommShift.comp _ _
  letI := hF
  intro E hE
  have hE' : ¬ IsZero (e.inverse.obj E) := by
    intro h
    exact hE ((F.map_isZero h).of_iso (e.counitIso.app E).symm)
  obtain ⟨n, g, hg⟩ := CategoryTheory.ModuleCat.ringSingle_isWeakGenerator hE'
  let t := (F.commShiftIso n).app (e.inverse.obj E) ≪≫
    (shiftFunctor _ n).mapIso (e.counitIso.app E)
  let s := affineComparisonStructureSheafIso A
  refine ⟨n, s.inv ≫ F.map g ≫ t.hom, ?_⟩
  intro h
  apply hg
  apply F.zero_of_map_zero g
  exact zero_of_comp_mono t.hom (zero_of_epi_comp s.inv h)

/-- Maps from the actual Koszul unit source to all target shifts detect zero
among affine derived modules with quasicoherent cohomology. -/
theorem isZero_of_affineUnitHom_subsingleton (A : CommRingCat.{u})
    (E : ModuleDerived.Quasicoherent (Spec A))
    (h : ∀ n : ℤ, Subsingleton
      (RingedSpace.ModuleDerived.Koszul.affineUnitDerived A ⟶ E.obj⟦n⟧)) :
    IsZero E := by
  by_contra hE
  obtain ⟨n, g, hg⟩ := affineStructureSheaf_isWeakGenerator A hE
  let ι := (ModuleDerived.quasicoherentProperty (Spec A)).ι
  let s := affineUnitDerivedStructureSheafIso A
  let t := (ι.commShiftIso n).app E
  have hz : s.hom ≫ ι.map g ≫ t.hom = 0 := (h n).elim _ _
  apply hg
  apply ι.map_injective
  rw [Functor.map_zero]
  exact zero_of_comp_mono t.hom (zero_of_epi_comp s.hom hz)

end AlgebraicGeometry.Scheme.DerivedQCoh
