module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Single
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Shift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Cohomology.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.LeftDerived.Bounds
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules
open DerivedCategory.TStructure Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback inverts the cell augmentation when its input is already a cell model. -/
private theorem pullbackCellAugmentation_isIso {S : Scheme.{u}} {Y X : AlgebraicSpace S}
    (f : Y ⟶ X) (K : CochainComplex X.Modules ℤ) :
    IsIso ((Modules.CellModels.ordinaryPullbackCochain f).map
      (SheafOfModules.CellReplacement.augmentation
        (SheafOfModules.CellReplacement.model K))) := by
  let R := SheafOfModules.CellReplacement.functor (R := structureSheaf X)
  let ε := SheafOfModules.CellReplacement.augmentationNatTrans (R := structureSheaf X)
  let H := Modules.CellModels.ordinaryPullbackCochain f
  let M := Modules.CellModels.middleModel (𝟙 X) K
  let e : M ≅ R.obj K :=
    (NatIso.mapHomologicalComplex (Modules.pullbackIdIso X) (ComplexShape.up ℤ)).app (R.obj K) ≪≫
      (Functor.mapHomologicalComplexIdIso (Modules X) (ComplexShape.up ℤ)).app (R.obj K)
  have hM : IsIso (H.map (ε.app M)) := by
    haveI := Modules.CellModels.compositionComparison_quasiIso f (𝟙 X) K
    have hcomp : IsIso (DerivedCategory.Q.map
        (Modules.CellModels.compositionComparison f (𝟙 X) K)) := by infer_instance
    rw [Modules.CellModels.compositionComparison, Functor.map_comp] at hcomp
    exact (isIso_comp_right_iff _ _).mp hcomp
  have hn := congrArg H.map (ε.naturality e.hom)
  simp only [Functor.id_map, Functor.map_comp] at hn
  haveI := hM
  have hc : IsIso (H.map ((R.map e.hom)) ≫ H.map (ε.app (R.obj K))) := by
    rw [hn]
    infer_instance
  exact (isIso_comp_left_iff _ _).mp hc

set_option backward.isDefEq.respectTransparency false in
/-- The concrete cell resolutions make module pullback source-defined on every homotopy input. -/
instance pullbackEverywhereDefined {S : Scheme.{u}} {Y X : AlgebraicSpace S}
    (f : Y ⟶ X) :
    Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived (Modules.pullback f))
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  let q := HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)
  let R := SheafOfModules.CellReplacement.functor (R := structureSheaf X)
  let ε := SheafOfModules.CellReplacement.augmentationNatTrans (R := structureSheaf X)
  let H := Modules.CellModels.ordinaryPullbackCochain f
  apply Functor.LeftDerived.EverywhereDefined.of_subset
    (Functor.Homotopy.toDerived (Modules.pullback f))
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
    (fun K ↦ IsIso (H.map (ε.app K.as)))
  · intro K
    refine ⟨q.obj (R.obj K.as), q.map (ε.app K.as), ?_, ?_⟩
    · exact pullbackCellAugmentation_isIso f K.as
    · exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
        (SheafOfModules.CellReplacement.augmentation_quasiIso K.as)
  · intro K L α hK hL hα
    have hα' : QuasiIso α.out := by
      apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
      simpa only [HomotopyCategory.quotient_map_out] using hα
    have hR : IsIso (H.map (R.map α.out)) := by
      haveI := Modules.CellModels.pullbackModelMap_quasiIso f α.out hα'
      exact (show IsIso (DerivedCategory.Q.map
        (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (SheafOfModules.CellReplacement.modelMap α.out))) from inferInstance)
    haveI := hK
    haveI := hL
    haveI := hR
    have hn := congrArg H.map (ε.naturality α.out)
    simp only [Functor.id_map, Functor.map_comp] at hn
    have hc : IsIso (H.map (ε.app K.as) ≫ H.map α.out) := by
      rw [← hn]
      infer_instance
    have hi : IsIso (H.map α.out) := (isIso_comp_left_iff _ _).mp hc
    have hj : IsIso ((q ⋙ Functor.Homotopy.toDerived (Modules.pullback f)).map α.out) :=
      (NatIso.isIso_map_iff (Functor.Homotopy.cochainIso (Modules.pullback f)) α.out).mpr hi
    simpa only [Functor.comp_map, q, HomotopyCategory.quotient_map_out] using hj


/-- The unbounded comparison `f^* H^i(E) ⟶ H^i(Lf^* E)`. It is ordinary pullback of
`TruncGE.homologyIso.inv`, the lower-edge comparison on `τ_{≥ i} E`, and the inverse
left-derived lower-truncation homology identification. -/
def cohomologySheafPullbackComparison {Y X : AlgebraicSpace S} (f : Y ⟶ X)
    (E : ModuleDerived X) (i : ℤ) :
    (Modules.pullback f).obj (cohomologySheaf E i) ⟶
      cohomologySheaf ((pullback f).obj E) i :=
  (Modules.pullback f).map (DerivedCategory.TruncGE.homologyIso E i i le_rfl).inv ≫
    cohomologyPullbackComparison f ((t.truncGE i).obj E) i inferInstance inferInstance ≫
      (Functor.LeftDerived.Homotopy.TruncGE.homologyIso
        (Modules.pullback f) (pullback f)
        (ModuleDerived.pullbackCounit f)
        E i i le_rfl).inv

/-- `cohomologySheafPullbackComparison` is ordinary pullback of `TruncGE.homologyIso.inv`,
the lower-edge comparison on `τ_{≥ i} E`, and the inverse left-derived lower-truncation
homology identification. -/
theorem cohomologySheafPullbackComparison_eq {Y X : AlgebraicSpace S} (f : Y ⟶ X)
    (E : ModuleDerived X) (i : ℤ) :
    cohomologySheafPullbackComparison f E i =
      (Modules.pullback f).map (DerivedCategory.TruncGE.homologyIso E i i le_rfl).inv ≫
        cohomologyPullbackComparison f ((t.truncGE i).obj E) i inferInstance inferInstance ≫
          (Functor.LeftDerived.Homotopy.TruncGE.homologyIso
            (Modules.pullback f) (pullback f)
            (ModuleDerived.pullbackCounit f)
            E i i le_rfl).inv :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
