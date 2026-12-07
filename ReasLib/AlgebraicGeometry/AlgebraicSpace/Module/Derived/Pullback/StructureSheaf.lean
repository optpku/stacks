module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Single
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules
open DerivedCategory.TStructure Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The reverse comparison `Lf^* 𝒪_X[0] ⟶ 𝒪_Y[0]` of derived pullback of the structure sheaf. -/
def structureSheafDerivedPullbackCounit {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    (pullback f).obj (structureSheafDerived X) ⟶ structureSheafDerived Y :=
  singlePullbackComparison f (SheafOfModules.unit (structureSheaf X)) 0 ≫
    (DerivedCategory.singleFunctor (Modules Y) 0).map (IdealSubobject.pullbackUnit f)

/-- Derived pullback of the structure sheaf in degree zero is bounded below by zero. -/
instance instIsGE_pullback_structureSheafDerived {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    ((pullback f).obj (structureSheafDerived X)).IsGE 0 := sorry

/-- The free local generator corresponding to the unit section `1` of the structure sheaf. -/
def structureSheafDerivedPullbackGenerator (X : AlgebraicSpace S) :
    SheafOfModules.unit (structureSheaf X) ⟶
      SheafOfModules.LocalPresentation.cover (SheafOfModules.unit (structureSheaf X)) :=
  let M := SheafOfModules.unit (structureSheaf X)
  let η := (SheafOfModules.LocalPresentation.coverAdjunction (R := structureSheaf X)).unit.app
    (M.val.presheaf ⋙ forget AddCommGrpCat)
  (SheafOfModules.LocalPresentation.cover M).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk (fun U ↦ η.app U (1 : (structureSheaf X).obj.obj U)) (by
      intro U V h
      have hh := ConcreteCategory.congr_hom (η.naturality h) (1 : (structureSheaf X).obj.obj U)
      change η.app V ((structureSheaf X).obj.map h (1 : (structureSheaf X).obj.obj U)) =
        (SheafOfModules.LocalPresentation.cover M).val.map h
          (η.app U (1 : (structureSheaf X).obj.obj U)) at hh
      rw [map_one] at hh
      exact hh.symm))

/-- The chosen unit generator augments to the identity of the structure module. -/
theorem structureSheafDerivedPullbackGenerator_augmentation (X : AlgebraicSpace S) :
    structureSheafDerivedPullbackGenerator X ≫
      SheafOfModules.LocalPresentation.coverπ (SheafOfModules.unit (structureSheaf X)) =
        𝟙 _ := by
  let M := SheafOfModules.unit (structureSheaf X)
  let A := SheafOfModules.LocalPresentation.coverAdjunction (R := structureSheaf X)
  apply M.unitHomEquiv.injective
  rw [SheafOfModules.unitHomEquiv_comp_apply]
  dsimp only [structureSheafDerivedPullbackGenerator]
  rw [Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro U
  let P := M.val.presheaf ⋙ forget AddCommGrpCat
  have h := ConcreteCategory.congr_hom
    (congrArg (fun α : P ⟶ P ↦ α.app U) (A.right_triangle_components M))
    (1 : (structureSheaf X).obj.obj U)
  dsimp [A, M, P, SheafOfModules.LocalPresentation.coverπ] at h ⊢
  exact h

/-- The unit generator in the pulled-back cell model, prior to taking its homology class. -/
def structureSheafDerivedPullbackCycle {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    SheafOfModules.unit (structureSheaf Y) ⟶
      (SinglePullback.pulledModel f (SheafOfModules.unit (structureSheaf X)) 0).X 0 :=
  structureModulePullbackInv f ≫
    (Modules.pullback f).map (structureSheafDerivedPullbackGenerator X) ≫
    (Modules.pullback f).map
      (SinglePullback.cellGeneratorMap (SheafOfModules.unit (structureSheaf X)) 0)

/-- The displayed unit generator is a cycle because its first-stage boundary is zero. -/
theorem structureSheafDerivedPullbackCycle_cycle {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerivedPullbackCycle f ≫
      (SinglePullback.pulledModel f (SheafOfModules.unit (structureSheaf X)) 0).d 0 1 = 0 := by
  dsimp only [structureSheafDerivedPullbackCycle]
  rw [Category.assoc, Category.assoc]
  change _ ≫ _ ≫ ((Modules.pullback f).map
    (SinglePullback.cellGeneratorMap (SheafOfModules.unit (structureSheaf X)) 0) ≫
    (SinglePullback.pulledModel f (SheafOfModules.unit (structureSheaf X)) 0).d 0 (0 + 1)) = 0
  rw [SinglePullback.pulledGenerator_cycle, comp_zero, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Augmentation of the displayed cycle is the ordinary structure-module unit. -/
theorem structureSheafDerivedPullbackCycle_augmentation {Y X : AlgebraicSpace S}
    (f : Y ⟶ X) :
    structureSheafDerivedPullbackCycle f ≫
      (Modules.pullback f).map
        ((SheafOfModules.CellReplacement.augmentation
          (SinglePullback.input (SheafOfModules.unit (structureSheaf X)) 0)).f 0) =
      structureModulePullbackInv f ≫
        (Modules.pullback f).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (SheafOfModules.unit (structureSheaf X))).inv := by
  calc
    _ = structureModulePullbackInv f ≫ (Modules.pullback f).map
        (structureSheafDerivedPullbackGenerator X ≫
          SinglePullback.cellGeneratorMap (SheafOfModules.unit (structureSheaf X)) 0 ≫
          (SheafOfModules.CellReplacement.augmentation
            (SinglePullback.input (SheafOfModules.unit (structureSheaf X)) 0)).f 0) := by
      simp only [structureSheafDerivedPullbackCycle, Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [SinglePullback.cellGeneratorMap_augmentation, ← Category.assoc,
        structureSheafDerivedPullbackGenerator_augmentation, Category.id_comp]

/-- The actual single-complex map supplied by the displayed unit cycle. -/
def structureSheafDerivedPullbackCochain {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    (CochainComplex.singleFunctor Y.Modules 0).obj (SheafOfModules.unit (structureSheaf Y)) ⟶
      SinglePullback.pulledModel f (SheafOfModules.unit (structureSheaf X)) 0 :=
  HomologicalComplex.mkHomFromSingle (structureSheafDerivedPullbackCycle f) (by
    intro k hk
    have : k = 1 := by simpa using hk.symm
    subst k
    exact structureSheafDerivedPullbackCycle_cycle f)

set_option backward.isDefEq.respectTransparency false in
/-- The displayed cochain generator augments to the ordinary structure-module unit. -/
theorem structureSheafDerivedPullbackCochain_augmentation {Y X : AlgebraicSpace S}
    (f : Y ⟶ X) :
    structureSheafDerivedPullbackCochain f ≫
      ((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SheafOfModules.CellReplacement.augmentation
          (SinglePullback.input (SheafOfModules.unit (structureSheaf X)) 0)) ≫
      (HomologicalComplex.singleMapHomologicalComplex (Modules.pullback f)
        (ComplexShape.up ℤ) 0).hom.app (SheafOfModules.unit (structureSheaf X)) =
      (CochainComplex.singleFunctor (Modules Y) 0).map (structureModulePullbackInv f) := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, structureSheafDerivedPullbackCochain,
    HomologicalComplex.mkHomFromSingle_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    Category.assoc]
  rw [← Category.assoc (structureSheafDerivedPullbackCycle f),
    structureSheafDerivedPullbackCycle_augmentation]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
    (structureModulePullbackInv f)).symm

/-- The structure-sheaf unit obtained by localizing its displayed unit cycle in the
canonical pulled-back cell model. -/
def structureSheafDerivedPullbackUnit {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerived Y ⟶ (pullback f).obj (structureSheafDerived X) :=
  (DerivedCategory.singleFunctorIsoCompQ (Modules Y) 0).hom.app _ ≫
    DerivedCategory.Q.map (structureSheafDerivedPullbackCochain f) ≫
    ((Modules.CellModels.pullbackUsingCells_fac f).app
      (SinglePullback.input (SheafOfModules.unit (structureSheaf X)) 0)).inv ≫
    (pullback f).map
      ((DerivedCategory.singleFunctorIsoCompQ (Modules X) 0).inv.app _)


/-- `structureSheafDerivedPullbackUnit` is `singleFunctor` of `structureModulePullbackInv`
followed by the inverse single-sheaf homology comparison and
`lowerCohomologyInclusion`. -/
theorem structureSheafDerivedPullbackUnit_eq {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerivedPullbackUnit f =
      (DerivedCategory.singleFunctor (Modules Y) 0).map
          (structureModulePullbackInv f ≫
            inv (singlePullbackHomologyComparison f
              (SheafOfModules.unit (structureSheaf X)) 0)) ≫
        lowerCohomologyInclusion ((pullback f).obj (structureSheafDerived X)) 0
          inferInstance :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The structure-sheaf derived pullback unit followed by its counit is the identity. -/
theorem structureSheafDerivedPullbackUnit_hom_inv_id {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerivedPullbackUnit f ≫ structureSheafDerivedPullbackCounit f =
      𝟙 (structureSheafDerived Y) := by
  let e := Modules.CellModels.pullbackUsingCells_fac f
  let K := SinglePullback.input (SheafOfModules.unit (structureSheaf X)) 0
  have hcancel : (e.app K).inv ≫ e.hom.app K = 𝟙 _ :=
    (e.app K).inv_hom_id
  have hcancel_assoc {T : ModuleDerived Y}
      (a : (Modules.CellModels.pullbackCochain f).obj K ⟶ T) :
      (e.app K).inv ≫ e.hom.app K ≫ a = a := by
    rw [← Category.assoc, hcancel, Category.id_comp]
  dsimp only [structureSheafDerivedPullbackUnit, structureSheafDerivedPullbackCounit,
    singlePullbackComparison, pullbackCochainCounit,
    Modules.CellModels.pullbackUsingCellsCounit]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [(pullback f).map_id]
  simp only [Category.id_comp]
  erw [hcancel_assoc]
  dsimp only [Modules.CellModels.ordinaryPullbackCochain, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_obj, CochainComplex.singleFunctor,
    SheafOfModules.CellReplacement.augmentationNatTrans]
  conv_lhs => enter [2, 2, 2]; erw [Category.id_comp]
  erw [← DerivedCategory.Q.map_comp_assoc, ← DerivedCategory.Q.map_comp_assoc]
  rw [Category.assoc, structureSheafDerivedPullbackCochain_augmentation]
  erw [← (DerivedCategory.singleFunctorIsoCompQ (Modules Y) 0).hom.naturality_assoc
    (structureModulePullbackInv f)]
  simp only [Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp]
  have h : structureModulePullbackInv f ≫ IdealSubobject.pullbackUnit f =
      𝟙 (SheafOfModules.unit (structureSheaf Y)) :=
    (structureModulePullbackIso f).hom_inv_id
  exact (congrArg (DerivedCategory.singleFunctor (Modules Y) 0).map h).trans
    ((DerivedCategory.singleFunctor (Modules Y) 0).map_id _)

/-- The structure-sheaf derived pullback counit followed by its unit is the identity. -/
theorem structureSheafDerivedPullbackUnit_inv_hom_id {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerivedPullbackCounit f ≫ structureSheafDerivedPullbackUnit f =
      𝟙 ((pullback f).obj (structureSheafDerived X)) := sorry

/-- The unit `𝒪_Y[0] ⟶ Lf^* 𝒪_X[0]` is inverse to `structureSheafDerivedPullbackCounit`. -/
def structureSheafDerivedPullbackUnitIso {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheafDerived Y ≅ (pullback f).obj (structureSheafDerived X) where
  hom := structureSheafDerivedPullbackUnit f
  inv := structureSheafDerivedPullbackCounit f
  hom_inv_id := structureSheafDerivedPullbackUnit_hom_inv_id f
  inv_hom_id := structureSheafDerivedPullbackUnit_inv_hom_id f

/-- The hom of `structureSheafDerivedPullbackUnitIso` is `structureSheafDerivedPullbackUnit`. -/
theorem structureSheafDerivedPullbackUnitIso_hom {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    (structureSheafDerivedPullbackUnitIso f).hom =
      structureSheafDerivedPullbackUnit f :=
  rfl

/-- The inv of `structureSheafDerivedPullbackUnitIso` is `structureSheafDerivedPullbackCounit`. -/
theorem structureSheafDerivedPullbackUnitIso_inv {Y X : AlgebraicSpace S} (f : Y ⟶ X) :
    (structureSheafDerivedPullbackUnitIso f).inv =
      structureSheafDerivedPullbackCounit f :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
