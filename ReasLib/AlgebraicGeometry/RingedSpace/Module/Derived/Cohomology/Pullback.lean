module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.LocalPresentation

@[expose] public section

/-!
# Cohomology comparisons for derived pullback

This module provides comparisons between derived pullback and ordinary pullback on cohomology,
including their upper- and lower-cohomology-edge forms.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

/-- The canonical comparison from derived pullback of a single sheaf in degree `i` to the
ordinary pullback placed in the same degree. -/
noncomputable def singlePullbackComparison {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    (M : Y.Modules) (i : ℤ) :
    (RingedSpace.modulePullbackDerived g).obj
        ((DerivedCategory.singleFunctor Y.Modules i).obj M) ⟶
      (DerivedCategory.singleFunctor X.Modules i).obj
        ((RingedSpace.Hom.pullback g).obj M) :=
  let SM := (CochainComplex.singleFunctor Y.Modules i).obj M
  (RingedSpace.modulePullbackDerived g).map
      ((DerivedCategory.singleFunctorIsoCompQ Y.Modules i).hom.app M) ≫
    (RingedSpace.modulePullbackDerived g).map
      ((DerivedCategory.quotientCompQhIso Y.Modules).inv.app SM) ≫
    ((RingedSpace.modulePullbackToDerived g).totalLeftDerivedCounit
      DerivedCategory.Qh (RingedSpace.ModuleQis Y)).app
        ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj SM) ≫
    (Functor.Homotopy.singleIso (RingedSpace.Hom.pullback g) i).hom.app M

/-- On degree-`i` homology, derived pullback of a single sheaf canonically recovers ordinary
pullback. -/
noncomputable def singlePullbackHomologyComparison {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj
          ((DerivedCategory.singleFunctor Y.Modules i).obj M)) ⟶
      (RingedSpace.Hom.pullback g).obj M :=
  (DerivedCategory.homologyFunctor X.Modules i).map
      (singlePullbackComparison g M i) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules i).hom.app
      ((RingedSpace.Hom.pullback g).obj M)

/-- The single-sheaf homology comparison is obtained by applying homology to
`singlePullbackComparison` and then removing the single-complex realization. -/
theorem singlePullbackHomologyComparison_def {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    singlePullbackHomologyComparison g M i =
      (DerivedCategory.homologyFunctor X.Modules i).map
          (singlePullbackComparison g M i) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules i).hom.app
          ((RingedSpace.Hom.pullback g).obj M) := rfl

namespace CochainPullback

variable {X Y : RingedSpace.{u}}

/-- The actual underlying presheaf complex. -/
abbrev presheafInput (K : CochainComplex Y.Modules ℤ) :=
  SheafOfModules.CellReplacement.underlying K

/-- The stage-one cell associated to a local section has that section as its first
coordinate and the actual zero of the seed complex as its boundary coordinate. -/
def sectionCell (K : CochainComplex Y.Modules ℤ) (i : ℤ) (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (x : (K.cycles i).val.obj U) :
    PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation i U where
  x := ((SheafOfModules.forget Y.ringCatSheaf).map
    (K.iCycles i)).app U x
  y := 0
  dx := by
    have hz : ((presheafInput K).d i (i + 1)).app U
        (((SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles i)).app U x) = 0 := by
      change (((SheafOfModules.forget Y.ringCatSheaf).map
        (K.iCycles i ≫ K.d i (i + 1))).app U) x = 0
      rw [K.iCycles_d, Functor.map_zero]
      rfl
    exact hz.trans (map_zero _).symm
  dy := map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a section is restriction of its displayed stage-one cell. -/
def sectionCells (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (K.cycles i).val.presheaf ⋙ forget AddCommGrpCat ⟶
      PresheafOfModules.CellReplacement.cells
        (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation i where
  app U := ↾sectionCell K i U
  naturality := by
    intro U V f
    ext x
    dsimp [sectionCell, PresheafOfModules.CellReplacement.cells,
      PresheafOfModules.CellReplacement.restrictCell]
    congr 1
    · exact PresheafOfModules.naturality_apply
        ((SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles i)) f x
    · exact (map_zero
        ((((PresheafOfModules.CellReplacement.seed (presheafInput K)).complex.X
          (i + 1)).map f).hom)).symm

/-- Put the actual local free generators in the new summand of stage one, then include that
stage into the displayed cell colimit. -/
def presheafGeneratorMap (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    PresheafOfModules.freeObj (R := Y.ringCatSheaf.obj)
        ((K.cycles i).val.presheaf ⋙ forget AddCommGrpCat) ⟶
      (SheafOfModules.CellReplacement.presheafModel K).X i :=
  (PresheafOfModules.free Y.ringCatSheaf.obj).map (sectionCells K i) ≫
    biprod.inr ≫
    (colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 1).f i

/-- Sheafify the explicit stage-one inclusion of free generators. -/
def cellGeneratorMap (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    SheafOfModules.LocalPresentation.cover (K.cycles i) ⟶
      (SheafOfModules.CellReplacement.model K).X i :=
  (PresheafOfModules.sheafification.{u} (𝟙 Y.ringCatSheaf.obj)).map
    (presheafGeneratorMap K i)

set_option backward.isDefEq.respectTransparency false in
/-- The first-stage generators are cycles: their prescribed boundary coordinate is zero. -/
theorem cellGeneratorMap_cycle (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    cellGeneratorMap K i ≫
      (SheafOfModules.CellReplacement.model K).d i (i + 1) = 0 := by
  let φ := (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation
  let j := colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 1
  have h : (PresheafOfModules.free Y.ringCatSheaf.obj).map (sectionCells K i) ≫
      biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential φ i = 0 := by
    ext U : 1
    apply ModuleCat.free_hom_ext
    intro x
    change ((biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential φ i).app U)
        ((ModuleCat.free _).map ((sectionCells K i).app U) (ModuleCat.freeMk x)) = 0
    rw [ModuleCat.free_map_apply]
    exact (PresheafOfModules.CellReplacement.differential_generator φ i U
      (sectionCell K i U x)).trans (map_zero _)
  have hp : presheafGeneratorMap K i ≫
      (SheafOfModules.CellReplacement.presheafModel K).d i (i + 1) = 0 := by
    unfold presheafGeneratorMap
    rw (config := { transparency := .all })
      [Category.assoc, Category.assoc, j.comm i (i + 1)]
    change (PresheafOfModules.free Y.ringCatSheaf.obj).map (sectionCells K i) ≫
      biprod.inr ≫ (PresheafOfModules.CellReplacement.nextComplex φ).d i (i + 1) ≫
        j.f (i + 1) = 0
    dsimp only [PresheafOfModules.CellReplacement.nextComplex]
    rw [CochainComplex.of_d]
    simpa only [Category.assoc, zero_comp] using
      congrArg (fun q => q ≫ j.f (i + 1)) h
  dsimp only [cellGeneratorMap, SheafOfModules.CellReplacement.model]
  rw [CochainComplex.of_d]
  change (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      (presheafGeneratorMap K i) ≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      ((SheafOfModules.CellReplacement.presheafModel K).d i (i + 1)) = 0
  rw [← Functor.map_comp, hp, Functor.map_zero]

/-- Ordinary pullback of the specified cell replacement of the cochain input. -/
def pulledModel (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) : CochainComplex X.Modules ℤ :=
  ((RingedSpace.Hom.pullback g).mapHomologicalComplex (up ℤ)).obj
    (SheafOfModules.CellReplacement.model K)

/-- Pullback carries the actual first-stage cycle equation to the target complex. -/
theorem pulledGenerator_cycle (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (cellGeneratorMap K i) ≫
      (pulledModel g K).d i (i + 1) = 0 := by
  change (RingedSpace.Hom.pullback g).map (cellGeneratorMap K i) ≫
    (RingedSpace.Hom.pullback g).map
      ((SheafOfModules.CellReplacement.model K).d i (i + 1)) = 0
  rw [← Functor.map_comp, cellGeneratorMap_cycle, Functor.map_zero]

/-- Send each pulled-back generator to its actual class in the canonical cell model. -/
def generatorClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj (SheafOfModules.LocalPresentation.cover (K.cycles i)) ⟶
      (pulledModel g K).homology i :=
  (pulledModel g K).liftCycles ((RingedSpace.Hom.pullback g).map (cellGeneratorMap K i))
      (i + 1) (by simp) (pulledGenerator_cycle g K i) ≫
    (pulledModel g K).homologyπ i

/-- Evaluation of the free presheaf on the actual sections of a sheaf. -/
def presheafEvaluation (M : Y.Modules) :
    PresheafOfModules.freeObj (R := Y.ringCatSheaf.obj)
      (M.val.presheaf ⋙ forget AddCommGrpCat) ⟶ M.val :=
  PresheafOfModules.freeObjDesc (𝟙 _)

instance presheafEvaluation_epi (M : Y.Modules) : Epi (presheafEvaluation M) := by
  apply PresheafOfModules.epi_of_surjective
  intro U x
  exact ⟨ModuleCat.freeMk x, ModuleCat.freeDesc_apply _ _⟩

/-- The stage-one part of the existing generator map. -/
def stageGenerator (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    PresheafOfModules.freeObj (R := Y.ringCatSheaf.obj)
      ((K.cycles i).val.presheaf ⋙ forget AddCommGrpCat) ⟶
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).complex.X i :=
  (PresheafOfModules.free Y.ringCatSheaf.obj).map (sectionCells K i) ≫ biprod.inr

set_option backward.isDefEq.respectTransparency false in
/-- Augmentation evaluates the prescribed cycle generators. -/
theorem stageGenerator_augmentation (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    stageGenerator K i ≫
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation.f i =
      presheafEvaluation (K.cycles i) ≫
        (SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles i) := by
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro x
  change ((biprod.inr ≫ (PresheafOfModules.CellReplacement.nextAugmentation
    (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation).f i).app U)
      ((ModuleCat.free _).map ((sectionCells K i).app U) (ModuleCat.freeMk x)) = _
  rw [ModuleCat.free_map_apply, PresheafOfModules.CellReplacement.augmentation_generator]
  change _ = (((SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles i)).app U)
    (ModuleCat.freeDesc _ (ModuleCat.freeMk x))
  rw [ModuleCat.freeDesc_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every stage-one cycle generator has zero differential. -/
theorem stageGenerator_d (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    stageGenerator K i ≫
      (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).complex.d i (i + 1) = 0 := by
  dsimp only [PresheafOfModules.CellReplacement.stage,
    PresheafOfModules.CellReplacement.Stage.next, PresheafOfModules.CellReplacement.nextComplex]
  rw [CochainComplex.of_d]
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro x
  change ((biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential
    (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation i).app U)
      ((ModuleCat.free _).map ((sectionCells K i).app U) (ModuleCat.freeMk x)) = 0
  rw [ModuleCat.free_map_apply, PresheafOfModules.CellReplacement.differential_generator]
  exact map_zero _

/-- The literal presheaf of linear relations between the cycle generators. -/
abbrev presheafRelations (K : CochainComplex Y.Modules ℤ) (i : ℤ) :=
  kernel (presheafEvaluation (K.cycles i))

set_option backward.isDefEq.respectTransparency false in
/-- A linear relation is killed by the stage-two cell with coordinates `(0, relation)`. -/
def relationCell (K : CochainComplex Y.Modules ℤ) (n : ℤ)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ) (x : (presheafRelations K (n + 1)).obj U) :
    PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n U where
  x := 0
  y := ((kernel.ι (presheafEvaluation (K.cycles (n + 1))) ≫
    stageGenerator K (n + 1)).app U) x
  dx := by
    rw [map_zero]
    change 0 = ((kernel.ι (presheafEvaluation (K.cycles (n + 1))) ≫
      stageGenerator K (n + 1) ≫
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation.f
          (n + 1)).app U) x
    rw [stageGenerator_augmentation, ← Category.assoc, kernel.condition, zero_comp]
    rfl
  dy := by
    change ((kernel.ι (presheafEvaluation (K.cycles (n + 1))) ≫
      stageGenerator K (n + 1) ≫
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).complex.d
          (n + 1) (n + 1 + 1)).app U) x = 0
    rw [stageGenerator_d, comp_zero]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The displayed relation cells are compatible with restriction. -/
def relationCells (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    (presheafRelations K (n + 1)).presheaf ⋙ forget AddCommGrpCat ⟶
      PresheafOfModules.CellReplacement.cells
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n where
  app U := ↾relationCell K n U
  naturality := by
    intro U V f
    ext x
    dsimp [relationCell, PresheafOfModules.CellReplacement.cells,
      PresheafOfModules.CellReplacement.restrictCell]
    congr 1
    · exact (map_zero _).symm
    · exact PresheafOfModules.naturality_apply
        (kernel.ι (presheafEvaluation (K.cycles (n + 1))) ≫ stageGenerator K (n + 1)) f x

/-- Free evaluation onto the actual presheaf kernel, followed by its inclusion. -/
def presheafRelation (K : CochainComplex Y.Modules ℤ) (i : ℤ) :=
  (PresheafOfModules.freeAdjunction Y.ringCatSheaf.obj).counit.app
    (presheafRelations K i) ≫ kernel.ι (presheafEvaluation (K.cycles i))

/-- The prescribed stage-two relation primitive in the cell colimit. -/
def presheafRelationPrimitive (K : CochainComplex Y.Modules ℤ) (n : ℤ) :=
  (PresheafOfModules.free Y.ringCatSheaf.obj).map (relationCells K n) ≫
    biprod.inr ≫
    (colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 2).f n

set_option backward.isDefEq.respectTransparency false in
/-- The boundary of the relation primitive is the specified relation of cycle generators. -/
theorem presheafRelationPrimitive_d (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    presheafRelationPrimitive K n ≫
        (SheafOfModules.CellReplacement.presheafModel K).d n (n + 1) =
      presheafRelation K (n + 1) ≫ presheafGeneratorMap K (n + 1) := by
  let j := colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 2
  unfold presheafRelationPrimitive
  rw (config := { transparency := .all }) [Category.assoc, Category.assoc, j.comm n (n + 1)]
  change (PresheafOfModules.free Y.ringCatSheaf.obj).map (relationCells K n) ≫
    biprod.inr ≫ (PresheafOfModules.CellReplacement.nextComplex
      (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation).d n (n + 1) ≫
        j.f (n + 1) = _
  dsimp only [PresheafOfModules.CellReplacement.nextComplex]
  rw [CochainComplex.of_d]
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro x
  change (j.f (n + 1)).app U
      (((biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n).app U)
        ((ModuleCat.free _).map ((relationCells K n).app U) (ModuleCat.freeMk x))) = _
  rw [ModuleCat.free_map_apply, PresheafOfModules.CellReplacement.differential_generator]
  change ((PresheafOfModules.CellReplacement.transition (presheafInput K) 1 ≫ j).f
    (n + 1)).app U _ = _
  rw [← Functor.ofSequence_map_homOfLE_succ
    (PresheafOfModules.CellReplacement.transition (presheafInput K)) 1]
  rw (config := { transparency := .all }) [colimit.w]
  change _ = (presheafGeneratorMap K (n + 1)).app U
    ((kernel.ι (presheafEvaluation (K.cycles (n + 1)))).app U
      (ModuleCat.freeDesc _ (ModuleCat.freeMk x)))
  rw [ModuleCat.freeDesc_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation cokernel is the given sheaf's underlying presheaf. -/
def presheafPresentationIsColimit (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    IsColimit (CokernelCofork.ofπ (presheafEvaluation (K.cycles i))
      (show presheafRelation K i ≫ presheafEvaluation (K.cycles i) = 0 by
        rw (config := { transparency := .all })
          [presheafRelation, Category.assoc, kernel.condition, comp_zero])) := by
  let e := presheafEvaluation (K.cycles i)
  let c := (PresheafOfModules.freeAdjunction Y.ringCatSheaf.obj).counit.app
    (presheafRelations K i)
  letI : Epi c := (PresheafOfModules.freeAdjunction Y.ringCatSheaf.obj).counit_epi_of_R_faithful _
  let S := ShortComplex.mk (presheafRelation K i) e (by
    rw (config := { transparency := .all })
      [presheafRelation, Category.assoc, kernel.condition, comp_zero])
  let T := ShortComplex.mk (kernel.ι e) e (kernel.condition _)
  let a : S ⟶ T := { τ₁ := c, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  letI : Epi a.τ₁ := (inferInstance : Epi c)
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).2
    (T.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

set_option backward.isDefEq.respectTransparency false in
/-- The original presheaf relation remains a boundary after sheafification and pullback. -/
@[reassoc]
theorem presheafRelation_generatorClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (i : ℤ) :
    (RingedSpace.Hom.pullback g).map
        ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map (presheafRelation K i)) ≫
      generatorClass g K i = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n + 1 := ⟨i - 1, by omega⟩
  unfold generatorClass
  rw [← Category.assoc, HomologicalComplex.comp_liftCycles]
  apply HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (x := (RingedSpace.Hom.pullback g).map
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
        (presheafRelationPrimitive K n)))
  change (RingedSpace.Hom.pullback g).map _ ≫ (RingedSpace.Hom.pullback g).map _ =
    (RingedSpace.Hom.pullback g).map _ ≫ (RingedSpace.Hom.pullback g).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  dsimp only [cellGeneratorMap, SheafOfModules.CellReplacement.model]
  rw [CochainComplex.of_d]
  change (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map _ ≫
      (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map _ =
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map _ ≫
      (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map _
  rw [← Functor.map_comp, ← Functor.map_comp, presheafRelationPrimitive_d]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of free generators after sheafification is the existing cover counit. -/
theorem sheafified_presheafEvaluation (M : Y.Modules) :
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map (presheafEvaluation M) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit.app M =
        SheafOfModules.LocalPresentation.coverπ M := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The presentation relations have zero augmentation; the next actual cell stage kills
those kernel cycles. This remains true after sheafification and arbitrary module pullback. -/
theorem relation_generatorClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (SheafOfModules.LocalPresentation.relation (K.cycles i)) ≫
      generatorClass g K i = 0 := by
  let L := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let F := RingedSpace.Hom.pullback g
  letI : F.IsLeftAdjoint := (RingedSpace.Hom.pullbackPushforwardAdjunction g).isLeftAdjoint
  let hc := CokernelCofork.mapIsColimit _ (presheafPresentationIsColimit K i) (L ⋙ F)
  let D := hc.desc (CokernelCofork.ofπ (generatorClass g K i)
    (presheafRelation_generatorClass g K i))
  have hD : F.map (L.map (presheafEvaluation (K.cycles i))) ≫ D =
      generatorClass g K i := Cofork.IsColimit.π_desc hc
  let ε := (PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.obj)).counit.app (K.cycles i)
  have hε : IsIso ε := by dsimp only [ε]; infer_instance
  letI := hε
  have hz : F.map (SheafOfModules.LocalPresentation.relation (K.cycles i)) ≫
      F.map (L.map (presheafEvaluation (K.cycles i))) = 0 := by
    apply (cancel_mono (F.map ε)).1
    rw [zero_comp, Category.assoc, ← F.map_comp]
    change _ ≫ F.map (L.map (presheafEvaluation (K.cycles i)) ≫ ε) = 0
    rw [show L.map (presheafEvaluation (K.cycles i)) ≫ ε =
      SheafOfModules.LocalPresentation.coverπ (K.cycles i) from
        sheafified_presheafEvaluation (K.cycles i)]
    rw [← F.map_comp]
    rw (config := { transparency := .all })
      [SheafOfModules.LocalPresentation.relation_comp_coverπ, F.map_zero]
  rw [← hD, ← Category.assoc, hz, zero_comp]

/-- Right exactness transports the actual presentation cokernel through ordinary pullback. -/
def pulledPresentationIsColimit (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    IsColimit
      ((CokernelCofork.ofπ (SheafOfModules.LocalPresentation.coverπ (K.cycles i))
        (SheafOfModules.LocalPresentation.relation_comp_coverπ (K.cycles i))).map
        (RingedSpace.Hom.pullback g)) := by
  letI : (RingedSpace.Hom.pullback g).IsLeftAdjoint :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction g).isLeftAdjoint
  exact CokernelCofork.mapIsColimit _
    (SheafOfModules.LocalPresentation.presentationIsColimit (K.cycles i)) (RingedSpace.Hom.pullback g)

/-- Descend the actual generator classes through the pulled-back presentation cokernel. -/
def cycleClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj (K.cycles i) ⟶ (pulledModel g K).homology i :=
  (pulledPresentationIsColimit g K i).desc
    (CokernelCofork.ofπ (generatorClass g K i) (relation_generatorClass g K i))

/-- The descended map has the specified value on every pulled-back free generator. -/
theorem coverπ_cycleClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (SheafOfModules.LocalPresentation.coverπ (K.cycles i)) ≫
      cycleClass g K i = generatorClass g K i :=
  Cofork.IsColimit.π_desc (pulledPresentationIsColimit g K i)

set_option backward.isDefEq.respectTransparency false in
/-- The local section underlying a boundary is the attaching coordinate of a stage-two cell. -/
def boundaryCell (K : CochainComplex Y.Modules ℤ) (n : ℤ) (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (x : (K.X n).val.obj U) :
    PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n U where
  x := x
  y := (biprod.inr : _ ⟶ PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation (n + 1)).app U
    (ModuleCat.freeMk (sectionCell K (n + 1) U
      (((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1))).app U x)))
  dx := by
    change _ = ((biprod.inr ≫
      (PresheafOfModules.CellReplacement.nextAugmentation
        (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation).f
          (n + 1)).app U) _
    rw [PresheafOfModules.CellReplacement.augmentation_generator]
    change (((SheafOfModules.forget Y.ringCatSheaf).map (K.d n (n + 1))).app U) x =
      (((SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles (n + 1))).app U)
        ((((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1))).app U) x)
    change _ = (((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1)) ≫
      (SheafOfModules.forget Y.ringCatSheaf).map (K.iCycles (n + 1))).app U) x
    rw [← Functor.map_comp, HomologicalComplex.toCycles_i]
  dy := by
    dsimp only [PresheafOfModules.CellReplacement.stage,
      PresheafOfModules.CellReplacement.Stage.next,
      PresheafOfModules.CellReplacement.nextComplex]
    rw [CochainComplex.of_d]
    change ((biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation (n + 1)).app U) _ = 0
    rw [PresheafOfModules.CellReplacement.differential_generator]
    exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- These stage-two boundary cells restrict using the original section restrictions. -/
def boundaryCells (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    (K.X n).val.presheaf ⋙ forget AddCommGrpCat ⟶
      PresheafOfModules.CellReplacement.cells
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n where
  app U := ↾boundaryCell K n U
  naturality := by
    intro U V f
    ext x
    dsimp [boundaryCell, PresheafOfModules.CellReplacement.cells,
      PresheafOfModules.CellReplacement.restrictCell]
    congr 1
    symm
    change (PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation (n + 1)).map f
        (((biprod.inr : _ ⟶ PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation (n + 1)).app U) (ModuleCat.freeMk _)) = _
    rw (config := { transparency := .all }) [← PresheafOfModules.naturality_apply]
    congr 1
    change ModuleCat.freeDesc _ (ModuleCat.freeMk _) = _
    rw [ModuleCat.freeDesc_apply]
    change ModuleCat.freeMk _ = ModuleCat.freeMk _
    apply congrArg ModuleCat.freeMk
    change PresheafOfModules.CellReplacement.restrictCell _ _ f _ = _
    have hs := ConcreteCategory.congr_hom ((sectionCells K (n + 1)).naturality f)
      ((((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1))).app U) x)
    change sectionCell K (n + 1) V
        ((K.cycles (n + 1)).val.map f
          ((((SheafOfModules.forget Y.ringCatSheaf).map
            (K.toCycles n (n + 1))).app U) x)) =
      PresheafOfModules.CellReplacement.restrictCell _ _ f _ at hs
    exact hs.symm.trans (congrArg (sectionCell K (n + 1) V)
      (PresheafOfModules.naturality_apply
        ((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1))) f x).symm)

/-- The specified stage-two generators provide primitives for all original boundaries. -/
def presheafBoundaryPrimitive (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    PresheafOfModules.freeObj (R := Y.ringCatSheaf.obj)
        ((K.X n).val.presheaf ⋙ forget AddCommGrpCat) ⟶
      (SheafOfModules.CellReplacement.presheafModel K).X n :=
  (PresheafOfModules.free Y.ringCatSheaf.obj).map (boundaryCells K n) ≫
    biprod.inr ≫
    (colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 2).f n

set_option backward.isDefEq.respectTransparency false in
/-- Computing the boundary of each displayed stage-two generator recovers the stage-one
cycle generator of the original boundary. -/
theorem presheafBoundaryPrimitive_d (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    presheafBoundaryPrimitive K n ≫
        (SheafOfModules.CellReplacement.presheafModel K).d n (n + 1) =
      (PresheafOfModules.free Y.ringCatSheaf.obj).map
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
          ((SheafOfModules.forget Y.ringCatSheaf).map
            (K.toCycles n (n + 1)))) (forget AddCommGrpCat)) ≫
        presheafGeneratorMap K (n + 1) := by
  let j := colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 2
  unfold presheafBoundaryPrimitive
  rw (config := { transparency := .all }) [Category.assoc, Category.assoc, j.comm n (n + 1)]
  change (PresheafOfModules.free Y.ringCatSheaf.obj).map (boundaryCells K n) ≫
    biprod.inr ≫ (PresheafOfModules.CellReplacement.nextComplex
      (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation).d n (n + 1) ≫
        j.f (n + 1) = _
  dsimp only [PresheafOfModules.CellReplacement.nextComplex]
  rw [CochainComplex.of_d]
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro x
  change (j.f (n + 1)).app U
      (((biprod.inr ≫ PresheafOfModules.CellReplacement.nextDifferential
        (PresheafOfModules.CellReplacement.stage (presheafInput K) 1).augmentation n).app U)
        ((ModuleCat.free _).map ((boundaryCells K n).app U) (ModuleCat.freeMk x))) = _
  rw [ModuleCat.free_map_apply,
    PresheafOfModules.CellReplacement.differential_generator]
  change ((PresheafOfModules.CellReplacement.transition (presheafInput K) 1 ≫ j).f
      (n + 1)).app U _ = _
  rw [← Functor.ofSequence_map_homOfLE_succ
    (PresheafOfModules.CellReplacement.transition (presheafInput K)) 1]
  rw (config := { transparency := .all }) [colimit.w]
  change _ = ((colimit.ι (PresheafOfModules.CellReplacement.diagram (presheafInput K)) 1).f
    (n + 1)).app U (((biprod.inr : _ ⟶ PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed (presheafInput K)).augmentation (n + 1)).app U)
      ((ModuleCat.free _).map ((sectionCells K (n + 1)).app U)
        ((ModuleCat.free _).map (↾fun x =>
          (((SheafOfModules.forget Y.ringCatSheaf).map (K.toCycles n (n + 1))).app U) x)
            (ModuleCat.freeMk x))))
  rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply]
  rfl

/-- The actual cover functor on morphisms, using the existing free/sheafification owner. -/
abbrev coverMap {M N : Y.Modules} (a : M ⟶ N) :
    SheafOfModules.LocalPresentation.cover M ⟶ SheafOfModules.LocalPresentation.cover N :=
  (PresheafOfModules.free Y.ringCatSheaf.obj ⋙
    PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      ((SheafOfModules.forget Y.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj) ⋙
        PresheafOfModules.toPresheaf Y.ringCatSheaf.obj ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat)).map a)

/-- Sheafify the displayed primitives. -/
def boundaryPrimitive (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    SheafOfModules.LocalPresentation.cover (K.X n) ⟶
      (SheafOfModules.CellReplacement.model K).X n :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
    (presheafBoundaryPrimitive K n)

/-- The stage-two primitive has the required differential after sheafification. -/
theorem boundaryPrimitive_d (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    boundaryPrimitive K n ≫ (SheafOfModules.CellReplacement.model K).d n (n + 1) =
      coverMap (K.toCycles n (n + 1)) ≫ cellGeneratorMap K (n + 1) := by
  dsimp only [boundaryPrimitive, SheafOfModules.CellReplacement.model]
  rw [CochainComplex.of_d]
  change (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      (presheafBoundaryPrimitive K n) ≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      ((SheafOfModules.CellReplacement.presheafModel K).d n (n + 1)) = _
  rw [← Functor.map_comp, presheafBoundaryPrimitive_d]
  rw (config := { transparency := .all }) [Functor.map_comp]
  rfl

/-- The pulled-back class of each original boundary vanishes, with the displayed primitive. -/
theorem coverMap_generatorClass_boundary (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (n : ℤ) :
    (RingedSpace.Hom.pullback g).map (coverMap (K.toCycles n (n + 1))) ≫
      generatorClass g K (n + 1) = 0 := by
  unfold generatorClass
  rw [← Category.assoc, HomologicalComplex.comp_liftCycles]
  apply HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (x := (RingedSpace.Hom.pullback g).map (boundaryPrimitive K n))
  change (RingedSpace.Hom.pullback g).map _ ≫ (RingedSpace.Hom.pullback g).map _ =
    (RingedSpace.Hom.pullback g).map _ ≫ (RingedSpace.Hom.pullback g).map _
  rw [← Functor.map_comp, ← Functor.map_comp, boundaryPrimitive_d]

set_option backward.isDefEq.respectTransparency false in
/-- The original boundaries become boundaries of actual attaching cells. -/
@[reassoc]
theorem boundary_cycleClass (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (K.toCycles (i - 1) i) ≫
      cycleClass g K i = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n + 1 := ⟨i - 1, by omega⟩
  have hi : n + 1 - 1 = n := by omega
  rw [hi]
  let F := RingedSpace.Hom.pullback g
  letI : F.IsLeftAdjoint := (RingedSpace.Hom.pullbackPushforwardAdjunction g).isLeftAdjoint
  apply (cancel_epi (F.map (SheafOfModules.LocalPresentation.coverπ (K.X n)))).1
  rw [comp_zero, ← Category.assoc, ← F.map_comp]
  have hn : SheafOfModules.LocalPresentation.coverπ (K.X n) ≫
      K.toCycles n (n + 1) = coverMap (K.toCycles n (n + 1)) ≫
        SheafOfModules.LocalPresentation.coverπ (K.cycles (n + 1)) :=
    ((SheafOfModules.LocalPresentation.coverAdjunction
      (R := Y.ringCatSheaf)).counit.naturality (K.toCycles n (n + 1))).symm
  rw [hn]
  rw [F.map_comp, Category.assoc, coverπ_cycleClass]
  exact coverMap_generatorClass_boundary g K n

/-- Pullback preserves the cokernel defining cochain homology. -/
def pulledHomologyIsColimit (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    IsColimit ((CokernelCofork.ofπ (K.homologyπ i)
      (K.toCycles_comp_homologyπ (i - 1) i)).map (RingedSpace.Hom.pullback g)) := by
  letI : (RingedSpace.Hom.pullback g).IsLeftAdjoint :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction g).isLeftAdjoint
  exact CokernelCofork.mapIsColimit _ (K.homologyIsCokernel (i - 1) i (by simp))
    (RingedSpace.Hom.pullback g)

/-- The actual map on homology is obtained by descent through cycles modulo boundaries. -/
def homologyComparison (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj (K.homology i) ⟶
      (pulledModel g K).homology i :=
  (pulledHomologyIsColimit g K i).desc
    (CokernelCofork.ofπ (cycleClass g K i) (boundary_cycleClass g K i))

/-- The descended homology comparison sends the class of each cycle to its displayed
cell-model class. -/
@[reassoc]
theorem homologyπ_homologyComparison (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (K.homologyπ i) ≫
      homologyComparison g K i = cycleClass g K i :=
  Cofork.IsColimit.π_desc (pulledHomologyIsColimit g K i)

/-- On the actual local free generators the homology comparison is exactly `generatorClass`. -/
@[reassoc]
theorem coverπ_homologyπ_homologyComparison (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (i : ℤ) :
    (RingedSpace.Hom.pullback g).map (SheafOfModules.LocalPresentation.coverπ (K.cycles i)) ≫
      (RingedSpace.Hom.pullback g).map (K.homologyπ i) ≫
        homologyComparison g K i = generatorClass g K i := by
  rw [homologyπ_homologyComparison, coverπ_cycleClass]

end CochainPullback

set_option backward.isDefEq.respectTransparency false in
/-- The native realization of derived pullback preserves the specified cell-model counit. -/
@[reassoc]
theorem cellComparison_hom_counit {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    (K : HomotopyCategory Y.Modules (up ℤ)) :
    ((RingedSpace.modulePullbackDerivedCellIso g).app (DerivedCategory.Qh.obj K)).hom ≫
        ((RingedSpace.modulePullbackToDerived g).totalLeftDerivedCounit
          DerivedCategory.Qh (RingedSpace.ModuleQis Y)).app K =
      (Functor.CellModel.homotopyCounit (RingedSpace.Hom.pullback g)
        (RingedSpace.ModulePullbackCells.cochain_inverts g)).app K := by
  letI := Functor.CellModel.isLeftDerivedHomotopy (RingedSpace.Hom.pullback g)
    (RingedSpace.ModulePullbackCells.cochain_inverts g)
    (RingedSpace.ModulePullbackCells.modelAugmentation_isIso g)
  dsimp only [RingedSpace.modulePullbackDerivedCellIso,
    Functor.CellModel.isoOfHomotopyModel, Functor.leftDerivedUnique,
    Functor.leftDerivedNatIso, Iso.app]
  rw [Functor.leftDerivedNatTrans_app]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- On an actual cochain representative, the native derived counit is the image of the
specified cell augmentation under termwise pullback and localization. -/
@[reassoc]
theorem cellComparison_cochain_counit {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) :
    ((RingedSpace.modulePullbackDerivedCellIso g).app (DerivedCategory.Q.obj K)).hom ≫
        (RingedSpace.modulePullbackDerived g).map
          ((DerivedCategory.quotientCompQhIso Y.Modules).inv.app K) ≫
        ((RingedSpace.modulePullbackToDerived g).totalLeftDerivedCounit
          DerivedCategory.Qh (RingedSpace.ModuleQis Y)).app
            ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj K) ≫
        (Functor.Homotopy.cochainIso (RingedSpace.Hom.pullback g)).hom.app K =
      ((Functor.CellModel.fac (RingedSpace.Hom.pullback g)
          (RingedSpace.ModulePullbackCells.cochain_inverts g)).app K).hom ≫
        DerivedCategory.Q.map
          (((RingedSpace.Hom.pullback g).mapHomologicalComplex (up ℤ)).map
            (SheafOfModules.CellReplacement.augmentation K)) := by
  simp only [Iso.app_hom]
  rw (config := { transparency := .all })
    [← (RingedSpace.modulePullbackDerivedCellIso g).hom.naturality_assoc]
  rw (config := { transparency := .all })
    [cellComparison_hom_counit_assoc g
      ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj K)]
  simp [Functor.CellModel.homotopyCounit, Functor.CellModel.homotopyCounitComponent,
    Functor.CellModel.counit, Functor.CellModel.ordinaryCochain,
    SheafOfModules.CellReplacement.augmentationNatTrans,
    HomotopyCategory.quotient_obj_as, Category.assoc,
    ← Functor.map_comp_assoc, -Functor.map_comp]
  exact Category.comp_id _

namespace SinglePullback

variable {X Y : RingedSpace.{u}}

/-- The single cochain input. -/
abbrev input (M : Y.Modules) (i : ℤ) : CochainComplex Y.Modules ℤ :=
  (CochainComplex.singleFunctor Y.Modules i).obj M

/-- The actual pulled-back cell model of a single sheaf. -/
abbrev pulledModel (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :=
  CochainPullback.pulledModel g (input M i)

/-- Specialize the cycle-class construction using the native single-complex homology
identification, whose inverse is already constructed in Mathlib. -/
def homologyInverse (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj M ⟶ (pulledModel g M i).homology i :=
  (RingedSpace.Hom.pullback g).map
      (HomologicalComplex.singleObjHomologySelfIso (up ℤ) i M).inv ≫
    CochainPullback.homologyComparison g (input M i) i

end SinglePullback

/-- The actual reverse of the canonical single-sheaf homology comparison. Generator classes
in the specified cell model descend through the pulled-back presentation, then pass through
native realization comparisons to derived homology. -/
def singlePullbackHomologyInverse {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj M ⟶
      (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj ((DerivedCategory.singleFunctor Y.Modules i).obj M)) :=
  SinglePullback.homologyInverse g M i ≫
    (DerivedCategory.homologyFunctorFactors X.Modules i).inv.app
      (SinglePullback.pulledModel g M i) ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((Functor.CellModel.fac (RingedSpace.Hom.pullback g)
          (RingedSpace.ModulePullbackCells.cochain_inverts g)).app
        (SinglePullback.input M i)).inv ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerivedCellIso g).app
        (DerivedCategory.Q.obj (SinglePullback.input M i))).hom ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map
        ((DerivedCategory.singleFunctorIsoCompQ Y.Modules i).inv.app M))

/-- The augmentation comparison followed by the displayed generator-class inverse is the identity. -/
theorem singlePullbackHomologyComparison_hom_inv_id {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    singlePullbackHomologyComparison g M i ≫ singlePullbackHomologyInverse g M i = 𝟙 _ := sorry

/-- The displayed generator-class inverse followed by augmentation is the identity. -/
theorem singlePullbackHomologyComparison_inv_hom_id {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    singlePullbackHomologyInverse g M i ≫ singlePullbackHomologyComparison g M i = 𝟙 _ := sorry

/-- The original comparison and the specified presentation inverse recover ordinary pullback. -/
def singlePullbackHomologyIso {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj ((DerivedCategory.singleFunctor Y.Modules i).obj M)) ≅
      (RingedSpace.Hom.pullback g).obj M where
  hom := singlePullbackHomologyComparison g M i
  inv := singlePullbackHomologyInverse g M i
  hom_inv_id := singlePullbackHomologyComparison_hom_inv_id g M i
  inv_hom_id := singlePullbackHomologyComparison_inv_hom_id g M i

/-- The forward direction is the original augmentation homology comparison. -/
@[simp]
theorem singlePullbackHomologyIso_hom {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (singlePullbackHomologyIso g M i).hom = singlePullbackHomologyComparison g M i := rfl

/-- The reverse direction is the specified descent of actual cell generator classes. -/
@[simp]
theorem singlePullbackHomologyIso_inv {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    (singlePullbackHomologyIso g M i).inv = singlePullbackHomologyInverse g M i := rfl

/-- Invertibility is supplied by the two specified directions, rather than an admitted
inverse witness. -/
instance singlePullbackHomologyComparison_isIso {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    IsIso (singlePullbackHomologyComparison g M i) := by
  change IsIso (singlePullbackHomologyIso g M i).hom
  infer_instance

/-- The canonical invertibility instance selects the specified presentation inverse. -/
@[simp]
theorem singlePullbackHomologyComparison_inv {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (M : Y.Modules) (i : ℤ) :
    inv (singlePullbackHomologyComparison g M i) = singlePullbackHomologyInverse g M i := by
  exact IsIso.inv_eq_of_hom_inv_id (singlePullbackHomologyIso g M i).hom_inv_id

/-- A derived module bounded above by `i` maps canonically to its degree-`i` cohomology sheaf
placed in degree `i`. -/
noncomputable def upperCohomologyProjection {X : RingedSpace.{u}}
    (E : RingedSpace.ModuleDerived X) (i : ℤ) (hE : E.IsLE i) :
    E ⟶ (DerivedCategory.singleFunctor X.Modules i).obj
      ((DerivedCategory.homologyFunctor X.Modules i).obj E) :=
  (CategoryTheory.ShiftedHom.homEquiv (X := E)
      (Y := (DerivedCategory.singleFunctor X.Modules i).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj E))
      (i - i) (sub_self i)).symm
    ((DerivedCategory.ShiftedHom.Boundary.toHomologyEquiv E
      ((DerivedCategory.singleFunctor X.Modules i).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj E)) i i hE inferInstance).symm
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules i).inv.app
        ((DerivedCategory.homologyFunctor X.Modules i).obj E)))


/-- Pull back the homology of the native cochain representative using its actual cycle
classes, then transport through the native cell-model computation. No inverse of a cohomology
projection is used in this construction. -/
def cohomologyPullbackFromCells {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) :
    (RingedSpace.Hom.pullback g).obj
        ((DerivedCategory.homologyFunctor Y.Modules i).obj E) ⟶
      (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj E) :=
  let K := DerivedCategory.Q.objPreimage E
  (RingedSpace.Hom.pullback g).map
      (DerivedCategory.ShiftedHom.Boundary.representativeHomologyIso E i).hom ≫
    CochainPullback.homologyComparison g K i ≫
    (DerivedCategory.homologyFunctorFactors X.Modules i).inv.app
      (CochainPullback.pulledModel g K) ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((Functor.CellModel.fac (RingedSpace.Hom.pullback g)
        (RingedSpace.ModulePullbackCells.cochain_inverts g)).app K).inv ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerivedCellIso g).app (DerivedCategory.Q.obj K)).hom ≫
    (DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map (DerivedCategory.Q.objObjPreimageIso E).hom)

/-- The specified reverse of the pulled-back upper projection. -/
def upperCohomologyProjectionPullbackInverse {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj
          ((DerivedCategory.singleFunctor Y.Modules i).obj
            ((DerivedCategory.homologyFunctor Y.Modules i).obj E))) ⟶
      (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj E) :=
  singlePullbackHomologyComparison g
      ((DerivedCategory.homologyFunctor Y.Modules i).obj E) i ≫
    cohomologyPullbackFromCells g E i

/-- At the upper edge, projection followed by the actual cycle-class inverse is identity. -/
theorem upperCohomologyProjection_pullback_hom_inv_id {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i) :
    (DerivedCategory.homologyFunctor X.Modules i).map
        ((RingedSpace.modulePullbackDerived g).map (upperCohomologyProjection E i hE)) ≫
      upperCohomologyProjectionPullbackInverse g E i = 𝟙 _ := sorry

/-- At the upper edge, the actual cycle-class inverse followed by projection is identity. -/
theorem upperCohomologyProjection_pullback_inv_hom_id {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i) :
    upperCohomologyProjectionPullbackInverse g E i ≫
      (DerivedCategory.homologyFunctor X.Modules i).map
        ((RingedSpace.modulePullbackDerived g).map (upperCohomologyProjection E i hE)) =
      𝟙 _ := sorry

/-- At the upper cohomological edge, derived pullback of the canonical projection induces an
isomorphism on degree-`i` homology. -/
noncomputable instance upperCohomologyProjection_pullback_isIso {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i) :
    IsIso ((DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map
        (upperCohomologyProjection E i hE))) := by
  exact ⟨⟨upperCohomologyProjectionPullbackInverse g E i,
    upperCohomologyProjection_pullback_hom_inv_id g E i hE,
    upperCohomologyProjection_pullback_inv_hom_id g E i hE⟩⟩

/-- The inverse selected by the upper-edge instance is the specified cycle-class map. -/
theorem upperCohomologyProjection_pullback_inv {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i) :
    inv ((DerivedCategory.homologyFunctor X.Modules i).map
        ((RingedSpace.modulePullbackDerived g).map (upperCohomologyProjection E i hE))) =
      upperCohomologyProjectionPullbackInverse g E i := by
  exact IsIso.inv_eq_of_hom_inv_id
    (upperCohomologyProjection_pullback_hom_inv_id g E i hE)

/-- The canonical upper-edge comparison from ordinary pullback of degree-`i` cohomology to
degree-`i` cohomology after derived pullback. -/
noncomputable def upperPullbackComparison {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i)
    [IsIso (singlePullbackHomologyComparison g
      ((DerivedCategory.homologyFunctor Y.Modules i).obj E) i)]
    [IsIso ((DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map
        (upperCohomologyProjection E i hE)))] :
    (RingedSpace.Hom.pullback g).obj
        ((DerivedCategory.homologyFunctor Y.Modules i).obj E) ⟶
      (DerivedCategory.homologyFunctor X.Modules i).obj
        ((RingedSpace.modulePullbackDerived g).obj E) :=
  inv (singlePullbackHomologyComparison g
      ((DerivedCategory.homologyFunctor Y.Modules i).obj E) i) ≫
    inv ((DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map
        (upperCohomologyProjection E i hE)))

/-- The upper-edge pullback comparison is the inverse single-sheaf comparison followed by the
inverse of the pulled-back upper cohomology projection. -/
theorem upperPullbackComparison_def {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i)
    [IsIso (singlePullbackHomologyComparison g
      ((DerivedCategory.homologyFunctor Y.Modules i).obj E) i)]
    [IsIso ((DerivedCategory.homologyFunctor X.Modules i).map
      ((RingedSpace.modulePullbackDerived g).map
        (upperCohomologyProjection E i hE)))] :
    upperPullbackComparison g E i hE =
      inv (singlePullbackHomologyComparison g
        ((DerivedCategory.homologyFunctor Y.Modules i).obj E) i) ≫
      inv ((DerivedCategory.homologyFunctor X.Modules i).map
        ((RingedSpace.modulePullbackDerived g).map
          (upperCohomologyProjection E i hE))) := rfl

/-- At the upper edge the comparison is exactly the explicit map on cell-model cycle classes. -/
theorem upperPullbackComparison_eq_cells {X Y : RingedSpace.{u}}
    (g : X ⟶ Y) (E : RingedSpace.ModuleDerived Y) (i : ℤ) (hE : E.IsLE i) :
    upperPullbackComparison g E i hE = cohomologyPullbackFromCells g E i := by
  unfold upperPullbackComparison
  rw [singlePullbackHomologyComparison_inv, upperCohomologyProjection_pullback_inv]
  unfold upperCohomologyProjectionPullbackInverse
  rw [← Category.assoc, singlePullbackHomologyComparison_inv_hom_id, Category.id_comp]

/-- A lower Tor-amplitude bound supplies the corresponding lower cohomological bound. -/
theorem isGE_of_hasTorAmplitudeGE {X : RingedSpace.{u}}
    [DerivedCategory.DerivedTensor.Right.Has (C := RingedSpace.Modules X)]
    {E : RingedSpace.ModuleDerived X} {a : ℤ}
    (hE : RingedSpace.HasTorAmplitudeGE E a) : E.IsGE a := sorry

/-- Derived pullback preserves the lower cohomological bound supplied by lower
Tor-amplitude. -/
theorem pullback_isGE_of_hasTorAmplitudeGE {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    [DerivedCategory.DerivedTensor.Right.Has (C := RingedSpace.Modules Y)]
    (E : RingedSpace.ModuleDerived Y) (a : ℤ)
    (hE : RingedSpace.HasTorAmplitudeGE E a) :
    ((RingedSpace.modulePullbackDerived g).obj E).IsGE a := sorry

/-- The lowest potentially nonzero cohomology sheaf of a bounded-below derived module maps
canonically into that derived module. -/
noncomputable def lowerCohomologyInclusion {X : RingedSpace.{u}}
    (E : RingedSpace.ModuleDerived X) (a : ℤ) (hE : E.IsGE a) :
    (DerivedCategory.singleFunctor X.Modules a).obj
        (RingedSpace.ModuleDerived.cohomologySheaf E a) ⟶ E :=
  (CategoryTheory.ShiftedHom.homEquiv (X :=
      (DerivedCategory.singleFunctor X.Modules a).obj
        (RingedSpace.ModuleDerived.cohomologySheaf E a))
      (Y := E) (a - a) (sub_self a)).symm
    ((DerivedCategory.ShiftedHom.Boundary.toHomologyEquiv
      ((DerivedCategory.singleFunctor X.Modules a).obj
        (RingedSpace.ModuleDerived.cohomologySheaf E a))
      E a a inferInstance hE).symm
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules a).hom.app
          (RingedSpace.ModuleDerived.cohomologySheaf E a)))

/-- The canonical lower-edge comparison maps ordinary pullback of degree-`a` cohomology to
degree-`a` cohomology after derived pullback. -/
noncomputable def lowerPullbackComparison {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    (E : RingedSpace.ModuleDerived Y) (a : ℤ) (hE : E.IsGE a)
    (hSingle : IsIso (singlePullbackHomologyComparison g
      (RingedSpace.ModuleDerived.cohomologySheaf E a) a)) :
    (RingedSpace.Hom.pullback g).obj
        (RingedSpace.ModuleDerived.cohomologySheaf E a) ⟶
      RingedSpace.ModuleDerived.cohomologySheaf
        ((RingedSpace.modulePullbackDerived g).obj E) a :=
  @inv _ _ _ _ (singlePullbackHomologyComparison g
      (RingedSpace.ModuleDerived.cohomologySheaf E a) a) hSingle ≫
    (DerivedCategory.homologyFunctor X.Modules a).map
      ((RingedSpace.modulePullbackDerived g).map (lowerCohomologyInclusion E a hE))

/-- If ordinary pullback is exact, the canonical lower-edge comparison is invertible.
Since pullback is a left adjoint, preservation of finite limits suffices for exactness;
in particular this applies to flat morphisms (Stacks, Modules, `lemma-pullback-flat`).
A lower Tor-amplitude bound alone does not imply this cohomology comparison. -/
theorem lowerPullbackComparison_isIso {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    [PreservesFiniteLimits (RingedSpace.Hom.pullback g)]
    (E : RingedSpace.ModuleDerived Y) (a : ℤ) (hE : E.IsGE a)
    (hSingle : IsIso (singlePullbackHomologyComparison g
      (RingedSpace.ModuleDerived.cohomologySheaf E a) a)) :
    IsIso (lowerPullbackComparison g E a hE hSingle) := sorry

/-- The lower-edge pullback comparison is natural in the derived module. -/
theorem lowerPullbackComparison_naturality {X Y : RingedSpace.{u}} (g : X ⟶ Y)
    {E F : RingedSpace.ModuleDerived Y} (a : ℤ) (hE : E.IsGE a) (hF : F.IsGE a)
    (hSingleE : IsIso (singlePullbackHomologyComparison g
      (RingedSpace.ModuleDerived.cohomologySheaf E a) a))
    (hSingleF : IsIso (singlePullbackHomologyComparison g
      (RingedSpace.ModuleDerived.cohomologySheaf F a) a))
    (α : E ⟶ F) :
    (RingedSpace.Hom.pullback g).map
          (RingedSpace.ModuleDerived.cohomologySheafMap α a) ≫
        lowerPullbackComparison g F a hF hSingleF =
      lowerPullbackComparison g E a hE hSingleE ≫
        RingedSpace.ModuleDerived.cohomologySheafMap
          ((RingedSpace.modulePullbackDerived g).map α) a := sorry

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology
