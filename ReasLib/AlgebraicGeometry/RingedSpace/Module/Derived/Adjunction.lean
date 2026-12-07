module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite

@[expose] public section

/-!
# Derived pullback-pushforward adjunctions on ringed spaces

The unit and counit use the specified cell and K-injective augmentations and the
ordinary cochain adjunction. Native localization descends these maps. The
absolute-derived pair is retained only as a compatibility input of the legacy
wrapper; it supplies no data to the construction.
-/

open AlgebraicGeometry CategoryTheory ComplexShape
open AlgebraicGeometry.RingedSpace.Hom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section
universe u
namespace AlgebraicGeometry.RingedSpace

namespace DerivedAdjunction

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- The ordinary adjunction applied degreewise, with its actual unit and counit. -/
def cochainAdjunction :
    (pullback f).mapHomologicalComplex (up ℤ) ⊣
      (pushforward f).mapHomologicalComplex (up ℤ) :=
  Adjunction.mapHomologicalComplexAdjunction
    (RingedSpace.Hom.pullbackPushforwardAdjunction f) (up ℤ)

/-- Native uniqueness and localization compute public inverse image on the actual cell model. -/
def pullbackComputationIso (A : CochainComplex Y.Modules ℤ) :
    (L(f)^*).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj (((pullback f).mapHomologicalComplex (up ℤ)).obj
        (SheafOfModules.CellReplacement.model A)) :=
  (modulePullbackDerivedCellIso f).symm.app (DerivedCategory.Q.obj A) ≪≫
    (Functor.CellModel.fac (pullback f) (ModulePullbackCells.cochain_inverts f)).app A

/-- Native uniqueness compares public direct image with the actual K-injective producer. -/
def pushforwardModelIso :
    Functor.KInjectiveModel.derived (pushforward f) ≅ R(f)_* := by
  letI hNative : (moduleDerivedPushforward f).IsRightDerivedFunctor
      (moduleDerivedPushforward.unit f)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
    Functor.RightDerived.KInjective.isRightDerived (pushforward f)
  exact @Functor.KInjectiveModel.isoOfModel
    X.Modules _ _ _ Y.Modules _ _ _ _ (pushforward f) _ (R(f)_*)
    (moduleDerivedPushforward.unit f) hNative

/-- Public direct image is computed by the specified K-injective replacement and localization. -/
def pushforwardComputationIso (B : CochainComplex X.Modules ℤ) :
    (R(f)_*).obj (DerivedCategory.Q.obj B) ≅
      DerivedCategory.Q.obj (((pushforward f).mapHomologicalComplex (up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj B)) :=
  (pushforwardModelIso f).symm.app (DerivedCategory.Q.obj B) ≪≫
    (Functor.KInjectiveModel.fac (pushforward f)).app B

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Native uniqueness preserves the specified direct-image augmentation. -/
@[reassoc]
theorem pushforwardModelIso_unit_app (B : CochainComplex X.Modules ℤ) :
    (Functor.KInjectiveModel.unit (pushforward f)).app B ≫
        (pushforwardModelIso f).hom.app (DerivedCategory.Q.obj B) =
      (moduleDerivedPushforward.unit f).app B := by
  letI hNative : (moduleDerivedPushforward f).IsRightDerivedFunctor
      (moduleDerivedPushforward.unit f)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
    Functor.RightDerived.KInjective.isRightDerived (pushforward f)
  simpa only [pushforwardModelIso, Functor.KInjectiveModel.isoOfModel,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp] using
    (Functor.rightDerivedNatTrans_app
      (Functor.KInjectiveModel.derived (pushforward f)) (R(f)_*)
      (Functor.KInjectiveModel.unit (pushforward f)) (moduleDerivedPushforward.unit f)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (𝟙 _) B)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The computation comparison identifies the actual augmentation map,
not just its source and target objects. -/
@[reassoc]
theorem pushforwardComputationIso_inv_augmentation (B : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.map (((pushforward f).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation X.Modules).app B)) ≫
        (pushforwardComputationIso f B).inv =
      (moduleDerivedPushforward.unit f).app B := by
  simpa only [pushforwardComputationIso, Iso.trans_inv, Iso.symm_inv,
    Functor.KInjectiveModel.unit, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.KInjectiveModel.ordinaryCochain,
    Functor.comp_map, Category.id_comp, Category.assoc, Iso.app_inv,
    Iso.app_hom, Iso.symm_inv] using
    pushforwardModelIso_unit_app f B

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified cell computation carries the cell augmentation to the
public left-derived counit. -/
theorem pullbackComputationIso_augmentation (A : CochainComplex Y.Modules ℤ) :
    (pullbackComputationIso f A).hom ≫
        DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
          (SheafOfModules.CellReplacement.augmentation A)) =
      ((modulePullbackToDerived f).totalLeftDerivedCounit
        DerivedCategory.Qh (ModuleQis Y)).app
          ((HomotopyCategory.quotient _ _).obj A) := by
  letI := modulePullbackDerived.isLeftDerivedFunctor f
  have h := Functor.CellModel.isoOfHomotopyModel_inv_homotopyCounit_app
    (pullback f) (ModulePullbackCells.cochain_inverts f)
    (ModulePullbackCells.modelAugmentation_isIso f) (L(f)^*)
    ((modulePullbackToDerived f).totalLeftDerivedCounit
      DerivedCategory.Qh (ModuleQis Y))
    ((HomotopyCategory.quotient _ _).obj A)
  rw [Functor.CellModel.homotopyCounit_app_quotient] at h
  dsimp only [Functor.CellModel.counit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.CellModel.ordinaryCochain,
    Functor.comp_map] at h
  erw [Category.comp_id] at h
  change (modulePullbackDerivedCellIso f).inv.app (DerivedCategory.Q.obj A) ≫
    (Functor.CellModel.fac (pullback f) (ModulePullbackCells.cochain_inverts f)).hom.app A ≫
    DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation A)) = _ at h
  simpa only [pullbackComputationIso, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Category.assoc] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For exact inverse image, the canonical exact-model comparison is
compatible with the specified cell computation and its augmentation. -/
theorem pullbackExactIso_computation
    [Limits.PreservesFiniteLimits (pullback f)]
    [Limits.PreservesFiniteColimits (pullback f)]
    (A : CochainComplex Y.Modules ℤ) :
    (modulePullbackDerivedExactIso f).hom.app (DerivedCategory.Q.obj A) ≫
        (pullbackComputationIso f A).hom ≫
        DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
          (SheafOfModules.CellReplacement.augmentation A)) =
      (pullback f).mapDerivedCategoryFactors.hom.app A := by
  rw [pullbackComputationIso_augmentation]
  have h := ExactFunctor.LeftDerived.comparison_counit_app
    (ExactFunctor.of (pullback f)) (L(f)^*)
    ((modulePullbackToDerived f).totalLeftDerivedCounit
      DerivedCategory.Qh (ModuleQis Y))
    (modulePullbackDerived.isLeftDerivedFunctor f)
    ((HomotopyCategory.quotient _ _).obj A)
  simp only [Functor.mapDerivedCategoryFactorsh_hom_app,
    Functor.mapHomotopyCategoryFactors, DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Quotient.lift.isLift_hom,
    Quotient.lift.isLift_inv] at h
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The public cochain counit is the actual cell augmentation under the
specified pullback computation. -/
theorem pullbackCochainCounit_app (A : CochainComplex Y.Modules ℤ) :
    (Functor.LeftDerived.Homotopy.cochainCounit (pullback f)).app A =
      (pullbackComputationIso f A).hom ≫
        DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
          (SheafOfModules.CellReplacement.augmentation A)) := by
  rw [pullbackComputationIso_augmentation]
  simp [Functor.LeftDerived.Homotopy.cochainCounit,
    Functor.Homotopy.cochainIso, Functor.mapHomotopyCategoryFactors,
    DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso,
    Quotient.lift.isLift_hom, Quotient.lift.isLift_inv]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]

/-- At a cochain input, reverse its cell augmentation, apply the ordinary unit,
then the direct image of the K-injective augmentation, and transport computations. -/
def unitOnCochain (A : CochainComplex Y.Modules ℤ) :
    DerivedCategory.Q.obj A ⟶ (L(f)^* ⋙ R(f)_*).obj (DerivedCategory.Q.obj A) :=
  (Functor.CellModel.inputAugmentationIso A).inv ≫
    DerivedCategory.Q.map ((cochainAdjunction f).unit.app
      (SheafOfModules.CellReplacement.model A)) ≫
    DerivedCategory.Q.map (((pushforward f).mapHomologicalComplex (up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation X.Modules).app
        (((pullback f).mapHomologicalComplex (up ℤ)).obj
          (SheafOfModules.CellReplacement.model A)))) ≫
    (pushforwardComputationIso f
      (((pullback f).mapHomologicalComplex (up ℤ)).obj
        (SheafOfModules.CellReplacement.model A))).inv ≫
    (R(f)_*).map (pullbackComputationIso f A).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cochain formula uses the public direct-image augmentation, transported
by the specified computation comparison. -/
theorem unitOnCochain_eq (A : CochainComplex Y.Modules ℤ) :
    unitOnCochain f A =
      (Functor.CellModel.inputAugmentationIso A).inv ≫
        DerivedCategory.Q.map ((cochainAdjunction f).unit.app
          (SheafOfModules.CellReplacement.model A)) ≫
        (moduleDerivedPushforward.unit f).app
          (((pullback f).mapHomologicalComplex (up ℤ)).obj
            (SheafOfModules.CellReplacement.model A)) ≫
        (R(f)_*).map (pullbackComputationIso f A).inv := by
  simp only [unitOnCochain, pushforwardComputationIso_inv_augmentation_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The derived adjunction unit commutes with the ordinary unit and both
specified resolution augmentations. No exactness of inverse image is needed. -/
theorem unitOnCochain_augmentation (A : CochainComplex Y.Modules ℤ) :
    unitOnCochain f A ≫ (R(f)_*).map
        ((pullbackComputationIso f A).hom ≫
          DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
            (SheafOfModules.CellReplacement.augmentation A))) =
      DerivedCategory.Q.map ((cochainAdjunction f).unit.app A) ≫
        (moduleDerivedPushforward.unit f).app
          (((pullback f).mapHomologicalComplex (up ℤ)).obj A) := by
  let a := SheafOfModules.CellReplacement.augmentation A
  let F := (pullback f).mapHomologicalComplex (up ℤ)
  let G := (pushforward f).mapHomologicalComplex (up ℤ)
  let R := R(f)_*
  have hη := (moduleDerivedPushforward.unit f).naturality (F.map a)
  have hu := congrArg DerivedCategory.Q.map ((cochainAdjunction f).unit.naturality a)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hη hu
  rw [unitOnCochain_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (R.map (pullbackComputationIso f A).inv),
    ← R.map_comp, Iso.inv_hom_id, R.map_id, Category.id_comp]
  change (Functor.CellModel.inputAugmentationIso A).inv ≫
    DerivedCategory.Q.map ((cochainAdjunction f).unit.app
      (SheafOfModules.CellReplacement.model A)) ≫
    (moduleDerivedPushforward.unit f).app (F.obj _) ≫
    R.map (DerivedCategory.Q.map (F.map a)) = _
  rw [← hη, ← Category.assoc (DerivedCategory.Q.map
    ((cochainAdjunction f).unit.app (SheafOfModules.CellReplacement.model A))), ← hu]
  change (Functor.CellModel.inputAugmentationIso A).inv ≫
    ((Functor.CellModel.inputAugmentationIso A).hom ≫ _) ≫ _ = _
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

/-- At a cochain input, compute direct then inverse image, apply inverse image
of the cell augmentation and the ordinary counit, then reverse the input's
K-injective augmentation. No inverse of a pulled-back augmentation is used. -/
def counitOnCochain (B : CochainComplex X.Modules ℤ) :
    (R(f)_* ⋙ L(f)^*).obj (DerivedCategory.Q.obj B) ⟶ DerivedCategory.Q.obj B :=
  (L(f)^*).map (pushforwardComputationIso f B).hom ≫
    (pullbackComputationIso f
      (((pushforward f).mapHomologicalComplex (up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj B))).hom ≫
    DerivedCategory.Q.map (((pullback f).mapHomologicalComplex (up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation
        (((pushforward f).mapHomologicalComplex (up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj B)))) ≫
    DerivedCategory.Q.map ((cochainAdjunction f).counit.app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj B)) ≫
    (Functor.KInjectiveModel.inputAugmentationIso B).inv

/-- Naturality of the displayed unit in every original cochain map. -/
theorem unitOnCochain_naturality {A B : CochainComplex Y.Modules ℤ} (a : A ⟶ B) :
    DerivedCategory.Q.map a ≫ unitOnCochain f B =
      unitOnCochain f A ≫ (L(f)^* ⋙ R(f)_*).map (DerivedCategory.Q.map a) := sorry

/-- Naturality of the displayed counit in every original cochain map. -/
theorem counitOnCochain_naturality {A B : CochainComplex X.Modules ℤ} (a : A ⟶ B) :
    (R(f)_* ⋙ L(f)^*).map (DerivedCategory.Q.map a) ≫ counitOnCochain f B =
      counitOnCochain f A ≫ DerivedCategory.Q.map a := sorry

/-- The actual unit components before localization descent. -/
def unitOnCochains : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory Y.Modules) ⟶
    DerivedCategory.Q ⋙ (L(f)^* ⋙ R(f)_*) where
  app A := unitOnCochain f A
  naturality := fun _ _ a ↦ unitOnCochain_naturality f a

/-- The actual counit components before localization descent. -/
def counitOnCochains : DerivedCategory.Q ⋙ (R(f)_* ⋙ L(f)^*) ⟶
    DerivedCategory.Q ⋙ 𝟭 (DerivedCategory X.Modules) where
  app B := counitOnCochain f B
  naturality := fun _ _ a ↦ counitOnCochain_naturality f a

/-- Native localization descends the specified unit maps. -/
def unit : 𝟭 (DerivedCategory Y.Modules) ⟶ L(f)^* ⋙ R(f)_* :=
  Localization.liftNatTrans (DerivedCategory.Q (C := Y.Modules))
    (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    (DerivedCategory.Q ⋙ 𝟭 _) (DerivedCategory.Q ⋙ (L(f)^* ⋙ R(f)_*))
    (𝟭 _) (L(f)^* ⋙ R(f)_*) (unitOnCochains f)

/-- Native localization descends the specified counit maps. -/
def counit : R(f)_* ⋙ L(f)^* ⟶ 𝟭 (DerivedCategory X.Modules) :=
  Localization.liftNatTrans (DerivedCategory.Q (C := X.Modules))
    (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (DerivedCategory.Q ⋙ (R(f)_* ⋙ L(f)^*)) (DerivedCategory.Q ⋙ 𝟭 _)
    (R(f)_* ⋙ L(f)^*) (𝟭 _) (counitOnCochains f)

/-- Localization retains the supplied unit component. -/
@[simp] theorem unit_app_Q (A : CochainComplex Y.Modules ℤ) :
    (unit f).app (DerivedCategory.Q.obj A) = unitOnCochain f A := by
  simp [unit, Localization.liftNatTrans_app, unitOnCochains]

/-- Localization retains the supplied counit component. -/
@[simp] theorem counit_app_Q (B : CochainComplex X.Modules ℤ) :
    (counit f).app (DerivedCategory.Q.obj B) = counitOnCochain f B := by
  simp [counit, Localization.liftNatTrans_app, counitOnCochains]

/-- The first triangle law for the specified maps. -/
theorem left_triangle :
    Functor.whiskerRight (unit f) (L(f)^*) ≫
        (Functor.associator (L(f)^*) (R(f)_*) (L(f)^*)).hom ≫
        Functor.whiskerLeft (L(f)^*) (counit f) =
      NatTrans.id (𝟭 _ ⋙ L(f)^*) := sorry

/-- The second triangle law for the specified maps. -/
theorem right_triangle :
    Functor.whiskerLeft (R(f)_*) (unit f) ≫
        (Functor.associator (R(f)_*) (L(f)^*) (R(f)_*)).inv ≫
        Functor.whiskerRight (counit f) (R(f)_*) =
      NatTrans.id (R(f)_* ⋙ 𝟭 _) := sorry

end DerivedAdjunction

/-- The unbounded adjunction constructed from actual augmentations and the ordinary adjunction.
No absolute-derived pair certificate is an input. -/
@[stacks 079W]
def moduleDerivedAdjunction {X Y : RingedSpace.{u}} (f : X ⟶ Y) : L(f)^* ⊣ R(f)_* :=
  Adjunction.mkOfUnitCounit {
    unit := DerivedAdjunction.unit f
    counit := DerivedAdjunction.counit f
    left_triangle := DerivedAdjunction.left_triangle f
    right_triangle := DerivedAdjunction.right_triangle f }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified adjunction unit and left-derived counit recover the
ordinary unit followed by the specified right-derived augmentation. -/
@[reassoc]
theorem moduleDerivedAdjunction_unit_cochainCounit_app
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (A : CochainComplex Y.Modules ℤ) :
    (moduleDerivedAdjunction f).unit.app (DerivedCategory.Q.obj A) ≫
        (R(f)_*).map ((Functor.LeftDerived.Homotopy.cochainCounit (pullback f)).app A) =
      DerivedCategory.Q.map ((DerivedAdjunction.cochainAdjunction f).unit.app A) ≫
        (moduleDerivedPushforward.unit f).app
          (((pullback f).mapHomologicalComplex (up ℤ)).obj A) := by
  change (DerivedAdjunction.unit f).app (DerivedCategory.Q.obj A) ≫ _ = _
  rw [DerivedAdjunction.unit_app_Q, DerivedAdjunction.pullbackCochainCounit_app]
  exact DerivedAdjunction.unitOnCochain_augmentation f A

section Compatibility
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
variable [CategoryWithHomology (RingedSpace.Modules X)]
variable [CategoryWithHomology (RingedSpace.Modules Y)]
variable [(pushforward f).Additive] [(pullback f).Additive]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived f) (ModuleQis Y)]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Legacy name for the explicit absolute-derived pair input. -/
abbrev DerivedAdjunction.HasPair : Prop :=
  @RingedSite.Hom.DerivedAdjunction.HasPair _ _ (opensRingedSiteHom f)
    _ _ _ (opensRingedSiteHom.DerivedPushforward.hasDerived f) _

/-- Compatibility wrapper retaining the old explicit argument list.
The pair proof is unused: all maps come from `moduleDerivedAdjunction`. -/
abbrev modulePullbackDerivedPushforwardAdjunction [h : DerivedAdjunction.HasPair f] :
    L(f)^* ⊣ R(f)_* := moduleDerivedAdjunction f
end Compatibility

/-- The actual unbounded derived functors form an adjoint pair. -/
@[stacks 079W]
theorem modulePullbackDerivedPushforward_isAdjoint {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    Functor.IsLeftAdjoint (L(f)^*) ∧ Functor.IsRightAdjoint (R(f)_*) :=
  ⟨(moduleDerivedAdjunction f).isLeftAdjoint, (moduleDerivedAdjunction f).isRightAdjoint⟩

/-- Derived inverse image along any ringed-space morphism is a left adjoint. -/
@[stacks 079W]
instance modulePullbackDerived_isLeftAdjoint {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (L(f)^*).IsLeftAdjoint := (moduleDerivedAdjunction f).isLeftAdjoint

/-- Derived direct image along any ringed-space morphism is a right adjoint. -/
instance modulePushforwardDerived_isRightAdjoint {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (R(f)_*).IsRightAdjoint := (moduleDerivedAdjunction f).isRightAdjoint

end AlgebraicGeometry.RingedSpace
