module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Existence
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived change of rings on a fixed site

A morphism of commutative structure sheaves determines extension of scalars on module sheaves.
This file exposes its canonical total left derived functor without requiring downstream files to
rebuild adjoint or derived-functor instances.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe u v w z uX vX uY vY

namespace RingedSite.Hom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- An explicit model for derived module pullback along a ringed-site morphism.

The model carries the derived functor and its localization counit as concrete data. Unlike
`modulePullbackDerived`, it does not choose a functor from the proposition
`HasLeftDerivedFunctor`; downstream constructions can therefore keep a specified model stable. -/
@[stacks 05SA "explicit ringed-site derived pullback model"]
abbrev PullbackModel (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [((f.modulePushforward.{z}).IsRightAdjoint)] :=
  CategoryTheory.Functor.LeftDerived.Model
      (modulePullbackToDerived.{z} f)
      (moduleLocalization.{z} Y)
      (ModuleQis.{z} Y)

section Model

variable {f : Hom X Y}
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [((f.modulePushforward.{z}).IsRightAdjoint)]

/-- The concrete derived pullback functor carried by an explicit model. -/
@[stacks 05SA "derived pullback functor from an explicit model"]
noncomputable abbrev pullbackOfModel (M : PullbackModel f) :
    ModuleDerived.{z} Y ⥤ ModuleDerived.{z} X :=
  M.functor

/-- The localization counit carried by an explicit derived pullback model. -/
@[stacks 05SA "derived pullback model counit"]
abbrev pullbackOfModel_counit (M : PullbackModel f) :=
  M.counit

/-- The universal-property witness carried by an explicit derived pullback model. -/
@[stacks 05SA "derived pullback model universal property"]
abbrev pullbackOfModel_isLeftDerived (M : PullbackModel f) :=
  M.isLeftDerived

end Model

section CoefficientLiftModelData

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [UnivLE.{max uX vX, max w z}] [UnivLE.{max uY vY, max w z}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{max w z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [HasSheafify Y.siteTopology AddCommGrpCat.{max w z}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable (f : Hom X Y) [(f.modulePushforward.{max w z}).IsRightAdjoint]

/-- Concrete, larger-universe replacement data for an arbitrary ringed-site
morphism.  The replacement and augmentation are the ULift coefficient model;
the pullback complex is the actual degreewise module pullback.  This package is
an incremental entrance for callers that need to retain the displayed model,
without changing the old automatic derived-functor instance. -/
noncomputable def coefficientLiftCellReplacementData :
    RingedSite.Hom.CoefficientLiftPullbackCellData f :=
  RingedSite.Hom.coefficientLiftPullbackCellData f

noncomputable def coefficientLiftPullbackComplex :
    CochainComplex (ModuleCat.{max w z} Y) ℤ ⥤
      CochainComplex (ModuleCat.{max w z} X) ℤ :=
  RingedSite.Hom.coefficientLiftModulePullbackComplex f

/-- The larger-universe general-ring model uses the existing coefficient-lift
localization owner, including its specified augmentation-based counit. -/
def coefficientLiftPullbackModel :
    Functor.LeftDerived.Model (modulePullbackToDerived.{max w z} f)
      (moduleLocalization.{max w z} Y) (ModuleQis.{max w z} Y) :=
  DerivedExistence.GeneralCoefficient.pullbackModel.{uX, vX, uY, vY, w, z} f

/-- Assemble the default existence certificate from the concrete model. The old
same-universe and commutative entry points retain their signatures. -/
instance (priority := 1150) modulePullbackToDerivedHasLeftDerivedOfCoefficientLift :
    Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{max w z} f)
      (ModuleQis.{max w z} Y) := by
  let M := coefficientLiftPullbackModel.{w, z, uX, vX, uY, vY} f
  letI := M.isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := M.functor) (α := M.counit)

/-- The automatic derived selection is canonically compared with the fixed
larger-universe model by the universal property, preserving its counit. -/
def coefficientLiftPullbackDerivedIsoModel :
    modulePullbackDerived.{max w z} f ≅
      (coefficientLiftPullbackModel.{w, z, uX, vX, uY, vY} f).functor :=
  Functor.LeftDerived.Model.iso
    ⟨modulePullbackDerived.{max w z} f,
      (modulePullbackToDerived.{max w z} f).totalLeftDerivedCounit
        (moduleLocalization.{max w z} Y) (ModuleQis.{max w z} Y), inferInstance⟩
    (coefficientLiftPullbackModel.{w, z, uX, vX, uY, vY} f)

/-- The automatic comparison intertwines the two specified localization counits. -/
@[reassoc]
theorem coefficientLiftPullbackDerivedIsoModel_counit :
    Functor.whiskerLeft (moduleLocalization.{max w z} Y)
        (coefficientLiftPullbackDerivedIsoModel.{w, z, uX, vX, uY, vY} f).hom ≫
          (coefficientLiftPullbackModel.{w, z, uX, vX, uY, vY} f).counit =
      (modulePullbackToDerived.{max w z} f).totalLeftDerivedCounit
        (moduleLocalization.{max w z} Y) (ModuleQis.{max w z} Y) :=
  Functor.LeftDerived.Model.iso_hom_counit
    ⟨modulePullbackDerived.{max w z} f,
      (modulePullbackToDerived.{max w z} f).totalLeftDerivedCounit
        (moduleLocalization.{max w z} Y) (ModuleQis.{max w z} Y), inferInstance⟩
    (coefficientLiftPullbackModel.{w, z, uX, vX, uY, vY} f)

end CoefficientLiftModelData

end RingedSite.Hom

namespace RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{max u v, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {O O' : Sheaf J RingCat.{w}}

/-- The explicit derived pullback model for a same-site ring-sheaf map. -/
@[stacks 05SA "same-site explicit derived pullback model"]
abbrev PullbackModel (α : O ⟶ O')
    [((hom α).modulePushforward.{z}).IsRightAdjoint] :=
  RingedSite.Hom.PullbackModel (f := hom α)

/-- The concrete derived pullback functor selected by a same-site explicit model. -/
@[stacks 05SA "same-site derived pullback from an explicit model"]
noncomputable abbrev pullbackOfModel {α : O ⟶ O'}
    [((hom α).modulePushforward.{z}).IsRightAdjoint] (M : PullbackModel α) :=
  RingedSite.Hom.pullbackOfModel M

/-- The source-level extension of scalars along `α` admits a total left-derived functor.  This is an
existence gate; use `PullbackModel` when downstream data must retain a specified model. -/
@[stacks 06YY "existence of same-site derived extension of arbitrary rings"]
abbrev HasPullbackDerived (α : O ⟶ O')
    [((hom α).modulePushforward.{z}).IsRightAdjoint] : Prop :=
  Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{z} (hom α))
    (RingedSite.Hom.ModuleQis.{z} (RingedSite.ofRingSheaf J O))

/-- Same-site restriction of scalars for arbitrary ring sheaves is the canonical right adjoint
of module pullback when the coefficient universe fits in the module universe. This bound ensures
that scalar extension can still have section carriers in the requested module universe; the
sheafification hypotheses allow its sectionwise construction to be sheafified on this site. -/
@[stacks 06YY "same-site restriction of arbitrary rings is right adjoint"]
instance modulePushforwardIsRightAdjoint [UnivLE.{w, z}]
    [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}] (α : O ⟶ O') :
    ((hom α).modulePushforward.{z}).IsRightAdjoint := by
  let φ := SheafOfModules.ChangeOfRings.homOverId α
  letI : (PresheafOfModules.pushforward.{z} φ.hom).IsRightAdjoint := by
    change (PresheafOfModules.restrictScalars.{z} α.hom).IsRightAdjoint
    exact PresheafOfModules.ChangeOfRings.restrictScalars_isRightAdjoint_of_univLE α.hom
  exact (SheafOfModules.PullbackConstruction.adjunction φ).isRightAdjoint

/-- Same-site extension of scalars for arbitrary ring sheaves admits its unbounded total left
derived functor. -/
@[stacks 06YY "same-site derived change of arbitrary rings"]
theorem modulePullbackToDerived_hasLeftDerived [UnivLE.{w, z}] (α : O ⟶ O') :
    HasPullbackDerived.{u, v, w, z} α := sorry

/-- Typeclass owner for total derived same-site extension of scalars for ring sheaves. -/
@[stacks 06YY "same-site arbitrary-ring pullback has a left derived functor"]
instance modulePullbackToDerivedHasLeftDerived [UnivLE.{w, z}] (α : O ⟶ O') :
    HasPullbackDerived.{u, v, w, z} α :=
  modulePullbackToDerived_hasLeftDerived α

/-- The canonical unbounded derived extension of scalars along a morphism of ring sheaves. -/
@[stacks 06YY "same-site derived extension of arbitrary rings"]
noncomputable abbrev pullbackDerived (α : O ⟶ O')
    [((hom α).modulePushforward.{z}).IsRightAdjoint]
    [HasPullbackDerived.{u, v, w, z} α] :
    RingedSite.Hom.ModuleDerived.{z} (RingedSite.ofRingSheaf J O) ⥤
      RingedSite.Hom.ModuleDerived.{z} (RingedSite.ofRingSheaf J O') :=
  RingedSite.Hom.modulePullbackDerived.{z} (hom α)

end RingedSite.SameSite

namespace SheafOfModules.RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {O O' : Sheaf J CommRingCat.{w}}

/-- The explicit derived pullback model for a same-site commutative ring-sheaf map. -/
@[stacks 05SA "commutative same-site explicit derived pullback model"]
abbrev PullbackModel (α : O ⟶ O')
    [((sameSiteHom α).modulePushforward.{z}).IsRightAdjoint] :=
  RingedSite.Hom.PullbackModel (f := sameSiteHom α)

/-- The concrete derived pullback functor selected by a commutative explicit model. -/
@[stacks 05SA "commutative same-site derived pullback from an explicit model"]
noncomputable abbrev pullbackOfModel {α : O ⟶ O'}
    [((sameSiteHom α).modulePushforward.{z}).IsRightAdjoint] (M : PullbackModel α) :=
  RingedSite.Hom.pullbackOfModel M

/-- The commutative same-site pullback admits a selected total left-derived model. -/
@[stacks 06YY "existence of same-site commutative derived extension"]
abbrev HasPullbackDerived (α : O ⟶ O')
    [((sameSiteHom α).modulePushforward.{z}).IsRightAdjoint] : Prop :=
  Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{z} (sameSiteHom α))
    (RingedSite.Hom.ModuleQis.{z} (RingedSite.ofCommRingSheaf J O))

/-- Same-site restriction of scalars is the canonical right adjoint of module pullback. -/
@[stacks 06YY "same-site commutative restriction is right adjoint"]
instance modulePushforwardIsRightAdjoint [UnivLE.{w, z}] (α : O ⟶ O') :
    ((sameSiteHom α).modulePushforward.{z}).IsRightAdjoint :=
  _root_.RingedSite.SameSite.modulePushforwardIsRightAdjoint (ringSheafMap α)

/-- Same-site extension of scalars admits its canonical unbounded total left derived functor. -/
@[stacks 06YY "same-site change of rings"]
theorem modulePullbackToDerived_hasLeftDerived [UnivLE.{w, z}] (α : O ⟶ O') :
    HasPullbackDerived.{u, v, w, z} α :=
  _root_.RingedSite.SameSite.modulePullbackToDerived_hasLeftDerived (ringSheafMap α)

/-- Typeclass owner for the total left derived same-site extension-of-scalars functor. -/
@[stacks 06YY "same-site commutative pullback has a left derived functor"]
instance modulePullbackToDerivedHasLeftDerived [UnivLE.{w, z}] (α : O ⟶ O') :
    HasPullbackDerived.{u, v, w, z} α :=
  modulePullbackToDerived_hasLeftDerived α

/-- The canonical unbounded derived extension of scalars along `α : O ⟶ O'`. -/
@[stacks 06YY "same-site derived extension of scalars"]
noncomputable abbrev pullbackDerived (α : O ⟶ O')
    [((sameSiteHom α).modulePushforward.{z}).IsRightAdjoint]
    [HasPullbackDerived.{u, v, w, z} α] :
    RingedSite.Hom.ModuleDerived.{z} (RingedSite.ofCommRingSheaf J O) ⥤
      RingedSite.Hom.ModuleDerived.{z} (RingedSite.ofCommRingSheaf J O') :=
  RingedSite.Hom.modulePullbackDerived.{z} (sameSiteHom α)

end SheafOfModules.RingedSite.SameSite

namespace RingedSite.Hom

section CellModel

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [HasSheafify JX AddCommGrpCat.{w}] [HasSheafify JY AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (f : Hom (RingedSite.ofCommRingSheaf JX OX) (RingedSite.ofCommRingSheaf JY OY))
variable [(f.modulePushforward.{w}).IsRightAdjoint]

omit [UnivLE.{max uX vX, w}] in
/-- The actual cell replacement preserves quasi-isomorphisms, by its augmentation square. -/
theorem modulePullbackCellModel_replacement_quasiIso
    {K L : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ}
    (a : K ⟶ L) [QuasiIso a] :
    QuasiIso (SheafOfModules.CellReplacement.modelMap a) := by
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso K
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso L
  haveI : QuasiIso (SheafOfModules.CellReplacement.modelMap a ≫
      SheafOfModules.CellReplacement.augmentation L) := by
    rw [SheafOfModules.CellReplacement.modelMap_augmentation]
    infer_instance
  exact quasiIso_of_comp_right (SheafOfModules.CellReplacement.modelMap a)
    (SheafOfModules.CellReplacement.augmentation L)

/-- Pullback of the specified K-flat cell replacement inverts quasi-isomorphisms. -/
theorem modulePullbackCellModel_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))
      (up ℤ)).IsInvertedBy (Functor.CellModel.cochain (C := D) (J := JY)
      (R := SheafOfModules.RingedSite.ringSheaf JY OY) (modulePullback.{w} f)) := by
  intro K L a ha
  letI : QuasiIso a := ha
  have hmap := modulePullbackComplex.map_quasiIso (C := C) (D := D)
    (JX := JX) (JY := JY) (OX := OX) (OY := OY) f
    (SheafOfModules.RingedSite.CellReplacement.model_isKFlat (J := JY) (O := OY) K)
    (SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat (J := JY) (O := OY) K)
    (SheafOfModules.RingedSite.CellReplacement.model_isKFlat (J := JY) (O := OY) L)
    (SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat (J := JY) (O := OY) L)
    (SheafOfModules.CellReplacement.modelMap a)
    (modulePullbackCellModel_replacement_quasiIso (D := D) (JY := JY) (OY := OY) a)
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))
      (up ℤ)) _ hmap

/-- The augmentation on a specified cell model is inverted after pullback. -/
theorem modulePullbackCellModel_augmentation_isIso
    (K : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ) :
    IsIso ((Functor.CellModel.ordinaryCochain (C := D) (J := JY)
      (R := SheafOfModules.RingedSite.ringSheaf JY OY) (modulePullback.{w} f)).map
      (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model K))) := by
  have hmap := modulePullbackComplex.map_quasiIso (C := C) (D := D)
    (JX := JX) (JY := JY) (OX := OX) (OY := OY) f
    (SheafOfModules.RingedSite.CellReplacement.model_isKFlat (J := JY) (O := OY) _)
    (SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat (J := JY) (O := OY) _)
    (SheafOfModules.RingedSite.CellReplacement.model_isKFlat (J := JY) (O := OY) K)
    (SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat (J := JY) (O := OY) K)
    (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model K))
    (SheafOfModules.CellReplacement.augmentation_quasiIso _)
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))
      (up ℤ)) _ hmap

/-- A derived pullback model built from the actual functorial K-flat cell replacement.
Its objects and maps are fixed before the universal-property proof. -/
noncomputable def modulePullbackCellModel : PullbackModel.{w} f where
  functor := Functor.CellModel.derived (C := D) (J := JY)
      (R := SheafOfModules.RingedSite.ringSheaf JY OY) (modulePullback.{w} f) (modulePullbackCellModel_inverts f)
  counit := Functor.CellModel.homotopyCounit (C := D) (J := JY)
      (R := SheafOfModules.RingedSite.ringSheaf JY OY) (modulePullback.{w} f)
    (modulePullbackCellModel_inverts f)
  isLeftDerived := Functor.CellModel.isLeftDerivedHomotopy (C := D) (J := JY)
      (R := SheafOfModules.RingedSite.ringSheaf JY OY) (modulePullback.{w} f)
    (modulePullbackCellModel_inverts f) (modulePullbackCellModel_augmentation_isIso f)

/-- The existence certificate records the actual cell-derived functor and its counit. -/
instance (priority := 1100) modulePullbackToDerivedHasLeftDerivedOfCellModel :
    Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) := by
  let M := modulePullbackCellModel f
  letI := M.isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := M.functor) (α := M.counit)

/-- The existing total-derived selection is canonically the specified cell model. -/
noncomputable def modulePullbackDerivedIsoCellModel
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))] :
    modulePullbackDerived.{w} f ≅ (modulePullbackCellModel f).functor :=
  (Functor.LeftDerived.Model.iso
    ⟨modulePullbackDerived.{w} f,
      (modulePullbackToDerived.{w} f).totalLeftDerivedCounit
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)), inferInstance⟩
    (modulePullbackCellModel f))

/-- The cell-model comparison preserves the actual localization counit. -/
@[reassoc]
theorem modulePullbackDerivedIsoCellModel_counit
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))] :
    Functor.whiskerLeft (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (modulePullbackDerivedIsoCellModel f).hom ≫ (modulePullbackCellModel f).counit =
      (modulePullbackToDerived.{w} f).totalLeftDerivedCounit
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) :=
  Functor.LeftDerived.Model.iso_hom_counit
    ⟨modulePullbackDerived.{w} f,
      (modulePullbackToDerived.{w} f).totalLeftDerivedCounit
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)), inferInstance⟩
    (modulePullbackCellModel f)

end CellModel

end RingedSite.Hom

namespace SheafOfModules.RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O O' : Sheaf J CommRingCat.{w}}

/-- In the coefficient universe, prefer the actual tensor/sheafification adjunction to
an abstract existence certificate. Both sheafification hypotheses are explicit in the type. -/
instance (priority := 1200) modulePushforwardIsRightAdjointOfTensorSameUniverse
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (α : O ⟶ O') :
    ((sameSiteHom α).modulePushforward.{w}).IsRightAdjoint := by
  letI : (restrictionAlong.{u, v, w, w} α).IsRightAdjoint :=
    (explicitExtendRestrictAdj α).isRightAdjoint
  exact Functor.isRightAdjoint_of_iso
    (SheafOfModules.ChangeOfRings.pushforwardIso (ringSheafMap α)).symm

/-- The selected underived pullback is the pointwise tensor construction followed by
sheafification, with the comparison fixed by the two adjunctions. -/
def modulePullbackIsoExplicitTensor
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (α : O ⟶ O') :
    (sameSiteHom α).modulePullback.{w} ≅ explicitExtendAlong α :=
  Adjunction.leftAdjointUniq
    ((SheafOfModules.pullbackPushforwardAdjunction (ringedSiteStructureMap α)).ofNatIsoRight
      (SheafOfModules.ChangeOfRings.pushforwardIso (ringSheafMap α)))
    (explicitExtendRestrictAdj α)

/-- The same-universe default derived selection is backed by the actual K-flat cell model.
This takes precedence over the general admitted existence gate. -/
instance (priority := 1200) modulePullbackToDerivedHasLeftDerivedOfTensorCellModel
    [UnivLE.{max u v, w}] [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (α : O ⟶ O') :
    HasPullbackDerived.{u, v, w, w} α :=
  RingedSite.Hom.modulePullbackToDerivedHasLeftDerivedOfCellModel (sameSiteHom α)

end SheafOfModules.RingedSite.SameSite

namespace RingedSite.SameSite.GeneralCoefficient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {O O' : Sheaf J RingCat.{w}}
variable [UnivLE.{max u v, max w z}]
variable [HasSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- Same-site extension of arbitrary rings using the fixed general-coefficient model. -/
def pullbackModel (α : O ⟶ O') : PullbackModel.{u, v, w, max w z} α :=
  RingedSite.Hom.DerivedExistence.GeneralCoefficient.pullbackModel.{u, v, u, v, w, z} (hom α)

/-- The actual derived scalar extension, with no derived-existence parameter. -/
def pullback (α : O ⟶ O') :
    RingedSite.Hom.ModuleDerived.{max w z} (RingedSite.ofRingSheaf J O) ⥤
      RingedSite.Hom.ModuleDerived.{max w z} (RingedSite.ofRingSheaf J O') :=
  (pullbackModel.{u, v, w, z} α).functor

/-- The same-site existence gate follows from the displayed model and its fixed counit. -/
theorem hasPullbackDerived (α : O ⟶ O') : HasPullbackDerived.{u, v, w, max w z} α :=
  RingedSite.Hom.DerivedExistence.GeneralCoefficient.hasPullback.{u, v, u, v, w, z} (hom α)

/-- Computation on an input complex uses its actual coefficient-lift cell replacement. -/
def cochainComputation (α : O ⟶ O') :=
  RingedSite.Hom.DerivedExistence.GeneralCoefficient.pullbackComputation.{u, v, u, v, w, z} (hom α)

/-- The same-site counit is tied to the fixed augmentation under the quotient comparison. -/
theorem counit_cochains (α : O ⟶ O') :
    (Functor.associator (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
      (RingedSite.Hom.moduleLocalization.{max w z} (RingedSite.ofRingSheaf J O))
      (pullback.{u, v, w, z} α)).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
          (pullbackModel.{u, v, w, z} α).counit =
      Functor.LeftDerived.Deformation.counit
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
          RingedSite.Hom.moduleLocalization.{max w z} (RingedSite.ofRingSheaf J O))
        (RingedSite.Hom.GeneralCoefficientResolution.replacement.{u, v, w, z}
          (RingedSite.ofRingSheaf J O))
        (RingedSite.Hom.GeneralCoefficientResolution.augmentation.{u, v, w, z}
          (RingedSite.ofRingSheaf J O))
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
          RingedSite.Hom.modulePullbackToDerived.{max w z} (hom α))
        (pullback.{u, v, w, z} α) (cochainComputation.{u, v, w, z} α) :=
  RingedSite.Hom.DerivedExistence.GeneralCoefficient.pullbackCounit_cochains.{u, v, u, v, w, z} (hom α)

/-- Relative good models compute source-defined derived extension of arbitrary rings. -/
theorem computesAt (α : O ⟶ O')
    {K : RingedSite.Hom.ModuleHomotopy.{max w z} (RingedSite.ofRingSheaf J O)}
    (hK : RingedSite.Hom.relativeGood (RingedSite.ofRingSheaf J O) K.as) :
    Functor.LeftDerived.ComputesAt
      (RingedSite.Hom.modulePullbackToDerived.{max w z} (hom α))
      (RingedSite.Hom.ModuleQis.{max w z} (RingedSite.ofRingSheaf J O)) K :=
  RingedSite.Hom.DerivedExistence.GeneralCoefficient.computesAt.{u, v, u, v, w, z} (hom α) hK

end RingedSite.SameSite.GeneralCoefficient
