module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived pullback from K-flat models

For a morphism between commutative ringed-site presentations, pullback inverts
quasi-isomorphisms between K-flat complexes with flat terms.  Such models form a denominator
cover, so they compute the unbounded total left derived pullback.  The public API retains both
the abstract definedness statement and its canonical computation isomorphism.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open SheafOfModules.RingedSite (ringedSiteModuleCategory)
open SheafOfModules.RingedSite.KFlat

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

section CoefficientLiftCellModel

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [UnivLE.{max uX vX, max w z}] [UnivLE.{max uY vY, max w z}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{max w z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [HasSheafify Y.siteTopology AddCommGrpCat.{max w z}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable (f : Hom X Y) [(f.modulePushforward.{max w z}).IsRightAdjoint]

/-- The concrete larger-universe replacement and pullback data used together by
the derived pullback construction. -/
structure CoefficientLiftPullbackCellData (f : Hom X Y) where
  replacement :
    SheafOfModules.RingedSite.KFlat.GeneralCoefficientLiftCellData
      (R := Y.structureSheaf)
      (SheafOfModules.RingedSite.KFlat.generalCoefficientLiftModel
        (R := Y.structureSheaf))
  pullback : CochainComplex (ModuleCat.{max w z} Y) ℤ ⥤
    CochainComplex (ModuleCat.{max w z} X) ℤ

/-- The degreewise pullback on the independently larger module universe.  Its
construction is the actual additive pullback functor followed by the standard
homological-complex map; no derived existence witness is used. -/
noncomputable def coefficientLiftModulePullbackComplex :
    CochainComplex (ModuleCat.{max w z} Y) ℤ ⥤
      CochainComplex (ModuleCat.{max w z} X) ℤ :=
  modulePullbackComplex.{max w z} f

/-- Assemble the displayed replacement data with the actual pullback complex. -/
noncomputable def coefficientLiftPullbackCellData :
    CoefficientLiftPullbackCellData f where
  replacement :=
    SheafOfModules.RingedSite.KFlat.generalCoefficientLiftCellData
  pullback := coefficientLiftModulePullbackComplex f

/-- The pullback of the canonical coefficient-lift replacement map is a
quasi-isomorphism.  This is a property of the displayed free-cell model; the
map itself is the explicit image of `generalCoefficientLiftModelMap`. -/
theorem coefficientLiftCellReplacement_map_quasiIso
    {K L : CochainComplex (ModuleCat.{max w z} Y) ℤ}
    (a : generalCoefficientLiftModel (R := Y.structureSheaf) K ⟶
      generalCoefficientLiftModel (R := Y.structureSheaf) L)
    (ha : QuasiIso a) :
    QuasiIso ((coefficientLiftModulePullbackComplex f).map a) := by
  exact modulePullbackComplex.map_relativeGood_quasiIso f
    (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y K)
    (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y L) a ha

/-- The pullback of the canonical *second replacement* map is invertible after
localization.  This is the valid replacement-level comparison: the map is the
cell replacement of the canonical augmentation, rather than the ordinary
pullback of an arbitrary input augmentation. -/
theorem coefficientLiftCellReplacement_replacementMap_isIso
    (K : CochainComplex (ModuleCat.{max w z} Y) ℤ) :
    let a := generalCoefficientLiftAugmentation (R := Y.structureSheaf) K
    IsIso (((coefficientLiftModulePullbackComplex f) ⋙
      DerivedCategory.Q).map (generalCoefficientLiftModelMap a)) := by
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max w z} X) (up ℤ)) _
    (coefficientLiftCellReplacement_map_quasiIso f _
      (GeneralCoefficientResolution.map_quasiIso.{uY, vY, w, z} Y
        (generalCoefficientLiftAugmentation.{uY, vY, w, z} K)
        (GeneralCoefficientResolution.augmentation_quasiIso.{uY, vY, w, z} Y K)))

end CoefficientLiftCellModel

section GeneralRingCellModel

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{w}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify Y.siteTopology AddCommGrpCat.{w}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (f : Hom X Y) [(f.modulePushforward.{w}).IsRightAdjoint]

/-- The actual general-ring cell functor inverts quasi-isomorphisms after localization. -/
theorem generalRingCellModel_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{w} Y) (up ℤ)).IsInvertedBy
      (Functor.CellModel.cochain (R := Y.structureSheaf) (modulePullback.{w} f)) := by
  intro K L a ha
  letI : QuasiIso a := ha
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso K
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso L
  haveI : QuasiIso (SheafOfModules.CellReplacement.modelMap a ≫
      SheafOfModules.CellReplacement.augmentation L) := by
    rw [SheafOfModules.CellReplacement.modelMap_augmentation]
    infer_instance
  have h := quasiIso_of_comp_right (SheafOfModules.CellReplacement.modelMap a)
    (SheafOfModules.CellReplacement.augmentation L)
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{w} X) (up ℤ)) _
    (cellReplacementScalarExtension_map_quasiIso f _ h)

/-- The comparison is anchored at the specified augmentation on a cell model. -/
theorem generalRingCellModel_augmentation_isIso
    (K : CochainComplex (ModuleCat.{w} Y) ℤ) :
    IsIso ((Functor.CellModel.ordinaryCochain (R := Y.structureSheaf)
      (modulePullback.{w} f)).map (SheafOfModules.CellReplacement.augmentation
        (SheafOfModules.CellReplacement.model K))) := by
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{w} X) (up ℤ)) _
     (cellReplacementScalarExtension_map_quasiIso f
      (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model K))
      (SheafOfModules.CellReplacement.augmentation_quasiIso _))

/-- An incremental general-ring pullback model. Its return type is definitionally
`PullbackModel f` (owned by `Derived.ChangeOfRings`); this leaf avoids importing that
facade or changing any default instances. All objects, maps and counit components
are those of the canonical cell-localization owner. -/
def generalRingCellPullbackModel :
    Functor.LeftDerived.Model (modulePullbackToDerived.{w} f)
      (moduleLocalization.{w} Y) (ModuleQis.{w} Y) where
  functor := Functor.CellModel.derived (R := Y.structureSheaf)
    (modulePullback.{w} f) (generalRingCellModel_inverts f)
  counit := Functor.CellModel.homotopyCounit (R := Y.structureSheaf)
    (modulePullback.{w} f) (generalRingCellModel_inverts f)
  isLeftDerived := Functor.CellModel.isLeftDerivedHomotopy (R := Y.structureSheaf)
    (modulePullback.{w} f) (generalRingCellModel_inverts f)
    (generalRingCellModel_augmentation_isIso f)

end GeneralRingCellModel

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JX OX)
  (RingedSite.ofCommRingSheaf JY OY))
variable [(f.modulePushforward.{w}).IsRightAdjoint]
variable [CategoryWithHomology
  (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))]

namespace modulePullbackToDerived

/-- On K-flat homotopy objects with flat terms, module pullback followed by localization
inverts every restricted quasi-isomorphism. -/
@[stacks 06YY "good quasi-isomorphisms"]
theorem isInvertedBy :
    (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).IsInvertedBy
        ((HomotopyCategory.KFlat.termwiseFlat
          (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
            modulePullbackToDerived.{w} f) := by
  intro K L α hα
  have hmap := (modulePullbackHomotopy.goodModels.map_quasiIso f).map_mem α hα
  exact Localization.inverts
    (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JX OX))
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JX OX))
    ((modulePullbackHomotopy f).map α.hom) hmap

/-- A K-flat homotopy object represented by a complex with flat terms computes module
pullback's total left derived value. -/
@[stacks 06YY "K-flat computation of derived pullback"]
theorem computesAt
    {K : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf JY OY)}
    (hK : HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) K) :
    Functor.LeftDerived.ComputesAt
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) K := by
  letI : HomotopyCategory.KFlat.TermwiseFlat.HasResolutions
      (ringedSiteModuleCategory.{uY, vY, w, w} JY OY) :=
    SheafOfModules.RingedSite.KFlat.termwiseFlatHasResolutions (J := JY) (O := OY)
  exact Functor.LeftDerived.ComputesAt.of_fullSubcategory
    (modulePullbackToDerived.{w} f)
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))
    (HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (isInvertedBy f) hK

/-- Module pullback is source-defined at every object because K-flat complexes with flat
terms form a denominator cover. -/
@[stacks 06YY "unbounded derived module pullback", instance]
theorem everywhereDefined :
    Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) := by
  letI : HomotopyCategory.KFlat.TermwiseFlat.HasResolutions
      (ringedSiteModuleCategory.{uY, vY, w, w} JY OY) :=
    SheafOfModules.RingedSite.KFlat.termwiseFlatHasResolutions (J := JY) (O := OY)
  exact Functor.LeftDerived.EverywhereDefined.of_fullSubcategory
    (modulePullbackToDerived.{w} f)
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))
    (HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (isInvertedBy f)

/-- Module pullback admits its unbounded total left derived functor. -/
@[stacks 06YY "unbounded derived module pullback", instance]
theorem hasLeftDerived :
    Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) := by
  letI : HomotopyCategory.KFlat.TermwiseFlat.HasResolutions
      (ringedSiteModuleCategory.{uY, vY, w, w} JY OY) :=
    SheafOfModules.RingedSite.KFlat.termwiseFlatHasResolutions (J := JY) (O := OY)
  exact Functor.LeftDerived.EverywhereDefined.hasFunctor_of_fullSubcategory
    (modulePullbackToDerived.{w} f)
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))
    (HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (isInvertedBy f)

end modulePullbackToDerived

namespace modulePullbackDerived.KFlat

/-- The canonical comparison between derived and ordinary pullback at an object where ordinary
pullback computes the total left derived functor. The computation proof is explicit because it
is used to construct inverse morphism data. -/
@[stacks 06YY "K-flat computation of derived pullback"]
noncomputable def objIso
    {K : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf JY OY)}
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]
    (h_compute : Functor.LeftDerived.ComputesAt
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) K) :
    (modulePullbackDerived.{w} f).obj
        ((moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY)).obj K) ≅
      (modulePullbackToDerived.{w} f).obj K :=
  Functor.LeftDerived.ComputesAt.counitIso
    (modulePullbackToDerived.{w} f)
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))
    (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY)) K
    h_compute

/-- The forward map of `objIso` is the canonical total-left-derived counit. -/
@[simp]
theorem objIso_hom
    {K : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf JY OY)}
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]
    (h_compute : Functor.LeftDerived.ComputesAt
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) K) :
    (objIso f h_compute).hom =
      ((modulePullbackToDerived.{w} f).totalLeftDerivedCounit
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))).app K := rfl

section Representative

variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{w} f)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]

/-- Restrict the actual left-derived counit to good flat homotopy models. This
is the comparison before reassociating the good-model localization isomorphisms. -/
def representativeComparison :
    (HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY) ⋙
          modulePullbackDerived.{w} f) ⟶
    (HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
        modulePullbackToDerived.{w} f :=
  Functor.whiskerLeft _ ((modulePullbackToDerived.{w} f).totalLeftDerivedCounit
    (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)))

/-- The comparison on the specified model is the forward map of `objIso`. -/
@[simp]
theorem representativeComparison_app
    (P : HomotopyCategory.KFlat.TermwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))) :
    (representativeComparison f).app P =
      (objIso f (modulePullbackToDerived.computesAt f P.property)).hom := by
  exact (objIso_hom f (modulePullbackToDerived.computesAt f P.property)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A specified augmentation out of a computation object is evaluated by the
canonical derived counit. No comparison isomorphism is supplied by the caller. -/
@[reassoc]
theorem objIso_hom_augmentation
    {P K : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf JY OY)}
    (hP : HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) P)
    (ε : P ⟶ K) :
    (modulePullbackDerived.{w} f).map
        ((moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY)).map ε) ≫
      ((modulePullbackToDerived.{w} f).totalLeftDerivedCounit
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
        (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))).app K =
    (objIso f (modulePullbackToDerived.computesAt f hP)).hom ≫
      (modulePullbackToDerived.{w} f).map ε := by
  simpa only [Functor.comp_map, modulePullbackDerived,
    objIso_hom f (modulePullbackToDerived.computesAt f hP)] using
    ((modulePullbackToDerived.{w} f).totalLeftDerivedCounit
    (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))).naturality ε

end Representative

end modulePullbackDerived.KFlat

namespace modulePullbackDerived.BoundedAbove

/-- A bounded-above homotopy complex with flat terms is a computation object for the total left
derived module pullback. -/
@[stacks 06YY "bounded-above computation of derived pullback"]
theorem computesAt
    {K : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf JY OY)}
    (hFlat : HomologicalComplex.IsTermwiseFlat K.as)
    (hbounded : CochainComplex.minus
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) K.as) :
    Functor.LeftDerived.ComputesAt
      (modulePullbackToDerived.{w} f)
      (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY)) K := by
  exact modulePullbackToDerived.computesAt f
    (SheafOfModules.RingedSite.KFlat.TermwiseFlat.of_boundedAbove hFlat hbounded)

end modulePullbackDerived.BoundedAbove
end RingedSite.Hom
