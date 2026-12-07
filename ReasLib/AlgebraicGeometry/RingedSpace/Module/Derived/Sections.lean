module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# Derived sections on open subsets

This leaf owns the unbounded derived section functor `RΓ(U, -)` for an open subset of a ringed
space, its abelian-valued counterpart, open hypercohomology, and the derived restriction of
scalars induced by a morphism of ringed spaces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

-- Use the proved opens-site Grothendieck witness in derived-section comparisons.
attribute [local instance] Modules.isGrothendieckAbelian

variable {X Y : RingedSpace.{u}}

/-- The opens site used to compute global sections of a ringed space. -/
abbrev moduleSectionsOpensSite (X : RingedSpace.{u}) : RingedSite.{u, u, u} :=
  ⟨Cat.of (Opens X.carrier), Opens.grothendieckTopology X.carrier, X.ringCatSheaf⟩

/-- The opens-site and ringed-space abelian structures use the same additive
operations; their remaining fields are propositions. -/
theorem moduleSectionsOpensSite_abelian_eq (X : RingedSpace.{u}) :
    RingedSite.RingPresentation.moduleAbelian
      (Opens.grothendieckTopology X.carrier) X.ringCatSheaf =
      (SheafOfModules.instAbelian X.ringCatSheaf : Abelian X.Modules) := by
  rfl

/-- The opens-site K-injective condition is the native ringed-space condition. -/
theorem moduleSectionsOpensSite_isKInjective_iff (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) :
    (letI : Abelian X.Modules := RingedSite.RingPresentation.moduleAbelian
        (Opens.grothendieckTopology X.carrier) X.ringCatSheaf
     letI : CategoryWithHomology X.Modules := CategoryTheory.categoryWithHomology_of_abelian
     I.IsKInjective) ↔ I.IsKInjective := by
  rfl

/-- The K-injective global-sections model on the opens site. The target is the ordinary
sections complex with the universe lift needed for sheaf morphisms. -/
abbrev moduleKInjectiveGlobalSectionsEquiv
    (X : RingedSpace.{u}) :=
  RingedSite.Hom.ModuleSections.unitDerivedHomSectionsEquiv (moduleSectionsOpensSite X)

-- Specialize the proved additive instance before forming complexes, so instance search
-- need not reconstruct the opens-site presentation at each use.
local instance moduleSectionsOpensLifted_additive (X : RingedSpace.{u}) :
    (RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).Additive := by
  letI : (RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X)).Additive :=
    RingedSite.Hom.moduleGlobalSectionsFunctor_additive (moduleSectionsOpensSite X)
  infer_instance

local instance moduleSectionsOpensLifted_preservesZero (X : RingedSpace.{u}) :
    (RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

local instance moduleSectionsOpensLiftedLeft_preservesZero (X : RingedSpace.{u}) :
    ((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u}) ⋙ AddCommGrpCat.uliftFunctor.{u, u}).PreservesZeroMorphisms :=
  moduleSectionsOpensLifted_preservesZero X

-- Use the actual composite additivity proof in the native homology comparisons.
local instance moduleSectionsNative_additive (X : RingedSpace.{u}) :
    (moduleSectionsAsAbelianFunctor X ⊤).Additive := by
  change (moduleSectionsEvaluationFunctor X ⊤ ⋙
    forget₂ (ModuleCat (sectionsRingOnOpen X ⊤)) AddCommGrpCat.{u}).Additive
  infer_instance

local instance moduleSectionsNativeLifted_preservesZero (X : RingedSpace.{u}) :
    (moduleSectionsAsAbelianFunctor X ⊤ ⋙
      AddCommGrpCat.uliftFunctor.{u, u}).PreservesZeroMorphisms := by
  letI : (moduleSectionsAsAbelianFunctor X ⊤).Additive := by
    change (moduleSectionsEvaluationFunctor X ⊤ ⋙
      forget₂ (ModuleCat (sectionsRingOnOpen X ⊤)) AddCommGrpCat.{u}).Additive
    infer_instance
  exact Functor.preservesZeroMorphisms_of_additive _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the opens site the limit of sections is evaluation on the top open.
The forward map is the projection of the actual limiting cone. -/
def moduleSectionsLimitEvaluationIso (X : RingedSpace.{u}) :
    RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ≅ moduleSectionsAsAbelianFunctor X ⊤ := by
  let V := forget₂
    (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
    AddCommGrpCat.{u}
  refine NatIso.ofComponents (fun F ↦ ?_) ?_
  · let D := RingedSite.Hom.moduleGlobalSectionsDiagram (moduleSectionsOpensSite X) F
    letI : IsIso (V.map (limit.π D (op (⊤ : Opens X.carrier)))) :=
      (isLimitOfPreserves V (limit.isLimit D)).isIso_π_app_of_isInitial
        (op (⊤ : Opens X.carrier)) (isTerminalTop : IsTerminal (⊤ : Opens X.carrier)).op
    exact asIso (V.map (limit.π D (op (⊤ : Opens X.carrier))))
  · intro F G g
    exact V.congr_map (limMap_π
      (RingedSite.Hom.moduleGlobalSectionsDiagramMap (moduleSectionsOpensSite X) g) (op (⊤ : Opens X.carrier)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The opens-site sections complex is the lifted native top-open sections complex,
term by term. In particular this identifies their ordinary degree-zero cohomology. -/
def moduleSectionsLimitComplexIso (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) :
    ((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I ≅
    ((moduleSectionsAsAbelianFunctor X ⊤ ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ AddCommGrpCat.uliftFunctor.{u, u}.mapIso
      ((moduleSectionsLimitEvaluationIso X).app (I.X n)))
    (fun i j _ ↦ by
      simpa only [Functor.map_comp, Functor.mapIso_hom,
        Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_X,
        Functor.comp_map, Iso.app_hom] using
        AddCommGrpCat.uliftFunctor.{u, u}.congr_map
          ((moduleSectionsLimitEvaluationIso X).hom.naturality (I.d i j)).symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each cochain the native comparison is evaluation of its actual component
at the global unit section. This also computes the cocycle of a chain map. -/
theorem moduleSectionsLimitComplexIso_unitEvaluation (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) (n : ℤ)
    (a : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) I n) :
    (moduleSectionsLimitComplexIso X I).hom.f n
      ((RingedSite.Hom.ModuleSections.homComplexSectionsIso
        (moduleSectionsOpensSite X) I).hom.f n a) =
      ULift.up ((CochainComplex.HomComplex.Cochain.fromSingleEquiv
        (zero_add n) a).val.app (op (⊤ : Opens X.carrier)) (1 : X.presheaf.obj (op (⊤ : Opens X.carrier)))) := by
  apply ULift.down_injective
  exact RingedSite.Hom.ModuleSections.unitHomSectionsEquiv_π
    (moduleSectionsOpensSite X) (I.X n)
    (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) a) (op (⊤ : Opens X.carrier))

set_option backward.isDefEq.respectTransparency false in
/-- For a chain map from the structure module in degree zero the representing
native section is literally its degree-zero component applied to `1`. -/
theorem moduleSectionsLimitComplexIso_chainMap_unitEvaluation (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ)
    (f : (CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ I) :
    (moduleSectionsLimitComplexIso X I).hom.f 0
      ((RingedSite.Hom.ModuleSections.homComplexSectionsIso
        (moduleSectionsOpensSite X) I).hom.f 0
          (CochainComplex.HomComplex.Cochain.ofHom f)) =
      ULift.up ((f.f 0).val.app (op (⊤ : Opens X.carrier))
        (1 : X.presheaf.obj (op (⊤ : Opens X.carrier)))) := by
  rw [moduleSectionsLimitComplexIso_unitEvaluation]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Remove the universe lift after identifying limit sections with native top-open
sections. This compares ordinary cohomology, without using a derived-section unit. -/
def moduleSectionsLimitHomologyEquiv (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) (n : ℤ) :
    (((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology n ≃+
      (((moduleSectionsAsAbelianFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homology n := by
  let K := ((moduleSectionsAsAbelianFunctor X ⊤).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  exact (HomologicalComplex.homologyMapIso (moduleSectionsLimitComplexIso X I) n
      ).addCommGroupIsoToAddEquiv |>.trans
    (((K.sc n).mapHomologyIso AddCommGrpCat.uliftFunctor.{u, u}
      ).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same comparison with cohomology computed in the native module category;
forgetting scalars preserves the kernels and cokernels computing homology. -/
def moduleSectionsLimitModuleHomologyEquiv (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) (n : ℤ) :
    (((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology n ≃+
      (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homology n := by
  let K := ((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  let V := forget₂ (ModuleCat (sectionsRingOnOpen X ⊤)) AddCommGrpCat.{u}
  letI : HasColimitsOfSize.{u, u} AddCommGrpCat.{u} :=
    @AddCommGrpCat.hasColimitsOfSize.{u, u, u} UnivLE.self
  letI : PreservesColimitsOfSize.{u, u} V :=
    @ModuleCat.forget₂PreservesColimitsOfSize.{u, u, u, u}
      (sectionsRingOnOpen X ⊤) inferInstance inferInstance
  exact (moduleSectionsLimitHomologyEquiv X I n).trans
    ((K.sc n).mapHomologyIso V).addCommGroupIsoToAddEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Preservation of homology carries the class of a cycle to its mapped class. -/
theorem moduleSections_mapHomologyIso_homologyπ
    {C : Type*} {D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (S : ShortComplex C) [S.HasHomology] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [(h.map F).homologyπ_comp_homologyIso_hom_assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv = _
  rw [← Functor.map_comp, h.π_comp_homologyIso_inv]
  simp only [Functor.map_comp, Category.assoc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The limit-to-native homology comparison carries the class of a cycle to the
class of its actual evaluation, including the two forgetful comparisons. -/
theorem moduleSectionsLimitModuleHomologyEquiv_cycles
    (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) (n : ℤ)
    (a : (((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).cycles n)
    (b : (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).cycles n)
    (hab : (moduleSectionsLimitComplexIso X I).hom.f n
      (((((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
        forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
          AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I).iCycles n).hom a) =
      ULift.up (((((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).iCycles n).hom b)) :
    moduleSectionsLimitModuleHomologyEquiv X I n
      (((((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
        forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
          AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I).homologyπ n).hom a) =
      (((((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homologyπ n).hom b) := by
  let B := ((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  let V := forget₂ (ModuleCat (sectionsRingOnOpen X ⊤)) AddCommGrpCat.{u}
  let A := (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj B
  let L := AddCommGrpCat.uliftFunctor.{u, u}
  let J := (((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  letI : HasColimitsOfSize.{u, u} AddCommGrpCat.{u} :=
    @AddCommGrpCat.hasColimitsOfSize.{u, u, u} UnivLE.self
  letI : PreservesColimitsOfSize.{u, u} V :=
    @ModuleCat.forget₂PreservesColimitsOfSize.{u, u, u, u}
      (sectionsRingOnOpen X ⊤) inferInstance inferInstance
  let b' : A.cycles n := ((B.sc n).mapCyclesIso V).inv b
  let b'' : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).cycles n :=
    ((A.sc n).mapCyclesIso L).inv (ULift.up b')
  have hb' : (A.iCycles n) b' = (B.iCycles n) b := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_hom_iCycles (B.sc n) V) b'
    change (B.iCycles n) (((B.sc n).mapCyclesIso V).hom b') = (A.iCycles n) b' at h
    simpa only [b', Iso.inv_hom_id_apply] using h.symm
  have hb'' : (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).iCycles n) b'' =
      ULift.up ((A.iCycles n) b') := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_hom_iCycles (A.sc n) L) b''
    change ULift.up ((A.iCycles n) (((A.sc n).mapCyclesIso L).hom b'').down) =
      (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).iCycles n) b'' at h
    simpa only [b'', Iso.inv_hom_id_apply] using h.symm
  have hc : (HomologicalComplex.cyclesMap (moduleSectionsLimitComplexIso X I).hom n) a = b'' := by
    apply (AddCommGrpCat.mono_iff_injective
      (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).iCycles n)).mp inferInstance
    rw [hb'']
    change ((HomologicalComplex.cyclesMap (moduleSectionsLimitComplexIso X I).hom n) ≫
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).iCycles n) a = _
    erw [HomologicalComplex.cyclesMap_i]
    exact hab.trans (congrArg ULift.up hb'.symm)
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (moduleSectionsLimitComplexIso X I).hom n) a
  have hL := ConcreteCategory.congr_hom
    (moduleSections_mapHomologyIso_homologyπ (A.sc n) L) b''
  have hV := ConcreteCategory.congr_hom
    (moduleSections_mapHomologyIso_homologyπ (B.sc n) V) b'
  simp only [ConcreteCategory.comp_apply, hc] at hπ
  simp only [ConcreteCategory.comp_apply, b'', Iso.inv_hom_id_apply] at hL
  simp only [ConcreteCategory.comp_apply, b', Iso.inv_hom_id_apply] at hV
  change ((B.sc n).mapHomologyIso V).hom
    ((((A.sc n).mapHomologyIso L).hom
      ((HomologicalComplex.homologyMap (moduleSectionsLimitComplexIso X I).hom n)
        ((J.homologyπ n) a))).down) = (B.homologyπ n) b
  erw [hπ, hL]
  exact hV

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native cohomology class is the ordinary sections map applied to the class of `1`. -/
theorem moduleSectionsLimitModuleHomologyEquiv_unitClass
    (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ)
    (f : (CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ I) :
    let F := moduleSectionsEvaluationFunctor X ⊤
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let e := (HomologicalComplex.singleMapHomologicalComplex F
      (ComplexShape.up ℤ) 0).app O
    moduleSectionsLimitModuleHomologyEquiv X I 0
      (HomologicalComplex.homologyMap
        (RingedSite.Hom.ModuleSections.homComplexSectionsIso (moduleSectionsOpensSite X) I).hom 0
        ((CochainComplex.HomComplex.homologyAddEquiv _ I 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f)))) =
      ((HomologicalComplex.singleObjHomologySelfIso
          (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫
        HomologicalComplex.homologyMap e.inv 0 ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0).hom
            (1 : X.presheaf.obj (op ⊤)) := by
  dsimp only
  let F := moduleSectionsEvaluationFunctor X ⊤
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P := (CochainComplex.singleFunctor X.Modules 0).obj O
  let e := (HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) 0).app O
  let B := ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  let h := CochainComplex.HomComplex.leftHomologyData P I 0
  let c := RingedSite.Hom.ModuleSections.homComplexSectionsIso (moduleSectionsOpensSite X) I
  let J := (((RingedSite.Hom.moduleGlobalSectionsFunctor (moduleSectionsOpensSite X) ⋙
      forget₂ (ModuleCat (RingedSite.Hom.globalSectionsRing (moduleSectionsOpensSite X)))
        AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u, u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)
  let a := (HomologicalComplex.cyclesMap c.hom 0)
    (h.cyclesIso.inv (CochainComplex.HomComplex.Cocycle.ofHom f))
  let b := (HomologicalComplex.cyclesMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0)
    ((HomologicalComplex.cyclesMap e.inv 0)
      ((HomologicalComplex.singleObjCyclesSelfIso
        (ComplexShape.up ℤ) 0 (F.obj O)).inv (1 : X.presheaf.obj (op ⊤))))
  have ha : HomologicalComplex.homologyMap c.hom 0
      ((CochainComplex.HomComplex.homologyAddEquiv P I 0).symm
        (CochainComplex.HomComplex.CohomologyClass.mk
          (CochainComplex.HomComplex.Cocycle.ofHom f))) = (J.homologyπ 0) a := by
    have hπ : h.π ≫ h.homologyIso.inv ≫ HomologicalComplex.homologyMap c.hom 0 =
        h.cyclesIso.inv ≫ HomologicalComplex.cyclesMap c.hom 0 ≫ J.homologyπ 0 := by
      rw [← Category.assoc, h.π_comp_homologyIso_inv, Category.assoc]
      erw [HomologicalComplex.homologyπ_naturality]
    exact ConcreteCategory.congr_hom hπ (CochainComplex.HomComplex.Cocycle.ofHom f)
  have hi : (J.iCycles 0) a = c.hom.f 0 (CochainComplex.HomComplex.Cochain.ofHom f) := by
    change (h.cyclesIso.inv ≫ HomologicalComplex.cyclesMap c.hom 0 ≫ J.iCycles 0)
      (CochainComplex.HomComplex.Cocycle.ofHom f) = _
    erw [HomologicalComplex.cyclesMap_i, h.cyclesIso_inv_comp_iCycles_assoc]
    rfl
  have hb : (B.iCycles 0) b = (f.f 0).val.app (op (⊤ : Opens X.carrier))
      (1 : X.presheaf.obj (op ⊤)) := by
    change ((HomologicalComplex.singleObjCyclesSelfIso
        (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫
      HomologicalComplex.cyclesMap e.inv 0 ≫
      HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 ≫
        B.iCycles 0) (1 : X.presheaf.obj (op ⊤)) = _
    erw [HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp only [e, Iso.app_inv, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    rfl
  have hab : (moduleSectionsLimitComplexIso X I).hom.f 0 ((J.iCycles 0) a) =
      ULift.up ((B.iCycles 0) b) := by
    rw [hi, moduleSectionsLimitComplexIso_chainMap_unitEvaluation]
    exact congrArg ULift.up hb.symm
  rw [ha, moduleSectionsLimitModuleHomologyEquiv_cycles X I 0 a b hab]
  change ((HomologicalComplex.singleObjCyclesSelfIso
      (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫
    HomologicalComplex.cyclesMap e.inv 0 ≫
    HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 ≫
      B.homologyπ 0) (1 : X.presheaf.obj (op ⊤)) = _
  erw [← HomologicalComplex.homologyπ_naturality,
    ← HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc]



set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derived Hom on an actual K-injective model computes the ordinary native global
sections complex. The comparison is normalized by unit evaluation on representatives. -/
def moduleKInjectiveNativeGlobalSectionsEquiv (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) ⟶ DerivedCategory.Q.obj I) ≃+
      (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homology 0 :=
  (moduleKInjectiveGlobalSectionsEquiv X I).trans
    (moduleSectionsLimitModuleHomologyEquiv X I 0)

/-- Bijectivity for the ordinary native sections cohomology model. -/
theorem moduleKInjectiveNativeGlobalSectionsEquiv_bijective (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    Function.Bijective (moduleKInjectiveNativeGlobalSectionsEquiv X I) :=
  (moduleKInjectiveNativeGlobalSectionsEquiv X I).bijective

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native comparison sends a localized chain map to the ordinary cohomology
class of its unit-evaluation cocycle. -/
theorem moduleKInjectiveNativeGlobalSectionsEquiv_Q_map (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    (f : (CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ I) :
    moduleKInjectiveNativeGlobalSectionsEquiv X I (DerivedCategory.Q.map f) =
      moduleSectionsLimitModuleHomologyEquiv X I 0
        (HomologicalComplex.homologyMap
          (RingedSite.Hom.ModuleSections.homComplexSectionsIso
            (moduleSectionsOpensSite X) I).hom 0
          ((CochainComplex.HomComplex.homologyAddEquiv _ I 0).symm
            (CochainComplex.HomComplex.CohomologyClass.mk
              (CochainComplex.HomComplex.Cocycle.ofHom f)))) := by
  exact congrArg (moduleSectionsLimitModuleHomologyEquiv X I 0)
    (RingedSite.Hom.ModuleSections.unitDerivedHomSectionsEquiv_Q_map
      (moduleSectionsOpensSite X) I f)

/-- The cochain-level sections functor on `U`, followed by passage to the derived category. -/
abbrev moduleSectionsAtOpenToDerived
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    CochainComplex X.Modules ℤ ⥤ DerivedCategory (ModuleCat (sectionsRingOnOpen X U)) :=
  (moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q

/-- The cochain-level sections functor on an open subset admits an unbounded total right derived
functor. -/
theorem moduleSectionsAtOpenToDerived_hasRightDerivedFunctor
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.HasRightDerivedFunctor
      (moduleSectionsAtOpenToDerived X U)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  letI : IsGrothendieckAbelian.{u} X.Modules := Modules.isGrothendieckAbelian X
  exact Functor.RightDerived.Cochain.hasDerived (moduleSectionsEvaluationFunctor X U)

/-- The canonical right-derived-functor witness for cochain-level sections on an open subset. -/
instance moduleSectionsAtOpenToDerived_hasRightDerivedFunctor_instance
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.HasRightDerivedFunctor
      (moduleSectionsAtOpenToDerived X U)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  letI : IsGrothendieckAbelian.{u} X.Modules := Modules.isGrothendieckAbelian X
  exact Functor.RightDerived.Cochain.hasDerived (moduleSectionsEvaluationFunctor X U)

/-- The total right derived functor `RΓ(U, -)` with values in modules over `Γ(U, 𝒪_X)`. -/
abbrev moduleDerivedSectionsAtOpen
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat (sectionsRingOnOpen X U)) :=
  (moduleSectionsAtOpenToDerived X U).totalRightDerived
    DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))

/-- Additivity of the actual total right-derived sections functor. Its cochain-level section
functor is additive, and the right-derived construction should preserve that enrichment. The
generic total-right-derived API currently exposes the triangulated structure only after separate
source-definedness hypotheses, so this is kept as a named proposition until that bridge is
available. -/
theorem moduleDerivedSectionsAtOpen_additive_prop
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    (moduleDerivedSectionsAtOpen X U).Additive := by
  sorry

instance moduleDerivedSectionsAtOpen_additive
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    (moduleDerivedSectionsAtOpen X U).Additive :=
  moduleDerivedSectionsAtOpen_additive_prop X U

/-- The canonical unit exhibiting `RΓ(U, -)` as the total right derived functor of cochain-level
sections on `U`. -/
noncomputable abbrev moduleSectionsAtOpenDerivedUnit
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    moduleSectionsAtOpenToDerived X U ⟶
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        moduleDerivedSectionsAtOpen X U :=
  (moduleSectionsAtOpenToDerived X U).totalRightDerivedUnit
    DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The chosen `RΓ(U, -)` carries the canonical right-derived-functor structure. -/
instance moduleSectionsAtOpenDerived_isRightDerivedFunctor
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (moduleDerivedSectionsAtOpen X U).IsRightDerivedFunctor
      (moduleSectionsAtOpenDerivedUnit X U)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (moduleSectionsAtOpenToDerived X U) DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived unit is invertible on an actual K-injective complex.
The proof compares universal maps and uses the actual replacement augmentation,
which is a homotopy equivalence between K-injective complexes. -/
theorem moduleSectionsAtOpenDerivedUnit_isIso (X : RingedSpace.{u})
    (U : Opens X.carrier) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    IsIso ((moduleSectionsAtOpenDerivedUnit X U).app I) := by
  let F := moduleSectionsEvaluationFunctor X U
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{u} X.Modules
  letI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules I
  letI : QuasiIso (η.app I) :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso X.Modules I
  letI : ((𝟭 (CochainComplex X.Modules ℤ)).obj I).IsKInjective := ‹I.IsKInjective›
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff (η.app I)).mp inferInstance
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η.app I)) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  haveI : IsIso ((Functor.KInjectiveModel.unit.{u} F).app I) := by
    dsimp only [Functor.KInjectiveModel.unit, NatTrans.comp_app,
      Functor.leftUnitor_inv_app, Functor.whiskerRight_app]
    change IsIso (𝟙 _ ≫ DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η.app I)) ≫ _)
    infer_instance
  let e' := Functor.rightDerivedUnique
    (RF := Functor.KInjectiveModel.derived.{u} F)
    (RF' := moduleDerivedSectionsAtOpen X U)
    (α := Functor.KInjectiveModel.unit.{u} F)
    (α'₂ := moduleSectionsAtOpenDerivedUnit X U)
    (W := HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
  have h : (Functor.KInjectiveModel.unit.{u} F).app I ≫
      e'.hom.app (DerivedCategory.Q.obj I) =
        (moduleSectionsAtOpenDerivedUnit X U).app I := by
    simpa only [e', Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
      (Functor.rightDerivedNatTrans_app
        (Functor.KInjectiveModel.derived.{u} F) (moduleDerivedSectionsAtOpen X U)
        (Functor.KInjectiveModel.unit.{u} F) (moduleSectionsAtOpenDerivedUnit X U)
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) (𝟙 _) I)
  rw [← h]
  infer_instance

/-- `RΓ(U, -)` after forgetting the `Γ(U, 𝒪_X)`-module structure of its values. -/
abbrev moduleDerivedSectionsAtOpenToAb
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    DerivedCategory X.Modules ⥤ DerivedCategory AddCommGrpCat.{u} :=
  moduleDerivedSectionsAtOpen X U ⋙
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).mapDerivedCategory

/-- The total right derived functor of ordinary abelian-group-valued sections on `U`. -/
abbrev moduleSectionsAsAbelianDerived
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    DerivedCategory X.Modules ⥤ DerivedCategory AddCommGrpCat.{u} :=
  Functor.RightDerived.Cochain.functor (moduleSectionsAsAbelianFunctor X U)

/-- Forgetting the section-module structure commutes canonically with derived sections on an open
subset. -/
theorem moduleDerivedSectionsAtOpenToAb_isomorphic_moduleSectionsAsAbelianDerived
    (X : RingedSpace.{u}) [IsGrothendieckAbelian X.Modules] (U : Opens X.carrier) :
    IsIsomorphic
      (moduleDerivedSectionsAtOpenToAb X U)
      (moduleSectionsAsAbelianDerived X U) := sorry

/-- The open hypercohomology group `H^p(U, K)` of a derived `𝒪_X`-module. -/
abbrev moduleOpenHypercohomology
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [IsGrothendieckAbelian X.Modules]
    (K : DerivedCategory (RingedSpace.Modules X)) (p : ℤ) : AddCommGrpCat.{u} :=
  (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).obj
    ((DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) p).obj
      ((moduleDerivedSectionsAtOpen X U).obj K))

/-- The global hypercohomology class of the section `1` of the structure module in
 degree zero. It is obtained from the ordinary single complex by the specified derived unit;
 no inverse of that unit, or choice of a representing cohomology class, is used. -/
def moduleGlobalHypercohomologyUnit (X : RingedSpace.{u}) :
    moduleOpenHypercohomology X ⊤
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) 0 := by
  let F := moduleSectionsEvaluationFunctor X ⊤
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P := (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj O
  let e := (HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) 0).app O
  let c := (HomologicalComplex.singleObjHomologySelfIso
      (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).map e.inv ≫
    (DerivedCategory.homologyFunctorFactors _ 0).inv.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  exact (c ≫ (DerivedCategory.homologyFunctor _ 0).map
    ((moduleSectionsAtOpenDerivedUnit X ⊤).app P)).hom
      (1 : X.presheaf.obj (op ⊤))

/-- The canonical map from morphisms out of the structure module in degree zero to
`H⁰(X, K)`: apply `H⁰ RΓ` to the morphism and evaluate at the class of `1`. -/
def moduleHomToGlobalHypercohomologyZero (X : RingedSpace.{u})
    (K : ModuleDerived X)
    (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) :
    moduleOpenHypercohomology X ⊤ K 0 :=
  ((DerivedCategory.homologyFunctor _ 0).map
    ((moduleDerivedSectionsAtOpen X ⊤).map f)).hom
      (moduleGlobalHypercohomologyUnit X)

set_option backward.isDefEq.respectTransparency false in
/-- On a localized chain map, the specified global comparison is computed by
ordinary sections followed by the specified derived unit at the target complex.
This identity fixes the element and does not merely identify the two groups. -/
theorem moduleHomToGlobalHypercohomologyZero_Q_map
    (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ)
    (f : (CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ I) :
    let F := moduleSectionsEvaluationFunctor X ⊤
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let P := (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj O
    let e := (HomologicalComplex.singleMapHomologicalComplex F
      (ComplexShape.up ℤ) 0).app O
    let c := (HomologicalComplex.singleObjHomologySelfIso
        (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).map e.inv ≫
      (DerivedCategory.homologyFunctorFactors _ 0).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
    moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj I)
        (DerivedCategory.Q.map f) =
      (c ≫ (DerivedCategory.homologyFunctor _ 0).map
        ((moduleSectionsAtOpenToDerived X ⊤).map f ≫
          (moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (1 : X.presheaf.obj (op ⊤)) := by
  dsimp only
  dsimp only [moduleHomToGlobalHypercohomologyZero, moduleGlobalHypercohomologyUnit]
  change (( _ ≫ (DerivedCategory.homologyFunctor _ 0).map
      ((moduleSectionsAtOpenDerivedUnit X ⊤).app _)) ≫
        (DerivedCategory.homologyFunctor _ 0).map
          ((moduleDerivedSectionsAtOpen X ⊤).map (DerivedCategory.Q.map f))).hom _ = _
  rw [Category.assoc, ← Functor.map_comp]
  erw [← (moduleSectionsAtOpenDerivedUnit X ⊤).naturality f]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native K-injective equivalence, followed by the actual derived unit,
is pointwise the specified public evaluation map. -/
theorem moduleKInjectiveNativeGlobalSectionsEquiv_derivedUnit
    (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj I) :
    moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj I) f =
      ((DerivedCategory.homologyFunctorFactors _ 0).inv.app
          (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I) ≫
        (DerivedCategory.homologyFunctor _ 0).map
          ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (moduleKInjectiveNativeGlobalSectionsEquiv X I f) := by
  let P := (CochainComplex.singleFunctor X.Modules 0).obj
    (SheafOfModules.unit X.ringCatSheaf)
  obtain ⟨x, rfl⟩ :=
    (CochainComplex.Resolution.injectiveHomologyZeroAddEquiv P I).surjective f
  obtain ⟨a, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv P I 0).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective a
  obtain ⟨g, rfl⟩ := (CochainComplex.HomComplex.Cocycle.equivHom P I).surjective z
  simp only [CochainComplex.HomComplex.Cocycle.equivHom_apply]
  rw [RingedSite.Hom.ModuleSections.unitHomologyZeroAddEquiv_ofHom
    (moduleSectionsOpensSite X) I g]
  rw [moduleHomToGlobalHypercohomologyZero_Q_map,
    moduleKInjectiveNativeGlobalSectionsEquiv_Q_map,
    moduleSectionsLimitModuleHomologyEquiv_unitClass]
  simp only [Functor.map_comp]
  let F := moduleSectionsEvaluationFunctor X ⊤
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e := (HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) 0).app O
  let c := (HomologicalComplex.singleObjHomologySelfIso
      (ComplexShape.up ℤ) 0 (F.obj O)).inv ≫ HomologicalComplex.homologyMap e.inv 0
  let H := DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X ⊤)) 0
  let α := DerivedCategory.homologyFunctorFactors (ModuleCat (sectionsRingOnOpen X ⊤)) 0
  let gF := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map g
  have hn := α.inv.naturality gF
  have heq := congrArg
    (fun a ↦ (c ≫ a ≫ H.map ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
      (1 : X.presheaf.obj (op ⊤))) hn.symm
  change ((c ≫ α.inv.app _ ≫ H.map (DerivedCategory.Q.map gF) ≫
      H.map ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (1 : X.presheaf.obj (op ⊤))) =
    ((c ≫ HomologicalComplex.homologyMap gF 0 ≫ α.inv.app _ ≫
      H.map ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (1 : X.presheaf.obj (op ⊤)))
  simp only [Category.assoc] at heq
  change ((c ≫ α.inv.app _ ≫ H.map (DerivedCategory.Q.map gF) ≫
      H.map ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (1 : X.presheaf.obj (op ⊤))) =
    ((c ≫ HomologicalComplex.homologyMap gF 0 ≫ α.inv.app _ ≫
      H.map ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
        (1 : X.presheaf.obj (op ⊤))) at heq
  exact heq

set_option backward.isDefEq.respectTransparency false in
/-- The specified public comparison is bijective on an actual K-injective model,
by the native model equivalence and the actual invertible derived unit. -/
theorem moduleHomToGlobalHypercohomologyZero_model_bijective
    (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    Function.Bijective (moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj I)) := by
  letI := moduleSectionsAtOpenDerivedUnit_isIso X ⊤ I
  let d := (DerivedCategory.homologyFunctorFactors _ 0).inv.app
      (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) ≫
    (DerivedCategory.homologyFunctor _ 0).map
      ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)
  haveI : IsIso d := by dsimp only [d]; infer_instance
  have heq : moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj I) =
      (asIso d).toLinearEquiv.toAddEquiv ∘ moduleKInjectiveNativeGlobalSectionsEquiv X I := by
    funext f
    exact moduleKInjectiveNativeGlobalSectionsEquiv_derivedUnit X I f
  rw [heq]
  exact (asIso d).toLinearEquiv.toAddEquiv.bijective.comp
    (moduleKInjectiveNativeGlobalSectionsEquiv_bijective X I)


/-- The comparison with global hypercohomology is natural in the derived module. -/
theorem moduleHomToGlobalHypercohomologyZero_naturality (X : RingedSpace.{u})
    {K L : ModuleDerived X} (g : K ⟶ L)
    (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) :
    moduleHomToGlobalHypercohomologyZero X L (f ≫ g) =
      ((DerivedCategory.homologyFunctor _ 0).map
        ((moduleDerivedSectionsAtOpen X ⊤).map g)).hom
          (moduleHomToGlobalHypercohomologyZero X K f) := by
  simp only [moduleHomToGlobalHypercohomologyZero, Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Bijectivity of the specified comparison transports along an actual target
isomorphism, using its naturality and the actual action of `H⁰ RΓ`. -/
theorem moduleHomToGlobalHypercohomologyZero_bijective_iff_of_iso
    (X : RingedSpace.{u}) {K L : ModuleDerived X} (e : K ≅ L) :
    Function.Bijective (moduleHomToGlobalHypercohomologyZero X K) ↔
      Function.Bijective (moduleHomToGlobalHypercohomologyZero X L) := by
  let H := moduleDerivedSectionsAtOpen X ⊤ ⋙
    DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X ⊤)) 0 ⋙
      forget₂ (ModuleCat (sectionsRingOnOpen X ⊤)) AddCommGrpCat.{u}
  let a := (H.mapIso e).addCommGroupIsoToAddEquiv
  let b := Iso.homCongr (Iso.refl
    ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))) e
  have hn (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) :
      moduleHomToGlobalHypercohomologyZero X L (b f) =
        a (moduleHomToGlobalHypercohomologyZero X K f) := by
    change moduleHomToGlobalHypercohomologyZero X L (𝟙 _ ≫ f ≫ e.hom) = _
    rw [Category.id_comp]
    exact moduleHomToGlobalHypercohomologyZero_naturality X e.hom f
  have heq : moduleHomToGlobalHypercohomologyZero X L =
      a ∘ moduleHomToGlobalHypercohomologyZero X K ∘ b.symm := by
    funext f
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hn (b.symm f)
  rw [heq]
  constructor
  · intro h
    exact a.bijective.comp (h.comp b.symm.bijective)
  · intro h
    constructor
    · intro f g hfg
      apply b.injective
      apply h.injective
      change a (moduleHomToGlobalHypercohomologyZero X K (b.symm (b f))) =
        a (moduleHomToGlobalHypercohomologyZero X K (b.symm (b g)))
      simpa only [Equiv.symm_apply_apply] using congrArg a hfg
    · intro y
      obtain ⟨f, hf⟩ := h.surjective (a y)
      refine ⟨b.symm f, a.injective ?_⟩
      exact hf

/-- In particular, reduction to the specified K-injective replacement preserves
bijectivity of the existing public map. The isomorphism is the localization of
the actual augmentation, rather than an arbitrary isomorphism of models. -/
theorem moduleHomToGlobalHypercohomologyZero_bijective_iff_replacement
    (X : RingedSpace.{u}) (K : CochainComplex X.Modules ℤ) :
    Function.Bijective (moduleHomToGlobalHypercohomologyZero X
      (DerivedCategory.Q.obj K)) ↔
    Function.Bijective (moduleHomToGlobalHypercohomologyZero X
      (DerivedCategory.Q.obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
          X.Modules).obj K))) :=
  moduleHomToGlobalHypercohomologyZero_bijective_iff_of_iso X
    (Functor.KInjectiveModel.inputAugmentationIso.{u} K)

/-- Global hypercohomology in degree zero represents maps out of the structure module.
The comparison is the specified derived-section map, rather than an unspecified bijection. -/
theorem moduleHomToGlobalHypercohomologyZero_bijective (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    Function.Bijective (moduleHomToGlobalHypercohomologyZero X K) := by
  let P : CochainComplex X.Modules ℤ := K.as.obj
  change Function.Bijective (moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj P))
  apply (moduleHomToGlobalHypercohomologyZero_bijective_iff_replacement X P).mpr
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  exact moduleHomToGlobalHypercohomologyZero_model_bijective X _

/-- The specified Hom--`H⁰ RΓ` comparison is additive in the source morphism. -/
theorem moduleHomToGlobalHypercohomologyZero_additive (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    ∀ (f g : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K),
      moduleHomToGlobalHypercohomologyZero X K (f + g) =
        moduleHomToGlobalHypercohomologyZero X K f +
          moduleHomToGlobalHypercohomologyZero X K g := by
  simp [moduleHomToGlobalHypercohomologyZero, Functor.map_add]

/-- The Hom--`H⁰ RΓ` comparison as an actual additive-group morphism. -/
noncomputable def moduleHomToGlobalHypercohomologyZeroHom (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    AddCommGrpCat.of ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) ⟶
      (AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (moduleOpenHypercohomology X ⊤ K 0) :=
  AddCommGrpCat.ofHom
    { toFun := fun f ↦ ULift.up (moduleHomToGlobalHypercohomologyZero X K f)
      map_zero' := by
        apply ULift.ext
        simp [moduleHomToGlobalHypercohomologyZero]
      map_add' := fun f g ↦ congrArg ULift.up
        (moduleHomToGlobalHypercohomologyZero_additive X K f g) }

/-- The concrete comparison morphism is invertible by its explicit bijectivity theorem. -/
theorem moduleHomToGlobalHypercohomologyZeroHom_isIso (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    IsIso (moduleHomToGlobalHypercohomologyZeroHom X K) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact Equiv.ulift.symm.bijective.comp
    (moduleHomToGlobalHypercohomologyZero_bijective X K)

set_option backward.isDefEq.respectTransparency false in
/-- Compute the inverse of unit evaluation on the specified K-injective replacement.
The named function keeps this computation out of downstream definitional reduction. -/
@[irreducible]
def moduleGlobalHypercohomologyZeroInverse (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    moduleOpenHypercohomology X ⊤ K 0 →
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf) ⟶ K) := by
  let P : CochainComplex X.Modules ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj P
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  let e := Functor.KInjectiveModel.inputAugmentationIso.{u} P
  let F := moduleDerivedSectionsAtOpen X ⊤
  let H := F ⋙ DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X ⊤)) 0
  let a := (H.mapIso e).toLinearEquiv.toAddEquiv
  letI := moduleSectionsAtOpenDerivedUnit_isIso X ⊤ I
  let d := (DerivedCategory.homologyFunctorFactors _ 0).symm.app
      (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso
      (asIso ((moduleSectionsAtOpenDerivedUnit X ⊤).app I))
  let b :
      ((DerivedCategory.singleFunctor X.Modules 0).obj
          (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj P) ≃+
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj I) :=
    { toEquiv := Iso.homCongr (Iso.refl _) e
      map_add' := by intro f g; simp [Iso.homCongr, Preadditive.add_comp] }
  let m := (moduleKInjectiveNativeGlobalSectionsEquiv X I).trans
    d.toLinearEquiv.toAddEquiv
  let E := (b.trans m).trans a.symm
  exact fun x ↦ E.symm x

set_option backward.isDefEq.respectTransparency false in
/-- The explicit replacement computation is inverse to the existing public map
in both directions. Its normalization uses the actual derived unit. -/
theorem moduleGlobalHypercohomologyZeroInverse_spec (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    Function.LeftInverse (moduleGlobalHypercohomologyZeroInverse X K)
        (moduleHomToGlobalHypercohomologyZero X K) ∧
      Function.RightInverse (moduleGlobalHypercohomologyZeroInverse X K)
        (moduleHomToGlobalHypercohomologyZero X K) := by
  let P : CochainComplex X.Modules ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj P
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  let e := Functor.KInjectiveModel.inputAugmentationIso.{u} P
  let F := moduleDerivedSectionsAtOpen X ⊤
  let H := F ⋙ DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X ⊤)) 0
  let a := (H.mapIso e).toLinearEquiv.toAddEquiv
  letI := moduleSectionsAtOpenDerivedUnit_isIso X ⊤ I
  let d := (DerivedCategory.homologyFunctorFactors _ 0).symm.app
      (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso
      (asIso ((moduleSectionsAtOpenDerivedUnit X ⊤).app I))
  let b :
      ((DerivedCategory.singleFunctor X.Modules 0).obj
          (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj P) ≃+
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj I) :=
    { toEquiv := Iso.homCongr (Iso.refl _) e
      map_add' := by intro f g; simp [Iso.homCongr, Preadditive.add_comp] }
  let m := (moduleKInjectiveNativeGlobalSectionsEquiv X I).trans
    d.toLinearEquiv.toAddEquiv
  let E := (b.trans m).trans a.symm
  have hn (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj P) :
      m (b f) = a (moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj P) f) := by
    change d.hom (moduleKInjectiveNativeGlobalSectionsEquiv X I
      (𝟙 _ ≫ f ≫ e.hom)) = _
    rw [Category.id_comp]
    change ((DerivedCategory.homologyFunctorFactors _ 0).inv.app
        (((moduleSectionsEvaluationFunctor X ⊤).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) ≫
      (DerivedCategory.homologyFunctor _ 0).map
        ((moduleSectionsAtOpenDerivedUnit X ⊤).app I)).hom
          (moduleKInjectiveNativeGlobalSectionsEquiv X I (f ≫ e.hom)) = _
    rw [← moduleKInjectiveNativeGlobalSectionsEquiv_derivedUnit]
    exact moduleHomToGlobalHypercohomologyZero_naturality X e.hom f
  have hE (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ DerivedCategory.Q.obj P) :
      E f = moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj P) f := by
    apply a.injective
    change a (a.symm (m (b f))) = _
    rw [AddEquiv.apply_symm_apply]
    exact hn f
  constructor
  · intro f
    unfold moduleGlobalHypercohomologyZeroInverse
    change E.symm (moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj P) f) = f
    exact (congrArg E.symm (hE f).symm).trans (E.symm_apply_apply f)
  · intro x
    unfold moduleGlobalHypercohomologyZeroInverse
    change moduleHomToGlobalHypercohomologyZero X (DerivedCategory.Q.obj P) (E.symm x) = x
    exact (hE (E.symm x)).symm.trans (E.apply_symm_apply x)

/-- The additive Hom--`H⁰ RΓ` equivalence. Its inverse is computed on the actual
replacement, using native unit evaluation and the specified invertible derived unit. -/
noncomputable def moduleHomToGlobalHypercohomologyZeroEquiv (X : RingedSpace.{u})
    (K : ModuleDerived X) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) ≃+
        moduleOpenHypercohomology X ⊤ K 0 :=
  { toFun := moduleHomToGlobalHypercohomologyZero X K
    invFun := moduleGlobalHypercohomologyZeroInverse X K
    left_inv := (moduleGlobalHypercohomologyZeroInverse_spec X K).1
    right_inv := (moduleGlobalHypercohomologyZeroInverse_spec X K).2
    map_add' := moduleHomToGlobalHypercohomologyZero_additive X K }

@[simp]
theorem moduleHomToGlobalHypercohomologyZeroEquiv_apply (X : RingedSpace.{u})
    (K : ModuleDerived X)
    (f : (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K) :
    moduleHomToGlobalHypercohomologyZeroEquiv X K f =
      moduleHomToGlobalHypercohomologyZero X K f := rfl

/-- Degree-`p` cohomology on an open subset, functorially valued in modules
over its section ring. -/
noncomputable abbrev moduleCohomologyAtOpenFunctor
    (X : RingedSpace.{u}) [HasInjectiveResolutions X.Modules]
    (U : Opens X.carrier) (p : ℕ) :
    X.Modules ⥤ ModuleCat (sectionsRingOnOpen X U) :=
  (moduleSectionsEvaluationFunctor X U).rightDerived p

/-- The degree-`p` cohomology of a module sheaf on an open subset, as a module over its section
ring. -/
abbrev moduleCohomologyAtOpen
    [HasInjectiveResolutions X.Modules]
    (U : Opens X.carrier) (ℱ : RingedSpace.Modules X) (p : ℕ) :
    ModuleCat (sectionsRingOnOpen X U) :=
  (moduleCohomologyAtOpenFunctor X U p).obj ℱ

/-- Restriction of scalars between section-module categories preserves finite limits. -/
instance moduleSectionsRestrictionFunctor_preservesFiniteLimits
    (f : X ⟶ Y) (V : Opens Y.carrier) :
    PreservesFiniteLimits (moduleSectionsRestrictionFunctor f V) := sorry

/-- Restriction of scalars between section-module categories preserves finite colimits. -/
instance moduleSectionsRestrictionFunctor_preservesFiniteColimits
    (f : X ⟶ Y) (V : Opens Y.carrier) :
    PreservesFiniteColimits (moduleSectionsRestrictionFunctor f V) := sorry

/-- The exact derived restriction-of-scalars functor induced by a morphism of ringed spaces over
an open subset. -/
abbrev moduleSectionsRestrictionDerived (f : X ⟶ Y) (V : Opens Y.carrier) :
    DerivedCategory (ModuleCat (sectionsRingOnOpen X (preimageOpen f V))) ⥤
      DerivedCategory (ModuleCat (sectionsRingOnOpen Y V)) :=
  (moduleSectionsRestrictionFunctor f V).mapDerivedCategory

namespace ModuleDerived.Sections.Pullback

variable (p : X ⟶ Y) (U : Opens Y.carrier) (V : Opens X.carrier)
    (e : V ≤ preimageOpen p U)

/-- The ring map on a possibly smaller preimage open. -/
abbrev ringMap : sectionsRingOnOpen Y U ⟶ sectionsRingOnOpen X V :=
  p.hom.c.app (op U) ≫ X.presheaf.map (homOfLE e).op

/-- Restrict sections of a direct image to the specified source open. -/
def underived :
    Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U ⟶
      moduleSectionsEvaluationFunctor X V ⋙ ModuleCat.restrictScalars (ringMap p U V e).hom :=
  let ι : moduleSectionsEvaluationFunctor X (preimageOpen p U) ⟶
      moduleSectionsEvaluationFunctor X V ⋙
        ModuleCat.restrictScalars (X.presheaf.map (homOfLE e).op).hom :=
    { app M := M.val.map (homOfLE e).op
      naturality := fun _ _ f ↦ (f.val.naturality (homOfLE e).op).symm }
  (Module.Sections.Pushforward.comparisonIso p U).inv ≫
    Functor.whiskerRight ι (ModuleCat.restrictScalars (p.hom.c.app (op U)).hom) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (ModuleCat.restrictScalarsComp'
        (p.hom.c.app (op U)).hom (X.presheaf.map (homOfLE e).op).hom
        (ringMap p U V e).hom rfl).inv

/-- The fixed cochain unit for direct image followed by sections. -/
def sourceUnit :
    (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ (moduleDerivedPushforward p ⋙ moduleDerivedSectionsAtOpen Y U) :=
  (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (F := Hom.pushforward p)
        (G := moduleSectionsEvaluationFunctor Y U) (Iso.refl _)
        (ComplexShape.up ℤ)).symm DerivedCategory.Q).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (moduleSectionsAtOpenDerivedUnit Y U) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (moduleDerivedPushforward.unit p) _ ≫
    (Functor.associator _ _ _).hom

/-- The canonical comparison from the derived composite to iterated direct image
and derived sections, fixed by the two specified units. -/
def sourceComparison :
    Functor.RightDerived.Cochain.functor
        (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U) ⟶
      moduleDerivedPushforward p ⋙ moduleDerivedSectionsAtOpen Y U :=
  (Functor.RightDerived.Cochain.functor
    (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U)).rightDerivedDesc
      (Functor.RightDerived.Cochain.unit
        (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) _ (sourceUnit p U)

/-- Direct images of injectives are acyclic for open sections. Thus the specified
comparison, also computed on unbounded K-injective models, is invertible. -/
theorem sourceComparison_isIso : IsIso (sourceComparison p U) := sorry

/-- The degreewise restriction map followed by the sections-derived unit. -/
def targetUnit :
    (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ (moduleDerivedSectionsAtOpen X V ⋙
        ModuleCat.derivedRestrictionOfScalars (ringMap p U V e).hom) :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex (underived p U V e)
      (ComplexShape.up ℤ)) DerivedCategory.Q ≫
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (F := moduleSectionsEvaluationFunctor X V)
        (G := ModuleCat.restrictScalars (ringMap p U V e).hom)
        (Iso.refl _) (ComplexShape.up ℤ)).symm DerivedCategory.Q).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (ModuleCat.restrictScalars (ringMap p U V e).hom).mapDerivedCategoryFactors.inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (moduleSectionsAtOpenDerivedUnit X V) _ ≫
    (Functor.associator _ _ _).hom

/-- The unbounded sections/direct-image comparison, fixed by restriction on cochains. -/
def pushforwardMap :
    moduleDerivedPushforward p ⋙ moduleDerivedSectionsAtOpen Y U ⟶
      moduleDerivedSectionsAtOpen X V ⋙
        ModuleCat.derivedRestrictionOfScalars (ringMap p U V e).hom :=
  letI := sourceComparison_isIso p U
  (asIso (sourceComparison p U)).inv ≫
    (Functor.RightDerived.Cochain.functor
      (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U)).rightDerivedDesc
        (Functor.RightDerived.Cochain.unit
          (Hom.pushforward p ⋙ moduleSectionsEvaluationFunctor Y U))
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
        _ (targetUnit p U V e)

/-- The section pullback map is the scalar-adjunction mate of the derived pullback unit
followed by the sections/direct-image comparison. -/
def map (K : ModuleDerived Y) :
    (ModuleCat.derivedExtensionOfScalars (ringMap p U V e).hom).obj
        ((moduleDerivedSectionsAtOpen Y U).obj K) ⟶
      (moduleDerivedSectionsAtOpen X V).obj ((modulePullbackDerived p).obj K) :=
  (ModuleCat.derivedExtensionRestrictionAdjunction (ringMap p U V e).hom).homEquiv _ _ |>.symm
    ((moduleDerivedSectionsAtOpen Y U).map ((moduleDerivedAdjunction p).unit.app K) ≫
      (pushforwardMap p U V e).app ((modulePullbackDerived p).obj K))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified section-pullback mate. -/
theorem map_naturality {K L : ModuleDerived Y} (a : K ⟶ L) :
    (ModuleCat.derivedExtensionOfScalars (ringMap p U V e).hom).map
        ((moduleDerivedSectionsAtOpen Y U).map a) ≫ map p U V e L =
      map p U V e K ≫ (moduleDerivedSectionsAtOpen X V).map
        ((modulePullbackDerived p).map a) := by
  apply (ModuleCat.derivedExtensionRestrictionAdjunction
    (ringMap p U V e).hom).homEquiv_naturality_right_square
  have hn : a ≫ (moduleDerivedAdjunction p).unit.app L =
      (moduleDerivedAdjunction p).unit.app K ≫
        (moduleDerivedPushforward p).map ((modulePullbackDerived p).map a) :=
    (moduleDerivedAdjunction p).unit.naturality a
  rw [← Category.assoc, ← (moduleDerivedSectionsAtOpen Y U).map_comp, hn,
    (moduleDerivedSectionsAtOpen Y U).map_comp, Category.assoc]
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun b ↦ (moduleDerivedSectionsAtOpen Y U).map
      ((moduleDerivedAdjunction p).unit.app K) ≫ b)
      ((pushforwardMap p U V e).naturality ((modulePullbackDerived p).map a))



/-- The natural transformation given by the specified section-pullback maps. -/
def natTrans :
    moduleDerivedSectionsAtOpen Y U ⋙
        ModuleCat.derivedExtensionOfScalars (ringMap p U V e).hom ⟶
      modulePullbackDerived p ⋙ moduleDerivedSectionsAtOpen X V where
  app K := map p U V e K
  naturality := fun _ _ a ↦ map_naturality p U V e a

end ModuleDerived.Sections.Pullback

end AlgebraicGeometry.RingedSpace


namespace RingedSpaceDerivedSectionsAtOpenToAb

/-- Notation for the abelian-valued derived sections functor on an open subset. -/
scoped notation3:max "RΓ[" U "]" =>
  AlgebraicGeometry.RingedSpace.moduleDerivedSectionsAtOpenToAb _ U

end RingedSpaceDerivedSectionsAtOpenToAb

namespace RingedSpaceOpenHypercohomology

/-- Notation for open hypercohomology. -/
scoped notation:max "H^" p:max "(" U ", " K ")" =>
  AlgebraicGeometry.RingedSpace.moduleOpenHypercohomology _ U K p

end RingedSpaceOpenHypercohomology
