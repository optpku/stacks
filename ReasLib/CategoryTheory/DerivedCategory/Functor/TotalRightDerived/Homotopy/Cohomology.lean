module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.Functor.Derived.CohomologyComparison

/-!
# Cohomology of unbounded total right-derived functors

This leaf exposes the cochain-level value and cohomology functors attached to the
construction-neutral total right-derived functor.  Filtered, geometric, and spectral-sequence
applications can therefore use the ordinary functorial API instead of rebuilding object and map
formulas.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The cochain-level total right-derived functor of an additive functor. -/
@[stacks 05S9 "cochain-level total right-derived functor"]
abbrev cochainFunctor (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    CochainComplex A ℤ ⥤ DerivedCategory B :=
  (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ⋙ functor F

/-- Degree-`n` cohomology after applying an unbounded total right-derived functor. -/
@[stacks 05S9 "cohomology after an unbounded total right-derived functor"]
abbrev cohomologyFunctor (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] (n : ℤ) :
    DerivedCategory A ⥤ B :=
  functor F ⋙ DerivedCategory.homologyFunctor B n

/-- Degree-`n` cohomology after localizing a cochain complex and applying an unbounded total
right-derived functor. -/
@[stacks 05S9 "cochain-level unbounded total right-derived cohomology"]
abbrev cochainCohomologyFunctor (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] (n : ℤ) :
    CochainComplex A ℤ ⥤ B :=
  cochainFunctor F ⋙ DerivedCategory.homologyFunctor B n

/-- The degree-`n` cohomology of the unbounded total right-derived value of a cochain complex. -/
@[stacks 05S9 "unbounded total right-derived cohomology"]
abbrev cochainCohomology (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (K : CochainComplex A ℤ) (n : ℤ) : B :=
  (cochainCohomologyFunctor F n).obj K

/-- The map on unbounded total right-derived cohomology induced by a cochain map. -/
@[stacks 05S9 "map on unbounded total right-derived cohomology"]
abbrev cochainCohomologyMap (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ) :
    cochainCohomology F K n ⟶ cochainCohomology F L n :=
  (cochainCohomologyFunctor F n).map f



end CategoryTheory.Functor.RightDerived.Homotopy


namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

section KInjective

set_option backward.isDefEq.respectTransparency false

universe κ

variable (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{κ} A]
variable [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- The specified replacement model maps to the existing total derived functor by
its actual extension formula, using the latter's fixed unit. -/
def kInjectiveComparison : KInjectiveModel.derived.{κ} F ⟶ functor F :=
  KInjectiveModel.Homotopy.extensionDesc F (functor F) (unit F)

/-- The specified comparison respects the homotopy units. -/
theorem kInjectiveComparison_unit :
    KInjectiveModel.Homotopy.unit F ≫
      whiskerLeft DerivedCategory.Qh (kInjectiveComparison F) = unit F :=
  KInjectiveModel.Homotopy.extensionDesc_fac F (functor F) (unit F)

/-- Both universal maps are fixed by the units, so the comparison is invertible. -/
theorem kInjectiveComparison_isIso : IsIso (kInjectiveComparison F) := by
  letI : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  let e := KInjectiveModel.Homotopy.isoOfModel F (functor F) (unit F)
  have h : kInjectiveComparison F = e.hom := by
    apply (KInjectiveModel.derived F).rightDerived_ext
      (KInjectiveModel.Homotopy.unit F) (HomotopyCategory.quasiIso A (up ℤ))
    rw [kInjectiveComparison_unit]
    symm
    dsimp only [e, KInjectiveModel.Homotopy.isoOfModel,
      Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
    simpa only [Category.id_comp, Iso.refl_hom] using
      (Functor.rightDerivedNatTrans_fac (KInjectiveModel.derived F) (functor F)
        (KInjectiveModel.Homotopy.unit F) (unit F)
        (HomotopyCategory.quasiIso A (up ℤ)) (𝟙 _))
  rw [h]
  infer_instance

/-- Only the uniquely determined inverse of the specified comparison is used. -/
def kInjectiveComparisonIso : KInjectiveModel.derived.{κ} F ≅ functor F := by
  letI := kInjectiveComparison_isIso F
  exact asIso (kInjectiveComparison F)

/-- The cochain unit is the actual replacement augmentation under this comparison. -/
theorem kInjectiveComparison_cochainUnit :
    KInjectiveModel.unit F ≫
      whiskerLeft DerivedCategory.Q (kInjectiveComparison F) = cochainUnit F := by
  have h := congrArg (KInjectiveModel.Homotopy.extensionOnCochains F (functor F))
    (kInjectiveComparison_unit F)
  rw [KInjectiveModel.Homotopy.extensionOnCochains_unit] at h
  ext K
  have hh := NatTrans.congr_app h K
  simp only [KInjectiveModel.Homotopy.extensionOnCochains, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp] at hh
  dsimp only [cochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app]
  erw [Category.id_comp]
  exact hh

/-- Naturality on the actual derived objects, including arbitrary localized morphisms. -/
@[reassoc]
theorem kInjectiveComparison_naturality {M N : DerivedCategory A} (f : M ⟶ N) :
    (KInjectiveModel.derived F).map f ≫ (kInjectiveComparison F).app N =
      (kInjectiveComparison F).app M ≫ (functor F).map f :=
  (kInjectiveComparison F).naturality f


omit [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))] in
/-- Sections of the augmentation of a K-injective complex are invertible after
localization: that augmentation is a homotopy equivalence. -/
theorem kInjectiveModelUnit_isIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((KInjectiveModel.unit.{κ} F).app I) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{κ} A
  letI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A I
  let a : I ⟶ R.obj I := η.app I
  have hη : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp hη
  haveI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map a) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  change IsIso (𝟙 _ ≫ DerivedCategory.Q.map
    ((F.mapHomologicalComplex (up ℤ)).map a) ≫ (KInjectiveModel.fac F).inv.app I)
  infer_instance

/-- The existing total-derived unit computes on every supplied K-injective
representative, without choosing a representative from an existence proposition. -/
theorem cochainUnit_isIso_of_isKInjective (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((cochainUnit F).app I) := by
  rw [← kInjectiveComparison_cochainUnit F]
  letI : IsIso ((KInjectiveModel.unit.{κ} F).app I) := kInjectiveModelUnit_isIso F I
  letI : IsIso (kInjectiveComparison F) := kInjectiveComparison_isIso F
  change IsIso ((KInjectiveModel.unit F).app I ≫
    (kInjectiveComparison F).app (DerivedCategory.Q.obj I))
  infer_instance

/-- The specified cochain unit, completed by its unique inverse. -/
def kInjectiveCochainIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (up ℤ)).obj I) ≅
      (functor F).obj (DerivedCategory.Q.obj I) := by
  letI : IsIso ((cochainUnit F).app I) := cochainUnit_isIso_of_isKInjective F I
  exact asIso ((cochainUnit F).app I)

/-- A supplied K-injective resolution computes the actual total-derived value. -/
def kInjectiveRepresentativeIso {K I : CochainComplex A ℤ}
    (s : K ⟶ I) [QuasiIso s] [I.IsKInjective] :
    (functor F).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (up ℤ)).obj I) :=
  (functor F).mapIso (asIso (DerivedCategory.Q.map s)) ≪≫
    (kInjectiveCochainIso F I).symm

/-- The representative computation is normalized by the original cochain unit. -/
@[reassoc]
theorem kInjectiveRepresentativeIso_unit {K I : CochainComplex A ℤ}
    (s : K ⟶ I) [QuasiIso s] [I.IsKInjective] :
    (cochainUnit F).app K ≫ (kInjectiveRepresentativeIso F s).hom =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map s) := by
  change (cochainUnit F).app K ≫
    ((functor F).map (DerivedCategory.Q.map s) ≫ (kInjectiveCochainIso F I).inv) = _
  have hn := (cochainUnit F).naturality s
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  change _ ≫ ((kInjectiveCochainIso F I).hom ≫ (kInjectiveCochainIso F I).inv) = _
  rw [Iso.hom_inv_id, Category.comp_id]

/-- Homotopic resolutions into the same K-injective representative give exactly
the same computation map. -/
theorem kInjectiveRepresentativeIso_homotopy {K I : CochainComplex A ℤ}
    {s t : K ⟶ I} [QuasiIso s] [QuasiIso t] [I.IsKInjective]
    (h : Homotopy s t) :
    (kInjectiveRepresentativeIso F s).hom = (kInjectiveRepresentativeIso F t).hom := by
  change (functor F).map (DerivedCategory.Q.map s) ≫ _ =
    (functor F).map (DerivedCategory.Q.map t) ≫ _
  rw [DerivedCategory.Q_map_eq_of_homotopy A h]

/-- Comparison of any two supplied K-injective resolutions is independent of
the cochain lift: only its localized triangle is used. -/
@[reassoc]
theorem kInjectiveRepresentativeIso_change {K I J : CochainComplex A ℤ}
    (s : K ⟶ I) (t : K ⟶ J) [QuasiIso s] [QuasiIso t]
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J)
    (hf : DerivedCategory.Q.map s ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map t) :
    (kInjectiveRepresentativeIso F s).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map f) =
      (kInjectiveRepresentativeIso F t).hom := by
  have hn := (cochainUnit F).naturality f
  simp only [Functor.comp_map] at hn
  change DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map f) ≫
    (kInjectiveCochainIso F J).hom =
    (kInjectiveCochainIso F I).hom ≫ (functor F).map (DerivedCategory.Q.map f) at hn
  have hi : (kInjectiveCochainIso F I).inv ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map f) =
      (functor F).map (DerivedCategory.Q.map f) ≫ (kInjectiveCochainIso F J).inv := by
    apply (cancel_epi (kInjectiveCochainIso F I).hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using
      congrArg (fun a => a ≫ (kInjectiveCochainIso F J).inv) hn
  change ((functor F).map (DerivedCategory.Q.map s) ≫
      (kInjectiveCochainIso F I).inv) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map f) =
    (functor F).map (DerivedCategory.Q.map t) ≫ (kInjectiveCochainIso F J).inv
  rw [Category.assoc, hi, ← Category.assoc, ← Functor.map_comp, hf]


omit [IsGrothendieckAbelian.{κ} A] in
/-- A lift between representatives always exists when the target is K-injective.
The lift is used only inside this proposition; no object or morphism is selected
from an unproved existence statement. -/
theorem exists_kInjectiveRepresentativeMap {K I J : CochainComplex A ℤ}
    (s : K ⟶ I) [QuasiIso s] (t : K ⟶ J) [J.IsKInjective] :
    ∃ f : I ⟶ J,
      DerivedCategory.Q.map s ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map t := by
  let q := HomotopyCategory.quotient A (up ℤ)
  let e := DerivedCategory.quotientCompQhIso A
  obtain ⟨fH, hfH⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj I) J).surjective
    (e.hom.app I ≫ CategoryTheory.inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map t ≫ e.inv.app J)
  obtain ⟨f, hf⟩ := q.map_surjective fH
  refine ⟨f, ?_⟩
  have h : DerivedCategory.Q.map f =
      CategoryTheory.inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map t := by
    apply (cancel_epi (e.hom.app I)).mp
    rw [← DerivedCategory.quotientCompQhIso_hom_naturality]
    change DerivedCategory.Qh.map (q.map f) ≫ e.hom.app J = _
    rw [hf, hfH]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h, IsIso.hom_inv_id_assoc]

section LeftExact

variable [Limits.PreservesFiniteLimits F]

/-- The cycle-class comparison on integer-indexed cochain complexes. This is the
same short-complex map used by the geometric cohomology-over-sections API. -/
def cochainHomologyComparisonNatTrans (n : ℤ) :
    F.mapHomologicalComplex (up ℤ) ⋙ HomologicalComplex.homologyFunctor B (up ℤ) n ⟶
      HomologicalComplex.homologyFunctor A (up ℤ) n ⋙ F where
  app K := Derived.CohomologyComparison.homologyComparison F (K.sc n)
  naturality {K L} f := Derived.CohomologyComparison.homologyComparison_naturality F
    ((HomologicalComplex.shortComplexFunctor A (up ℤ) n).map f)

/-- Normalization of the comparison by the quotient of cycles. -/
@[reassoc]
theorem cochainHomologyComparisonNatTrans_cycles (K : CochainComplex A ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (up ℤ)).obj K).homologyπ n) ≫
        (cochainHomologyComparisonNatTrans F n).app K =
      Derived.CohomologyComparison.cyclesComparison F (K.sc n) ≫
        F.map (K.homologyπ n) :=
  Derived.CohomologyComparison.homologyπ_homologyComparison F (K.sc n)

/-- Cohomology of the specified augmentation, with its genuinely proved inverse. -/
def replacementHomologyIso (n : ℤ) :
    HomologicalComplex.homologyFunctor A (up ℤ) n ≅
      CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A ⋙
        HomologicalComplex.homologyFunctor A (up ℤ) n := by
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{κ} A
  let α : HomologicalComplex.homologyFunctor A (up ℤ) n ⟶
      CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A ⋙
        HomologicalComplex.homologyFunctor A (up ℤ) n :=
    Functor.whiskerRight η (HomologicalComplex.homologyFunctor A (up ℤ) n)
  letI (K : CochainComplex A ℤ) : IsIso (α.app K) := by
    letI : QuasiIso (η.app K) :=
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A K
    change IsIso (HomologicalComplex.homologyMap (η.app K) n)
    infer_instance
  letI := NatIso.isIso_of_isIso_app α
  exact asIso α

/-- The specified model comparison before descent. Its only inverse is that of
cohomology of the actual quasi-isomorphic augmentation, not an acyclicity claim. -/
def modelHomologyComparisonOnCochains (n : ℤ) :
    DerivedCategory.Q ⋙ KInjectiveModel.derived.{κ} F ⋙
        DerivedCategory.homologyFunctor B n ⟶
      DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n ⋙ F :=
  Functor.whiskerRight (KInjectiveModel.fac F).hom (DerivedCategory.homologyFunctor B n) ≫
    Functor.whiskerLeft
      (CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A)
      (Functor.whiskerLeft (F.mapHomologicalComplex (up ℤ))
          (DerivedCategory.homologyFunctorFactors B n).hom ≫
        cochainHomologyComparisonNatTrans F n) ≫
    Functor.whiskerRight (replacementHomologyIso (A := A) n).inv F ≫
    Functor.whiskerRight (DerivedCategory.homologyFunctorFactors A n).inv F

/-- The cochain model uses exactly the cycle-class map of the specified replacement. -/
theorem modelHomologyComparisonOnCochains_app (K : CochainComplex A ℤ) (n : ℤ) :
    (modelHomologyComparisonOnCochains F n).app K =
      (DerivedCategory.homologyFunctor B n).map ((KInjectiveModel.fac F).hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors B n).hom.app
          ((F.mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A).obj K)) ≫
        (cochainHomologyComparisonNatTrans F n).app
          ((CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A).obj K) ≫
        F.map ((replacementHomologyIso (A := A) n).inv.app K) ≫
        F.map ((DerivedCategory.homologyFunctorFactors A n).inv.app K) := by
  simp only [modelHomologyComparisonOnCochains, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]

/-- The model comparison is normalized by the actual augmentation unit.
Naturality of the ordinary comparison cancels the homology of the augmentation. -/
@[reassoc]
theorem modelHomologyComparisonOnCochains_unit (K : CochainComplex A ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor B n).map ((KInjectiveModel.unit F).app K) ≫
        (modelHomologyComparisonOnCochains F n).app K =
      (DerivedCategory.homologyFunctorFactors B n).hom.app
          ((F.mapHomologicalComplex (up ℤ)).obj K) ≫
        (cochainHomologyComparisonNatTrans F n).app K ≫
        F.map ((DerivedCategory.homologyFunctorFactors A n).inv.app K) := by
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{κ} A
  rw [modelHomologyComparisonOnCochains_app]
  have hu : (KInjectiveModel.unit F).app K ≫ (KInjectiveModel.fac F).hom.app K =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map (η.app K)) := by
    simp only [KInjectiveModel.unit, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.whiskerRight_app, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
    rfl
  rw [← Functor.map_comp_assoc, hu]
  erw [NatTrans.naturality_assoc (DerivedCategory.homologyFunctorFactors B n).hom
    ((F.mapHomologicalComplex (up ℤ)).map (η.app K))]
  erw [NatTrans.naturality_assoc (cochainHomologyComparisonNatTrans F n) (η.app K)]
  have h : HomologicalComplex.homologyMap (η.app K) n ≫
      (replacementHomologyIso (A := A) n).inv.app K = 𝟙 _ :=
    (replacementHomologyIso (A := A) n).hom_inv_id_app K
  simp only [Functor.comp_map, Category.assoc]
  erw [← F.map_comp_assoc, h, F.map_id, Category.id_comp]
  rfl


/-- Descent of the actual cycle-class map through quasi-isomorphisms. -/
def modelHomologyComparison (n : ℤ) :
    KInjectiveModel.derived.{κ} F ⋙ DerivedCategory.homologyFunctor B n ⟶
      DerivedCategory.homologyFunctor A n ⋙ F :=
  Localization.liftNatTrans (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (up ℤ))
    (DerivedCategory.Q ⋙ KInjectiveModel.derived F ⋙ DerivedCategory.homologyFunctor B n)
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n ⋙ F)
    (KInjectiveModel.derived F ⋙ DerivedCategory.homologyFunctor B n)
    (DerivedCategory.homologyFunctor A n ⋙ F) (modelHomologyComparisonOnCochains F n)

/-- Localization descent retains the specified cochain maps. -/
@[simp]
theorem modelHomologyComparison_app_Q (K : CochainComplex A ℤ) (n : ℤ) :
    (modelHomologyComparison F n).app (DerivedCategory.Q.obj K) =
      (modelHomologyComparisonOnCochains F n).app K := by
  simp only [modelHomologyComparison, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- The canonical comparison `Hⁿ(RF(K)) → F(Hⁿ(K))` on the actual derived category.
Boundedness and acyclicity are needed for invertibility, not for this map. -/
def homologyComparison (n : ℤ) :
    cohomologyFunctor F n ⟶ DerivedCategory.homologyFunctor A n ⋙ F :=
  Functor.whiskerRight (kInjectiveComparisonIso F).inv
      (DerivedCategory.homologyFunctor B n) ≫ modelHomologyComparison F n

/-- On an input cochain complex, the actual comparison is the specified model
cycle-class map, transported by the unit-normalized model identification. -/
theorem homologyComparison_app_Q (K : CochainComplex A ℤ) (n : ℤ) :
    (homologyComparison F n).app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor B n).map
          ((kInjectiveComparisonIso F).inv.app (DerivedCategory.Q.obj K)) ≫
        (modelHomologyComparisonOnCochains F n).app K := by
  simp only [homologyComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    modelHomologyComparison_app_Q]

/-- The specified total-derived comparison composed with the specified cochain
unit is the ordinary cycle-class comparison, through the homology factorization. -/
@[reassoc]
theorem homologyComparison_cochainUnit (K : CochainComplex A ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor B n).map ((cochainUnit F).app K) ≫
        (homologyComparison F n).app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors B n).hom.app
          ((F.mapHomologicalComplex (up ℤ)).obj K) ≫
        (cochainHomologyComparisonNatTrans F n).app K ≫
        F.map ((DerivedCategory.homologyFunctorFactors A n).inv.app K) := by
  rw [homologyComparison_app_Q, ← kInjectiveComparison_cochainUnit F]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.map_comp,
    Category.assoc]
  change _ ≫ ((DerivedCategory.homologyFunctor B n).map
    ((kInjectiveComparisonIso F).hom.app (DerivedCategory.Q.obj K)) ≫
    (DerivedCategory.homologyFunctor B n).map
    ((kInjectiveComparisonIso F).inv.app (DerivedCategory.Q.obj K)) ≫ _) = _
  erw [← Functor.map_comp_assoc (DerivedCategory.homologyFunctor B n)
    ((kInjectiveComparisonIso F).hom.app (DerivedCategory.Q.obj K))
    ((kInjectiveComparisonIso F).inv.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
  exact modelHomologyComparisonOnCochains_unit F K n

omit [HasDerivedCategory A] [HasDerivedCategory B] [IsGrothendieckAbelian.{κ} A]
  [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A (up ℤ))] in
/-- At a strict lower bound the ordinary comparison is a comparison of kernels:
there are no incoming boundaries. This is the same cycles construction as for
nonnegative complexes indexed by natural numbers. -/
theorem cochainHomologyComparisonNatTrans_isIso_of_isStrictlyGE
    (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    IsIso ((cochainHomologyComparisonNatTrans F n).app K) := by
  have hf : (K.sc n).f = 0 := by
    change K.d ((up ℤ).prev n) n = 0
    have hp : (up ℤ).prev n = n - 1 := (up ℤ).prev_eq' (by
      change n - 1 + 1 = n
      omega)
    rw [hp]
    exact (K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src
      (K.d (n - 1) n) 0
  letI := (K.sc n).isIso_homologyπ hf
  letI := ((K.sc n).map F).isIso_homologyπ (by
    change F.map (K.sc n).f = 0
    rw [hf, F.map_zero])
  have he : (cochainHomologyComparisonNatTrans F n).app K =
      CategoryTheory.inv ((K.sc n).map F).homologyπ ≫
        (Derived.CohomologyComparison.cyclesComparisonIso F (K.sc n)).hom ≫
        F.map (K.sc n).homologyπ := by
    apply (cancel_epi ((K.sc n).map F).homologyπ).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      Derived.CohomologyComparison.cyclesComparisonIso_hom]
    exact Derived.CohomologyComparison.homologyπ_homologyComparison F (K.sc n)
  rw [he]
  infer_instance

/-- A K-injective representative strictly supported above its lower bound computes
the specified invertible comparison in that degree. -/
theorem homologyComparison_isIso_of_isKInjective_of_isStrictlyGE
    (K : CochainComplex A ℤ) (n : ℤ) [K.IsKInjective] [K.IsStrictlyGE n] :
    IsIso ((homologyComparison F n).app (DerivedCategory.Q.obj K)) := by
  let H := DerivedCategory.homologyFunctor B n
  let a := H.map ((cochainUnit F).app K)
  let b := (DerivedCategory.homologyFunctorFactors B n).hom.app
      ((F.mapHomologicalComplex (up ℤ)).obj K) ≫
    (cochainHomologyComparisonNatTrans F n).app K ≫
    F.map ((DerivedCategory.homologyFunctorFactors A n).inv.app K)
  letI := cochainUnit_isIso_of_isKInjective F K
  letI := cochainHomologyComparisonNatTrans_isIso_of_isStrictlyGE F K n
  have he : (homologyComparison F n).app (DerivedCategory.Q.obj K) = CategoryTheory.inv a ≫ b := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact homologyComparison_cochainUnit F K n
  rw [he]
  dsimp only [a, b, H]
  infer_instance

/-- Compatibility with every localized morphism, hence also any lower-truncation
transition supplied as a morphism in the derived category. -/
@[reassoc]
theorem homologyComparison_naturality (n : ℤ)
    {K L : DerivedCategory A} (f : K ⟶ L) :
    (cohomologyFunctor F n).map f ≫ (homologyComparison F n).app L =
      (homologyComparison F n).app K ≫
        F.map ((DerivedCategory.homologyFunctor A n).map f) :=
  (homologyComparison F n).naturality f

end LeftExact

end KInjective

end CategoryTheory.Functor.RightDerived.Homotopy
