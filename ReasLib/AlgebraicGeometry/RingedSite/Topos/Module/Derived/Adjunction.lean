module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback.RingModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import Mathlib.CategoryTheory.Localization.Opposite
public import ReasLib.CategoryTheory.Functor.Derived.Exact

@[expose] public section

open CategoryTheory ComplexShape

universe uX vX uY vY w wG

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : ToposHom X Y)
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [HasModulePullbackDerived f] [HasModulePushforwardDerived f]

/-- Absolute-derived pair conditions for the canonical ringed-topos module
adjunction. This is proof-only; the unit and counit are not supplied as data. -/
abbrev HasModuleDerivedAdjunction : Prop :=
  CategoryTheory.Adjunction.TotalDerived.HasPair
    (G := f.modulePullbackHomotopy)
    (F := @Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
      (modulePushforward_additive f) (up ℤ))
    (RingedSite.Hom.ModuleQis.{w} Y) (RingedSite.Hom.ModuleQis.{w} X)
    (L1 := RingedSite.Hom.moduleLocalization.{w} Y)
    (L2 := RingedSite.Hom.moduleLocalization.{w} X)

/-- The canonical derived pullback--pushforward adjunction, obtained by
deriving the explicit geometric/scalar module adjunction. -/
noncomputable def moduleDerivedAdjunction [HasModuleDerivedAdjunction f] :
    f.modulePullbackDerived ⊣ f.modulePushforwardDerived :=
  CategoryTheory.Adjunction.TotalDerived.HasPair.derived
    (G := f.modulePullbackHomotopy)
    (F := @Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
      (modulePushforward_additive f) (up ℤ))
    (@Adjunction.mapHomotopyCategoryAdjunction _ _ _ _ _ _ _ _
      (modulePullback_additive f) (modulePushforward_additive f) f.moduleAdjunction)
    (RingedSite.Hom.ModuleQis.{w} Y) (RingedSite.Hom.ModuleQis.{w} X)


/-- Module direct image applied to homotopy classes of cochain maps. -/
noncomputable abbrev modulePushforwardHomotopy :
    Hom.ModuleHomotopy.{w} X ⥤ Hom.ModuleHomotopy.{w} Y :=
  @Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
    (modulePushforward_additive f) (up ℤ)

/-- The module adjunction applied degreewise and descended to homotopy classes.
Its unit and counit are the images of the original module unit and counit. -/
noncomputable abbrev moduleHomotopyAdjunction :
    f.modulePullbackHomotopy ⊣
      @Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
        (modulePushforward_additive f) (up ℤ) :=
  @Adjunction.mapHomotopyCategoryAdjunction _ _ _ _ _ _ _ _
    (modulePullback_additive f) (modulePushforward_additive f) f.moduleAdjunction

/-- The existing derived unit retains the underived unit and both localization
structure maps. This fixes the comparison independently of a resolution model. -/
theorem moduleDerivedAdjunction_unit_fac_app [HasModuleDerivedAdjunction f]
    (I : Hom.ModuleHomotopy.{w} Y) :
    (moduleDerivedAdjunction f).unit.app ((Hom.moduleLocalization Y).obj I) ≫
        f.modulePushforwardDerived.map
          (((modulePullbackToDerived f).totalLeftDerivedCounit
            (Hom.moduleLocalization Y) (Hom.ModuleQis Y)).app I) =
      (Hom.moduleLocalization Y).map ((moduleHomotopyAdjunction f).unit.app I) ≫
        ((modulePushforwardToDerived f).totalRightDerivedUnit
          (Hom.moduleLocalization X) (Hom.ModuleQis X)).app
            (f.modulePullbackHomotopy.obj I) :=
  (moduleHomotopyAdjunction f).derivedη_fac_app (Hom.ModuleQis Y)
    ((modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y))
    ((modulePushforwardToDerived f).totalRightDerivedUnit
      (Hom.moduleLocalization X) (Hom.ModuleQis X)) I

/-- The analogous factorization fixes the actual derived counit, without
asserting its invertibility on arbitrary total-site objects. -/
theorem moduleDerivedAdjunction_counit_fac_app [HasModuleDerivedAdjunction f]
    (J : Hom.ModuleHomotopy.{w} X) :
    f.modulePullbackDerived.map
        (((modulePushforwardToDerived f).totalRightDerivedUnit
          (Hom.moduleLocalization X) (Hom.ModuleQis X)).app J) ≫
        (moduleDerivedAdjunction f).counit.app ((Hom.moduleLocalization X).obj J) =
      ((modulePullbackToDerived f).totalLeftDerivedCounit
        (Hom.moduleLocalization Y) (Hom.ModuleQis Y)).app
          ((modulePushforwardHomotopy f).obj J) ≫
        (Hom.moduleLocalization X).map ((moduleHomotopyAdjunction f).counit.app J) :=
  (moduleHomotopyAdjunction f).derivedε_fac_app (Hom.ModuleQis X)
    ((modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y))
    ((modulePushforwardToDerived f).totalRightDerivedUnit
      (Hom.moduleLocalization X) (Hom.ModuleQis X)) J

set_option backward.isDefEq.respectTransparency false in
/-- After a specified replacement of the pullback, the derived unit is the
localized module unit followed by pushforward of that replacement. -/
theorem moduleDerivedAdjunction_unit_resolution_fac_app [HasModuleDerivedAdjunction f]
    (I : Hom.ModuleHomotopy.{w} Y) (J : Hom.ModuleHomotopy.{w} X)
    (r : f.modulePullbackHomotopy.obj I ⟶ J) :
    (moduleDerivedAdjunction f).unit.app ((Hom.moduleLocalization Y).obj I) ≫
        f.modulePushforwardDerived.map
          (((modulePullbackToDerived f).totalLeftDerivedCounit
            (Hom.moduleLocalization Y) (Hom.ModuleQis Y)).app I) ≫
        f.modulePushforwardDerived.map ((Hom.moduleLocalization X).map r) =
      (Hom.moduleLocalization Y).map
          ((moduleHomotopyAdjunction f).unit.app I ≫
            (modulePushforwardHomotopy f).map r) ≫
        ((modulePushforwardToDerived f).totalRightDerivedUnit
          (Hom.moduleLocalization X) (Hom.ModuleQis X)).app J := by
  rw [← Category.assoc, moduleDerivedAdjunction_unit_fac_app, Category.assoc]
  simpa only [Functor.comp_map, Functor.map_comp, Category.assoc] using
    congrArg (fun a ↦ (Hom.moduleLocalization Y).map
      ((moduleHomotopyAdjunction f).unit.app I) ≫ a)
      (((modulePushforwardToDerived f).totalRightDerivedUnit
        (Hom.moduleLocalization X) (Hom.ModuleQis X)).naturality r).symm

omit [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
    [HasModulePullbackDerived f] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual total-right-derived structure map is invertible at the homotopy
class of a K-injective complex. -/
theorem modulePushforwardDerivedUnit_isIso_of_isKInjective
    [IsGrothendieckAbelian.{wG} (ModuleCat.{w} X)]
    (J : CochainComplex (ModuleCat.{w} X) ℤ) [J.IsKInjective] :
    IsIso (((modulePushforwardToDerived f).totalRightDerivedUnit
      (Hom.moduleLocalization X) (Hom.ModuleQis X)).app
        ((HomotopyCategory.quotient _ (up ℤ)).obj J)) := by
  letI := modulePushforward_additive f
  letI := Hom.moduleCat_hasDerivedCategory X
  letI := Hom.moduleCat_hasDerivedCategory Y
  let F := f.modulePushforward
  let q := HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ)
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{wG} (ModuleCat.{w} X)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{wG} (ModuleCat.{w} X)
  letI : (R.obj J).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ _
  let j : J ⟶ R.obj J := η.app J
  obtain ⟨eJ, heJ⟩ := (CochainComplex.IsKInjective.quasiIso_iff j).mp
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ J)
  letI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map (η.app J)) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv eJ, congrArg (F.mapHomologicalComplex _).map heJ⟩
  letI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map (η.app J)) :=
    inferInstanceAs (IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (up ℤ)).map (η.app J))))
  haveI : IsIso ((Functor.KInjectiveModel.unit F).app J) := by
    change IsIso (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map (η.app J) ≫
      (Functor.KInjectiveModel.fac F).inv.app J)
    infer_instance
  let α := Functor.KInjectiveModel.Homotopy.unit F
  haveI : IsIso (α.app (q.obj J)) := by
    change IsIso ((Functor.KInjectiveModel.Homotopy.unitOnCochains F).app J)
    dsimp only [Functor.KInjectiveModel.Homotopy.unitOnCochains,
      NatTrans.comp_app, Functor.associator_hom_app]
    infer_instance
  let β := (modulePushforwardToDerived f).totalRightDerivedUnit
    (Hom.moduleLocalization X) (Hom.ModuleQis X)
  let e := Functor.rightDerivedUnique (RF := Functor.KInjectiveModel.derived F)
    (RF' := f.modulePushforwardDerived) (α := α) (α'₂ := β) (W := Hom.ModuleQis X)
  have h := NatTrans.congr_app (Functor.rightDerivedNatTrans_fac
    (Functor.KInjectiveModel.derived F) f.modulePushforwardDerived α β
    (Hom.ModuleQis X) (𝟙 _)) (q.obj J)
  have he : α.app (q.obj J) ≫ e.hom.app ((Hom.moduleLocalization X).obj (q.obj J)) =
      β.app (q.obj J) := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      NatTrans.id_app, Category.id_comp] using h
  rw [← he]
  infer_instance

end RingedSite.ToposHom


namespace RingedSite.ToposHom.DerivedAdjunctionExistence

open CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uB vB uC vC uD vD uH vH uE vE

/-- An augmented replacement retains its specified universal maps after postcomposition. -/
private theorem deformation_postcompose
    {B : Type uB} {C : Type uC} {D : Type uD} {H : Type uH} {E : Type uE}
    [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
    [Category.{vH} H] [Category.{vE} E]
    (q : B ⥤ C) (V : MorphismProperty B) [q.IsLocalization V]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (U : MorphismProperty B) [(q ⋙ L).IsLocalization U]
    (R : B ⥤ B) (η : R ⟶ 𝟭 B) (hη : ∀ A, U (η.app A))
    (F : C ⥤ H) (T : D ⥤ H) (e : (q ⋙ L) ⋙ T ≅ R ⋙ (q ⋙ F))
    (hAug : ∀ A, IsIso ((q ⋙ F).map (η.app (R.obj A))))
    (G : H ⥤ E) :
    let M := Functor.LeftDerived.Deformation.modelOnLocalizedSource
      q V L W U R η hη F T e hAug
    (M.functor ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator L M.functor G).inv ≫ Functor.whiskerRight M.counit G) W := by
  let M := Functor.LeftDerived.Deformation.modelOnLocalizedSource
    q V L W U R η hη F T e hAug
  let ε := (Functor.associator L T G).inv ≫ Functor.whiskerRight M.counit G
  let e' : (q ⋙ L) ⋙ (T ⋙ G) ≅ R ⋙ ((q ⋙ F) ⋙ G) :=
    (Functor.associator (q ⋙ L) T G).symm ≪≫
      Functor.isoWhiskerRight e G ≪≫ Functor.associator R (q ⋙ F) G
  have h₀ : (Functor.associator q L T).hom ≫ Functor.whiskerLeft q M.counit =
      Functor.LeftDerived.Deformation.counit (q ⋙ L) R η (q ⋙ F) T e := by
    ext A
    simp [M, Functor.LeftDerived.Deformation.modelOnLocalizedSource,
      Localization.liftNatTrans_app]
  have hε : (Functor.associator q L (T ⋙ G)).hom ≫ Functor.whiskerLeft q ε =
      Functor.LeftDerived.Deformation.counit (q ⋙ L) R η
        ((q ⋙ F) ⋙ G) (T ⋙ G) e' := by
    ext A
    have hA := NatTrans.congr_app h₀ A
    have h₁ : M.counit.app (q.obj A) =
        e.hom.app A ≫ (q ⋙ F).map (η.app A) := by
      change 𝟙 _ ≫ M.counit.app (q.obj A) =
        e.hom.app A ≫ (q ⋙ F).map (η.app A) ≫ 𝟙 _ at hA
      exact (Category.id_comp _).symm.trans (hA.trans
        (congrArg (fun a ↦ e.hom.app A ≫ a) (Category.comp_id _)))
    change 𝟙 _ ≫ (𝟙 _ ≫ G.map (M.counit.app (q.obj A))) =
      (𝟙 _ ≫ G.map (e.hom.app A) ≫ 𝟙 _) ≫
        G.map ((q ⋙ F).map (η.app A)) ≫ 𝟙 _
    calc
      _ = G.map (M.counit.app (q.obj A)) :=
        (Category.id_comp _).trans (Category.id_comp _)
      _ = G.map (e.hom.app A) ≫ G.map ((q ⋙ F).map (η.app A)) :=
        (congrArg (fun a ↦ G.map a) h₁).trans (G.map_comp _ _)
      _ = _ := by simp only [Category.id_comp, Category.comp_id]
  have hAug' (A : B) : IsIso (((q ⋙ F) ⋙ G).map (η.app (R.obj A))) := by
    letI := hAug A
    exact Functor.map_isIso G _
  let w := Functor.LeftDerived.Deformation.terminalWitness (q ⋙ L) U
    R η hη ((q ⋙ F) ⋙ G) (T ⋙ G) e' hAug'
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q V
    L (F ⋙ G) (T ⋙ G) ε (hε.symm ▸ w)⟩⟩⟩

universe u v h vH'

section PullbackModel

variable {X Y : RingedSite.{u, v, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable (f : ToposHom X Y)
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]

/-- The cell model's augmentation supplies the postcomposed left-derived law. -/
private theorem pullbackModel_postcompose {H : Type h} [Category.{vH'} H]
    (G : Hom.ModuleDerived.{w} X ⥤ H) :
    ((DerivedPullbackCellModel.pullbackModel f).functor ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator (Hom.moduleLocalization Y)
        (DerivedPullbackCellModel.pullbackModel f).functor G).inv ≫
          Functor.whiskerRight (DerivedPullbackCellModel.pullbackModel f).counit G)
      (Hom.ModuleQis Y) := by
  letI : (HomotopyCategory.quotient (ModuleCat.{w} Y) (up ℤ) ⋙
      Hom.moduleLocalization Y).IsLocalization
      (HomologicalComplex.quasiIso (ModuleCat.{w} Y) (up ℤ)) :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso _).symm
  unfold DerivedPullbackCellModel.pullbackModel
  apply deformation_postcompose

/-- The canonical total left-derived functor inherits the cell model's absolute law. -/
private theorem pullback_postcompose {H : Type h} [Category.{vH'} H]
    [HasModulePullbackDerived f] (G : Hom.ModuleDerived.{w} X ⥤ H) :
    (f.modulePullbackDerived ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator (Hom.moduleLocalization Y) f.modulePullbackDerived G).inv ≫
        Functor.whiskerRight ((modulePullbackToDerived f).totalLeftDerivedCounit
          (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) G) (Hom.ModuleQis Y) := by
  let M := DerivedPullbackCellModel.pullbackModel f
  letI := M.isLeftDerived
  let e := Functor.leftDerivedUnique (LF := M.functor)
    (LF' := f.modulePullbackDerived) (α := M.counit)
    (α'₂ := (modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) (W := Hom.ModuleQis Y)
  apply (Functor.isLeftDerivedFunctor_iff_of_iso (LF := M.functor ⋙ G)
    (LF' := f.modulePullbackDerived ⋙ G) (W := Hom.ModuleQis Y)
    (e := Functor.isoWhiskerRight e G)
    (α := (Functor.associator _ _ G).inv ≫ Functor.whiskerRight M.counit G)
    (α' := (Functor.associator _ _ G).inv ≫ Functor.whiskerRight
      ((modulePullbackToDerived f).totalLeftDerivedCounit
        (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) G)
    ?_).mp (pullbackModel_postcompose f G)
  ext K
  have h := NatTrans.congr_app (Functor.leftDerivedNatTrans_fac M.functor
    f.modulePullbackDerived M.counit
    ((modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y))
    (Hom.ModuleQis Y) (𝟙 _)) K
  change G.map (e.hom.app ((Hom.moduleLocalization Y).obj K)) ≫
    (𝟙 _ ≫ G.map _) = 𝟙 _ ≫ G.map _
  rw [Category.id_comp, Category.id_comp, ← G.map_comp]
  exact congrArg (fun a ↦ G.map a) (h.trans (Category.comp_id _))

end PullbackModel

section DualWitness

universe c₁ c₂ c₃ v₁ v₂ v₃

/-- Opposite universal extension maps give the dual universal maps with their original components. -/
private def dualWitness {C : Type c₁} {D : Type c₂} {H : Type c₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
    (L : C ⥤ D) (F : C ⥤ H) (T : D ⥤ H) (c : (L ⋙ T).op ⟶ F.op)
    (w : (Functor.RightExtension.mk (L := L.op) (F := F.op) T.op c).IsUniversal) :
    (Functor.LeftExtension.mk T c.removeOp).IsUniversal := by
  let lift (E : Functor.LeftExtension L F) : T ⟶ E.right :=
    (w.lift (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).removeOp
  have fac (E : Functor.LeftExtension L F) :
      c.removeOp ≫ Functor.whiskerLeft L (lift E) = E.hom := by
    ext A
    exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop)
      (w.fac (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom)))
  refine IsInitial.ofUniqueHom (fun E ↦ StructuredArrow.homMk (lift E) (fac E)) ?_
  intro E m
  apply StructuredArrow.hom_ext
  have hm : Functor.whiskerLeft L.op (NatTrans.op m.right) ≫ c = (NatTrans.op E.hom) := by
    ext A
    exact congrArg (fun t ↦ (t.app A.unop).op) (StructuredArrow.w m)
  have h := w.hom_ext (hm.trans (w.fac
    (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).symm)
  ext A
  exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop) h

end DualWitness

section RightModel

universe wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The K-injective deformation supplies actual initial extension maps after postcomposition. -/
private theorem rightModel_postcompose {H : Type h} [Category.{vH} H]
    (G : DerivedCategory D ⥤ H) :
    (Functor.KInjectiveModel.derived F ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (Functor.KInjectiveModel.Homotopy.unit F) G ≫
        (Functor.associator DerivedCategory.Qh (Functor.KInjectiveModel.derived F) G).hom)
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := C)
  let U := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{wG} C
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{wG} C
  let T := Functor.KInjectiveModel.derived F
  let FH := Functor.Homotopy.toDerived F
  let α := Functor.whiskerRight (Functor.KInjectiveModel.Homotopy.unit F) G ≫
    (Functor.associator L T G).hom
  let e₀ : (q ⋙ L) ⋙ T ≅ R ⋙ (q ⋙ FH) :=
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso C) T ≪≫
      Functor.KInjectiveModel.fac F ≪≫
      Functor.isoWhiskerLeft R (Functor.Homotopy.cochainIso F).symm
  let e : (q ⋙ L) ⋙ (T ⋙ G) ≅ R ⋙ ((q ⋙ FH) ⋙ G) :=
    (Functor.associator (q ⋙ L) T G).symm ≪≫
      Functor.isoWhiskerRight e₀ G ≪≫ Functor.associator R (q ⋙ FH) G
  -- Local instance justification (defeq pin): opposite deformation uses precisely the original standard composite localization on cochain complexes.
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso C).symm
  have hη (A : (CochainComplex C ℤ)ᵒᵖ) : U.op ((NatTrans.op η).app A) :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso C A.unop
  have hAug (A : (CochainComplex C ℤ)ᵒᵖ) :
      IsIso ((((q ⋙ FH) ⋙ G).op).map ((NatTrans.op η).app (R.op.obj A))) := by
    -- Local instance justification (proof-local temporary data): both endpoints of this augmentation are the specified K-injective replacements.
    letI : (R.obj A.unop).IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective C A.unop
    -- Local instance justification (proof-local temporary data): the second endpoint is the replacement of the first specified K-injective model.
    letI : (R.obj (R.obj A.unop)).IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective C
        (R.obj A.unop)
    let φ : R.obj A.unop ⟶ R.obj (R.obj A.unop) := η.app (R.obj A.unop)
    have ht := (CochainComplex.IsKInjective.quasiIso_iff φ).mp
        (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso C
          (R.obj A.unop))
    have hi := HomotopyCategory.quotient_inverts_homotopyEquivalences
      C (ComplexShape.up ℤ) _ ht
    -- Local instance justification (proof-local temporary data): map this actual homotopy equivalence through the displayed functors and then take its opposite.
    letI := hi
    change IsIso ((G.map (FH.map (q.map (η.app (R.obj A.unop))))).op)
    infer_instance
  have hα : (Functor.associator q.op L.op (T ⋙ G).op).hom ≫
      Functor.whiskerLeft q.op (NatTrans.op α) =
      Functor.LeftDerived.Deformation.counit (q ⋙ L).op R.op (NatTrans.op η)
        ((q ⋙ FH) ⋙ G).op (T ⋙ G).op (NatIso.op e.symm) := by
    ext A
    apply Quiver.Hom.unop_inj
    change (G.map ((Functor.KInjectiveModel.Homotopy.unit F).app (q.obj A.unop)) ≫
        𝟙 _) ≫ 𝟙 _ =
      (𝟙 _ ≫ G.map ((q ⋙ FH).map (η.app A.unop))) ≫ e.inv.app A.unop
    simp only [e, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Category.id_comp, Category.comp_id]
    rw [← G.map_comp]
    apply congrArg (fun a ↦ G.map a)
    change (Functor.KInjectiveModel.Homotopy.unitOnCochains F).app A.unop = _
    change (Functor.Homotopy.cochainIso F).hom.app A.unop ≫
        (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map (η.app A.unop) ≫
          (Functor.KInjectiveModel.fac F).inv.app A.unop) ≫
        T.map ((DerivedCategory.quotientCompQhIso C).inv.app A.unop) ≫ 𝟙 _ =
      (q ⋙ FH).map (η.app A.unop) ≫
        ((Functor.Homotopy.cochainIso F).hom.app (R.obj A.unop) ≫
          (Functor.KInjectiveModel.fac F).inv.app A.unop) ≫
        T.map ((DerivedCategory.quotientCompQhIso C).inv.app A.unop)
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    exact ((Functor.Homotopy.cochainIso F).hom.naturality_assoc
      (η.app A.unop) ((Functor.KInjectiveModel.fac F).inv.app A.unop ≫
        T.map ((DerivedCategory.quotientCompQhIso C).inv.app A.unop))).symm
  let w := Functor.LeftDerived.Deformation.terminalWitness (q ⋙ L).op U.op
    R.op (NatTrans.op η) hη ((q ⋙ FH) ⋙ G).op (T ⋙ G).op (NatIso.op e.symm) hAug
  let w' := Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q.op
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ)).op
    L.op (FH ⋙ G).op (T ⋙ G).op (NatTrans.op α) (hα.symm ▸ w)
  exact ⟨⟨⟨dualWitness L (FH ⋙ G) (T ⋙ G) (NatTrans.op α) w'⟩⟩⟩

/-- Any specified right-derived model inherits the actual postcomposed K-injective witness. -/
private theorem right_postcompose {H : Type h} [Category.{vH} H]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor β (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (G : DerivedCategory D ⥤ H) :
    (RF ⋙ G).IsRightDerivedFunctor (Functor.whiskerRight β G ≫
      (Functor.associator DerivedCategory.Qh RF G).hom)
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  let T := Functor.KInjectiveModel.derived F
  let α := Functor.KInjectiveModel.Homotopy.unit F
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let e := Functor.rightDerivedUnique (RF := T) (RF' := RF) (α := α) (α'₂ := β) (W := W)
  apply (Functor.isRightDerivedFunctor_iff_of_iso (RF := T ⋙ G) (RF' := RF ⋙ G)
    (α := Functor.whiskerRight α G ≫ (Functor.associator _ T G).hom)
    (α' := Functor.whiskerRight β G ≫ (Functor.associator _ RF G).hom)
    (W := W) (e := Functor.isoWhiskerRight e G) ?_).mp (rightModel_postcompose F G)
  ext K
  have h := NatTrans.congr_app (Functor.rightDerivedNatTrans_fac T RF α β W (𝟙 _)) K
  change (G.map (α.app K) ≫ 𝟙 _) ≫ G.map (e.hom.app (DerivedCategory.Qh.obj K)) =
    G.map (β.app K) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, ← G.map_comp]
  exact congrArg (fun a ↦ G.map a) (h.trans (Category.id_comp _))

end RightModel

section ExactPullback

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable (f : ToposHom X Y)
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [PreservesFiniteLimits f.modulePullback] [PreservesFiniteColimits f.modulePullback]

-- Both derived categories use the existing standard module localization.
attribute [local instance] Hom.moduleCat_hasDerivedCategory

/-- Exact pullback already inverts the homotopy-category quasi-isomorphisms. -/
theorem exactPullback_inverts :
    (Hom.ModuleQis Y).IsInvertedBy (modulePullbackToDerived f) := by
  letI := modulePullback_additive f
  exact Functor.RightDerived.Exact.isInvertedBy f.modulePullback

/-- The exact pullback has its localization lift as a total left-derived model. -/
theorem exactPullback_hasDerived : HasModulePullbackDerived f := by
  let h := exactPullback_inverts f
  exact Functor.HasLeftDerivedFunctor.mk'
    (LF := Localization.lift (modulePullbackToDerived f) h (Hom.moduleLocalization Y))
    (α := (Localization.fac (modulePullbackToDerived f) h (Hom.moduleLocalization Y)).hom)

/-- Exact pullback and K-injective pushforward give the absolute pair even when
the two site presentations have different object and morphism universes. -/
theorem exactPullback_hasPair
    [IsGrothendieckAbelian.{wG} (ModuleCat.{w} X)]
    [HasModulePullbackDerived f] [HasModulePushforwardDerived f] :
    HasModuleDerivedAdjunction f := by
  letI := modulePushforward_additive f
  have hα : IsIso ((modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ (exactPullback_inverts f)
  letI := hα
  have hleft : (f.modulePullbackDerived ⋙ f.modulePushforwardDerived).IsLeftDerivedFunctor
      ((Functor.associator (Hom.moduleLocalization Y) f.modulePullbackDerived
        f.modulePushforwardDerived).inv ≫ Functor.whiskerRight
          ((modulePullbackToDerived f).totalLeftDerivedCounit
            (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) f.modulePushforwardDerived)
      (Hom.ModuleQis Y) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso _)
  exact
    { toIsLeftDerivedFunctor := hleft
      toIsRightDerivedFunctor := right_postcompose f.modulePushforward
        f.modulePushforwardDerived
        ((modulePushforwardToDerived f).totalRightDerivedUnit
          (Hom.moduleLocalization X) (Hom.ModuleQis X)) f.modulePullbackDerived }

end ExactPullback


/-- Cell and K-injective replacements supply the canonical absolute-derived pair.
The sites may have arbitrary object and morphism universes bounded by the coefficient universe.
Only the source module category needs the Grothendieck hypothesis. -/
theorem hasPair {X Y : RingedSite.{u, v, w}}
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max u v, w}] (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
    [IsGrothendieckAbelian.{wG} (ModuleCat.{w} X)]
    [HasModulePullbackDerived f] [HasModulePushforwardDerived f] :
    HasModuleDerivedAdjunction f := by
  letI := modulePushforward_additive f
  exact
    { toIsLeftDerivedFunctor := pullback_postcompose f f.modulePushforwardDerived
      toIsRightDerivedFunctor := right_postcompose f.modulePushforward
        f.modulePushforwardDerived
        ((modulePushforwardToDerived f).totalRightDerivedUnit
          (Hom.moduleLocalization X) (Hom.ModuleQis X)) f.modulePullbackDerived }

end

end RingedSite.ToposHom.DerivedAdjunctionExistence

namespace RingedSite.ToposHom

/-- The canonical derived module adjunction is available for equally presented ringed sites
with a Grothendieck source module category. This supplies a property of the existing models. -/
theorem hasModuleDerivedAdjunction_of_isGrothendieckAbelian
    {X Y : RingedSite.{uX, vX, w}}
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
    [IsGrothendieckAbelian.{wG} (ModuleCat.{w} X)]
    [HasModulePullbackDerived f] [HasModulePushforwardDerived f] :
    HasModuleDerivedAdjunction f :=
  DerivedAdjunctionExistence.hasPair f

section UnitResolution

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : ToposHom X Y)
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [HasModulePullbackDerived f] [HasModulePushforwardDerived f]

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness makes the left-derived structure map invertible. Thus a
quasi-isomorphism into a right-acyclic replacement proves invertibility of the
actual derived unit, rather than just of the underived module unit. -/
theorem moduleDerivedAdjunction_unit_isIso_of_resolution [HasModuleDerivedAdjunction f]
    [PreservesFiniteLimits f.modulePullback] [PreservesFiniteColimits f.modulePullback]
    (I : Hom.ModuleHomotopy.{w} Y) (J : Hom.ModuleHomotopy.{w} X)
    (r : f.modulePullbackHomotopy.obj I ⟶ J) (hr : Hom.ModuleQis X r)
    (hc : Hom.ModuleQis Y
      ((moduleHomotopyAdjunction f).unit.app I ≫
        (modulePushforwardHomotopy f).map r))
    (hJ : IsIso (((modulePushforwardToDerived f).totalRightDerivedUnit
      (Hom.moduleLocalization X) (Hom.ModuleQis X)).app J)) :
    IsIso ((moduleDerivedAdjunction f).unit.app ((Hom.moduleLocalization Y).obj I)) := by
  letI := hJ
  letI : IsIso ((modulePullbackToDerived f).totalLeftDerivedCounit
      (Hom.moduleLocalization Y) (Hom.ModuleQis Y)) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
      (DerivedAdjunctionExistence.exactPullback_inverts f)
  letI := Localization.inverts (Hom.moduleLocalization X) (Hom.ModuleQis X) r hr
  letI := Localization.inverts (Hom.moduleLocalization Y) (Hom.ModuleQis Y) _ hc
  have h := moduleDerivedAdjunction_unit_resolution_fac_app f I J r
  haveI : IsIso
      ((moduleDerivedAdjunction f).unit.app ((Hom.moduleLocalization Y).obj I) ≫
        (f.modulePushforwardDerived.map
          (((modulePullbackToDerived f).totalLeftDerivedCounit
            (Hom.moduleLocalization Y) (Hom.ModuleQis Y)).app I) ≫
          f.modulePushforwardDerived.map ((Hom.moduleLocalization X).map r))) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right
    ((moduleDerivedAdjunction f).unit.app ((Hom.moduleLocalization Y).obj I))
    (f.modulePushforwardDerived.map
      (((modulePullbackToDerived f).totalLeftDerivedCounit
        (Hom.moduleLocalization Y) (Hom.ModuleQis Y)).app I) ≫
      f.modulePushforwardDerived.map ((Hom.moduleLocalization X).map r))

end UnitResolution

end RingedSite.ToposHom



namespace RingedSite.ToposHom.NativeDerived

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : ToposHom X Y)
variable [Abelian (ModuleCat.{w} X)] [Abelian (ModuleCat.{w} Y)]
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [HasPullback f] [HasPushforward f]

/-- The absolute-derived pair condition for the native module adjunction. -/
abbrev HasAdjunction : Prop :=
  @CategoryTheory.Adjunction.TotalDerived.HasPair _ _ _ _ _ _ _ _
    f.modulePullbackHomotopy
    (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
      (modulePushforward_additive f) (up ℤ))
    (RingedSite.NativeDerived.quasiIso.{w} Y) (RingedSite.NativeDerived.quasiIso.{w} X)
    (RingedSite.NativeDerived.localization.{w} Y) (RingedSite.NativeDerived.localization.{w} X)
    (RingedSite.NativeDerived.localizationIsLocalization.{w} Y)
    (RingedSite.NativeDerived.localizationIsLocalization.{w} X) inferInstance inferInstance

/-- The adjunction between native unbounded derived inverse and direct image. -/
noncomputable def adjunction [HasAdjunction f] : pullback f ⊣ pushforward f :=
  @CategoryTheory.Adjunction.TotalDerived.HasPair.derived _ _ _ _ _ _ _ _
    f.modulePullbackHomotopy
    (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
      (modulePushforward_additive f) (up ℤ))
    (@Adjunction.mapHomotopyCategoryAdjunction _ _ _ _ _ _ _ _
      (modulePullback_additive f) (modulePushforward_additive f) f.moduleAdjunction)
    (RingedSite.NativeDerived.quasiIso.{w} Y) (RingedSite.NativeDerived.quasiIso.{w} X)
    (RingedSite.NativeDerived.localization.{w} Y) (RingedSite.NativeDerived.localization.{w} X)
    (RingedSite.NativeDerived.localizationIsLocalization.{w} Y)
    (RingedSite.NativeDerived.localizationIsLocalization.{w} X) inferInstance inferInstance inferInstance

end RingedSite.ToposHom.NativeDerived
