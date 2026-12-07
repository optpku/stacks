module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! # Left-derived functors from the specified sheaf-cell replacement

The input functor is evaluated on the existing actual cell replacement. Its quasi-isomorphism
inversion law is explicit. Every terminal-extension map uses the specified augmentation and
native localization; there is no selection of resolutions or universal witnesses.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe w uC vC uD vD wR wD

namespace CategoryTheory.Functor.CellModel

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasDerivedCategory.{wR} (SheafOfModules.{w} R)]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : SheafOfModules.{w} R ⥤ D) [F.Additive]

/-- The given functor applied degreewise, before replacing the input. -/
def ordinaryCochain : CochainComplex (SheafOfModules.{w} R) ℤ ⥤ DerivedCategory D :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The specified sheaf-cell replacement, degreewise functor, and actual localization. -/
def cochain : CochainComplex (SheafOfModules.{w} R) ℤ ⥤ DerivedCategory D :=
  SheafOfModules.CellReplacement.functor (R := R) ⋙ ordinaryCochain F

variable (hF : (HomologicalComplex.quasiIso (SheafOfModules.{w} R)
  (ComplexShape.up ℤ)).IsInvertedBy (cochain F))

/-- The actual localization of the displayed model functor. -/
def derived : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D :=
  Localization.lift (cochain F) hF (DerivedCategory.Q (C := SheafOfModules.{w} R))

/-- The native localization comparison keeps all specified cell-model maps. -/
def fac : DerivedCategory.Q ⋙ derived F hF ≅ cochain F :=
  Localization.fac (cochain F) hF (DerivedCategory.Q (C := SheafOfModules.{w} R))

/-- The left-derived counit is degreewise application to the specified augmentation. -/
def counit : DerivedCategory.Q ⋙ derived F hF ⟶ ordinaryCochain F :=
  (fac F hF).hom ≫
    Functor.whiskerRight (SheafOfModules.CellReplacement.augmentationNatTrans (R := R))
      (ordinaryCochain F) ≫ (Functor.leftUnitor (ordinaryCochain F)).hom

/-- Formal localization of the actual cell-model augmentation at the original input. -/
def inputAugmentationIso (A : CochainComplex (SheafOfModules.{w} R) ℤ) :
    DerivedCategory.Q.obj (SheafOfModules.CellReplacement.model A) ≅ DerivedCategory.Q.obj A :=
  Localization.isoOfHom (DerivedCategory.Q (C := SheafOfModules.{w} R))
    (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
    (SheafOfModules.CellReplacement.augmentation A)
    (SheafOfModules.CellReplacement.augmentation_quasiIso A)

/-- The universal lift first reverses the actual input augmentation, then evaluates the given
comparison on the displayed model and reverses the native computation isomorphism. -/
def extensionLiftOnInput
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F)
    (A : CochainComplex (SheafOfModules.{w} R) ℤ) :
    G.obj (DerivedCategory.Q.obj A) ⟶ (derived F hF).obj (DerivedCategory.Q.obj A) :=
  G.map (inputAugmentationIso A).inv ≫
    β.app (SheafOfModules.CellReplacement.model A) ≫ ((fac F hF).app A).inv

/-- The lift formula is natural in each original cochain map. -/
theorem extensionLiftOnInput_naturality
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F)
    {A B : CochainComplex (SheafOfModules.{w} R) ℤ} (a : A ⟶ B) :
    (DerivedCategory.Q ⋙ G).map a ≫ extensionLiftOnInput F hF G β B =
      extensionLiftOnInput F hF G β A ≫ (DerivedCategory.Q ⋙ derived F hF).map a := by
  let Q := DerivedCategory.Q (C := SheafOfModules.{w} R)
  have hη := congrArg Q.map (SheafOfModules.CellReplacement.modelMap_augmentation a)
  simp only [CategoryTheory.Functor.map_comp] at hη
  have hi : Q.map a ≫ (inputAugmentationIso B).inv =
      (inputAugmentationIso A).inv ≫
        Q.map (SheafOfModules.CellReplacement.modelMap a) := by
    apply (cancel_mono (inputAugmentationIso B).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change Q.map a = (inputAugmentationIso A).inv ≫
      Q.map (SheafOfModules.CellReplacement.modelMap a) ≫
        Q.map (SheafOfModules.CellReplacement.augmentation B)
    rw [hη]
    exact ((inputAugmentationIso A).inv_hom_id_assoc (Q.map a)).symm
  have hG := congrArg G.map hi
  simp only [CategoryTheory.Functor.map_comp] at hG
  dsimp only [extensionLiftOnInput, Functor.comp_map]
  rw [reassoc_of% hG, reassoc_of% (β.naturality (SheafOfModules.CellReplacement.modelMap a))]
  simpa only [Category.assoc, cochain, SheafOfModules.CellReplacement.functor,
    Functor.comp_obj, Functor.comp_map, Iso.app_inv] using congrArg (fun t => G.map (inputAugmentationIso A).inv ≫
    β.app (SheafOfModules.CellReplacement.model A) ≫ t) ((fac F hF).inv.naturality a)

/-- The actual natural transformation before localization descent. -/
def extensionLiftOnCochains
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F) :
    DerivedCategory.Q ⋙ G ⟶ DerivedCategory.Q ⋙ derived F hF where
  app A := extensionLiftOnInput F hF G β A
  naturality := fun _ _ a ↦ extensionLiftOnInput_naturality F hF G β a

/-- Native localization descends the displayed lift maps. -/
def extensionLift
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F) : G ⟶ derived F hF :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ G) G := ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ derived F hF) (derived F hF) := ⟨Iso.refl _⟩
  Localization.liftNatTrans (DerivedCategory.Q (C := SheafOfModules.{w} R))
    (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ G) (DerivedCategory.Q ⋙ derived F hF)
    G (derived F hF) (extensionLiftOnCochains F hF G β)

/-- The specified lift satisfies its comparison equation. -/
theorem extensionLift_fac
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F) :
    Functor.whiskerLeft DerivedCategory.Q (extensionLift F hF G β) ≫ counit F hF = β := by
  ext A
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, extensionLift,
    Localization.liftNatTrans_app]
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
  change extensionLiftOnInput F hF G β A ≫
    ((fac F hF).hom.app A ≫ (ordinaryCochain F).map
      (SheafOfModules.CellReplacement.augmentation A) ≫ 𝟙 _) = β.app A
  dsimp only [extensionLiftOnInput]
  simp only [Category.comp_id, Category.assoc, Iso.app_inv]
  rw [Iso.inv_hom_id_app_assoc]
  rw [← β.naturality (SheafOfModules.CellReplacement.augmentation A)]
  rw [Functor.comp_map, ← Category.assoc, ← G.map_comp]
  change G.map ((inputAugmentationIso A).inv ≫ (inputAugmentationIso A).hom) ≫ β.app A = _
  rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A terminal-extension arrow with the actual lift as its morphism. -/
def terminalExtensionLift
    (E : Functor.RightExtension (DerivedCategory.Q (C := SheafOfModules.{w} R))
      (ordinaryCochain F)) : E ⟶ Functor.RightExtension.mk (derived F hF) (counit F hF) :=
  CostructuredArrow.homMk (extensionLift F hF E.left E.hom)
    (extensionLift_fac F hF E.left E.hom)

variable (hAug : ∀ A : CochainComplex (SheafOfModules.{w} R) ℤ,
  IsIso ((ordinaryCochain F).map
    (SheafOfModules.CellReplacement.augmentation (SheafOfModules.CellReplacement.model A))))

include hAug in
/-- Acyclicity at the actual model makes the augmentation comparison uniquely determine the lift. -/
theorem terminalExtensionLift_unique
    (E : Functor.RightExtension (DerivedCategory.Q (C := SheafOfModules.{w} R))
      (ordinaryCochain F))
    (m : E ⟶ Functor.RightExtension.mk (derived F hF) (counit F hF)) :
    m = terminalExtensionLift F hF E := by
  apply CostructuredArrow.hom_ext
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
  intro A
  let M := SheafOfModules.CellReplacement.model A
  haveI := hAug A
  haveI : IsIso ((counit F hF).app M) := by
    change IsIso ((fac F hF).hom.app M ≫ (ordinaryCochain F).map
      (SheafOfModules.CellReplacement.augmentation M) ≫ 𝟙 _)
    infer_instance
  have hm : m.left.app (DerivedCategory.Q.obj M) =
      (extensionLift F hF E.left E.hom).app (DerivedCategory.Q.obj M) := by
    apply (cancel_mono ((counit F hF).app M)).1
    exact (NatTrans.congr_app (CostructuredArrow.w m) M).trans
      (NatTrans.congr_app (extensionLift_fac F hF E.left E.hom) M).symm
  haveI : IsIso (DerivedCategory.Q.map (SheafOfModules.CellReplacement.augmentation A)) := by
    change IsIso (inputAugmentationIso A).hom
    infer_instance
  change m.left.app (DerivedCategory.Q.obj A) =
    (extensionLift F hF E.left E.hom).app (DerivedCategory.Q.obj A)
  apply (cancel_epi (E.left.map
    (DerivedCategory.Q.map (SheafOfModules.CellReplacement.augmentation A)))).1
  rw [m.left.naturality, (extensionLift F hF E.left E.hom).naturality, hm]
  rfl

/-- The universal witness stores actual terminal maps before their Prop laws. -/
def terminalWitness :
    (Functor.RightExtension.mk (derived F hF) (counit F hF)).IsUniversal :=
  IsTerminal.ofUniqueHom (terminalExtensionLift F hF) (terminalExtensionLift_unique F hF hAug)

include hF hAug in
/-- The constructed cochain localization is left derived with its actual counit. -/
theorem isLeftDerived :
    (derived F hF).IsLeftDerivedFunctor (counit F hF)
      (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) where
  isRightKanExtension := { nonempty_isUniversal := ⟨terminalWitness F hF hAug⟩ }

include hF hAug in
/-- The cochain existence certificate records this actual terminal witness. -/
theorem hasLeftDerived :
    (ordinaryCochain F).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) :=
  by
    letI := isLeftDerived F hF hAug
    exact Functor.HasLeftDerivedFunctor.mk' (LF := derived F hF) (α := counit F hF)

/-- The homotopy counit component uses the same cell augmentation and native quotient map. -/
def homotopyCounitComponent (K : HomotopyCategory (SheafOfModules.{w} R) (ComplexShape.up ℤ)) :
    (derived F hF).obj (DerivedCategory.Qh.obj K) ⟶ (Functor.Homotopy.toDerived F).obj K :=
  (derived F hF).map ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.app K.as) ≫
    (counit F hF).app K.as ≫ (Functor.Homotopy.cochainIso F).inv.app K.as

/-- The component formula respects chain homotopy. -/
theorem homotopyCounitComponent_naturality
    {A B : HomotopyCategory (SheafOfModules.{w} R) (ComplexShape.up ℤ)} (a : A ⟶ B) :
    (DerivedCategory.Qh ⋙ derived F hF).map a ≫ homotopyCounitComponent F hF B =
      homotopyCounitComponent F hF A ≫ (Functor.Homotopy.toDerived F).map a := by
  have he := congrArg (derived F hF).map
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.naturality a.out)
  simp only [CategoryTheory.Functor.map_comp, Functor.comp_map] at he
  dsimp only [homotopyCounitComponent, Functor.comp_map]
  rw [← HomotopyCategory.quotient_map_out a]
  rw [reassoc_of% he, reassoc_of% ((counit F hF).naturality a.out)]
  simpa only [ordinaryCochain, Category.assoc, Functor.comp_obj, Functor.comp_map] using congrArg
    (fun t => (derived F hF).map
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.app A.as) ≫
        (counit F hF).app A.as ≫ t) ((Functor.Homotopy.cochainIso F).inv.naturality a.out)

/-- The homotopy counit retains the actual cochain augmentation maps. -/
def homotopyCounit :
    DerivedCategory.Qh ⋙ derived F hF ⟶ Functor.Homotopy.toDerived F where
  app K := homotopyCounitComponent F hF K
  naturality := fun _ _ a ↦ homotopyCounitComponent_naturality F hF a

set_option backward.isDefEq.respectTransparency false in
/-- On quotient objects the homotopy counit is the specified cochain counit. -/
theorem homotopyCounit_app_quotient
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) :
    (homotopyCounit F hF).app ((HomotopyCategory.quotient _ _).obj K) =
      (counit F hF).app K := by
  simp only [homotopyCounit, homotopyCounitComponent, DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Quotient.lift.isLift_hom,
    Functor.Homotopy.cochainIso, Functor.mapHomotopyCategoryFactors, Iso.trans_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Category.assoc, Iso.symm_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, Quotient.lift.isLift_inv,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.map_id,
    Functor.associator_hom_app, Category.comp_id, Category.id_comp]
  erw [Category.comp_id]
  erw [(derived F hF).map_id, Category.id_comp, Category.comp_id]
  rfl

/-- Any homotopy extension comparison pulls back along the actual quotient comparison. -/
def extensionCochainComparison (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F) :
    DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F :=
  (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)) G).inv ≫
    (Functor.associator (HomotopyCategory.quotient (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      DerivedCategory.Qh G).inv ≫
    Functor.whiskerLeft (HomotopyCategory.quotient (SheafOfModules.{w} R) (ComplexShape.up ℤ)) β ≫
    (Functor.Homotopy.cochainIso F).hom

/-- The actual homotopy universal lift is the specified cochain universal lift. -/
def homotopyExtensionLift (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F) : G ⟶ derived F hF :=
  extensionLift F hF G (extensionCochainComparison F G β)

/-- The constructed homotopy lift satisfies its comparison equation. -/
theorem homotopyExtensionLift_fac (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F) :
    Functor.whiskerLeft DerivedCategory.Qh (homotopyExtensionLift F hF G β) ≫
      homotopyCounit F hF = β := by
  ext K
  obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  let γ := extensionCochainComparison F G β
  let u := extensionLift F hF G γ
  have hn := u.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.app A)
  have hf := NatTrans.congr_app (extensionLift_fac F hF G γ) A
  change u.app (DerivedCategory.Q.obj A) ≫ (counit F hF).app A = γ.app A at hf
  change u.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj A)) ≫
    (derived F hF).map ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.app A) ≫
      (counit F hF).app A ≫ (Functor.Homotopy.cochainIso F).inv.app A = _
  erw [reassoc_of% hn.symm, reassoc_of% hf]
  dsimp only [γ, extensionCochainComparison, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app]
  dsimp only [Functor.whiskerRight, Functor.whiskerLeft, Functor.associator]
  simp only [Category.id_comp, Category.assoc]
  rw [← G.map_comp_assoc, Iso.hom_inv_id_app, G.map_id, Category.id_comp,
    Iso.hom_inv_id_app, Category.comp_id]
  change 𝟙 _ ≫ β.app ((HomotopyCategory.quotient _ _).obj A) =
    β.app ((HomotopyCategory.quotient _ _).obj A)
  exact Category.id_comp _

/-- The homotopy terminal arrow contains the specified cochain lift. -/
def homotopyTerminalLift
    (E : Functor.RightExtension (DerivedCategory.Qh (C := SheafOfModules.{w} R))
      (Functor.Homotopy.toDerived F)) :
    E ⟶ Functor.RightExtension.mk (derived F hF) (homotopyCounit F hF) :=
  CostructuredArrow.homMk (homotopyExtensionLift F hF E.left E.hom)
    (homotopyExtensionLift_fac F hF E.left E.hom)

include hAug in
/-- Acyclicity at the actual model uniquely determines a homotopy extension arrow. -/
theorem homotopyTerminalLift_unique
    (E : Functor.RightExtension (DerivedCategory.Qh (C := SheafOfModules.{w} R))
      (Functor.Homotopy.toDerived F))
    (m : E ⟶ Functor.RightExtension.mk (derived F hF) (homotopyCounit F hF)) :
    m = homotopyTerminalLift F hF E := by
  apply CostructuredArrow.hom_ext
  apply Localization.natTrans_ext DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
  intro K
  let M := SheafOfModules.CellReplacement.model K.as
  let q := HomotopyCategory.quotient (SheafOfModules.{w} R) (ComplexShape.up ℤ)
  haveI := hAug K.as
  haveI : IsIso ((counit F hF).app M) := by
    change IsIso ((fac F hF).hom.app M ≫ (ordinaryCochain F).map
      (SheafOfModules.CellReplacement.augmentation M) ≫ 𝟙 _)
    infer_instance
  haveI : IsIso ((homotopyCounit F hF).app (q.obj M)) := by
    change IsIso ((derived F hF).map
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).hom.app M) ≫
        (counit F hF).app M ≫ (Functor.Homotopy.cochainIso F).inv.app M)
    infer_instance
  have hm : m.left.app (DerivedCategory.Qh.obj (q.obj M)) =
      (homotopyExtensionLift F hF E.left E.hom).app (DerivedCategory.Qh.obj (q.obj M)) := by
    apply (cancel_mono ((homotopyCounit F hF).app (q.obj M))).1
    exact (NatTrans.congr_app (CostructuredArrow.w m) (q.obj M)).trans
      (NatTrans.congr_app (homotopyExtensionLift_fac F hF E.left E.hom) (q.obj M)).symm
  let a := q.map (SheafOfModules.CellReplacement.augmentation K.as)
  have ha : HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ) a :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (SheafOfModules.CellReplacement.augmentation_quasiIso K.as)
  haveI : IsIso (DerivedCategory.Qh.map a) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) a ha
  change m.left.app (DerivedCategory.Qh.obj K) =
    (homotopyExtensionLift F hF E.left E.hom).app (DerivedCategory.Qh.obj K)
  apply (cancel_epi (E.left.map (DerivedCategory.Qh.map a))).1
  change E.left.map (DerivedCategory.Qh.map a) ≫ m.left.app (DerivedCategory.Qh.obj (q.obj K.as)) =
    E.left.map (DerivedCategory.Qh.map a) ≫
      (homotopyExtensionLift F hF E.left E.hom).app (DerivedCategory.Qh.obj (q.obj K.as))
  rw [m.left.naturality (DerivedCategory.Qh.map a),
    (homotopyExtensionLift F hF E.left E.hom).naturality (DerivedCategory.Qh.map a), hm]
  rfl

/-- This actual terminal witness supplies the homotopy-derived certificate. -/
def homotopyTerminalWitness :
    (Functor.RightExtension.mk (derived F hF) (homotopyCounit F hF)).IsUniversal :=
  IsTerminal.ofUniqueHom (homotopyTerminalLift F hF) (homotopyTerminalLift_unique F hF hAug)

include hF hAug in
/-- The homotopy-derived property retains the constructed terminal witness. -/
theorem isLeftDerivedHomotopy :
    (derived F hF).IsLeftDerivedFunctor (homotopyCounit F hF)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) where
  isRightKanExtension := { nonempty_isUniversal := ⟨homotopyTerminalWitness F hF hAug⟩ }

include hF hAug in
/-- A canonical existence certificate from the actual homotopy extension data. -/
theorem hasLeftDerivedHomotopy :
    (Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) :=
  by
    letI := isLeftDerivedHomotopy F hF hAug
    exact Functor.HasLeftDerivedFunctor.mk' (LF := derived F hF) (α := homotopyCounit F hF)

/-- Native uniqueness compares the actual producer with any supplied homotopy-derived model.

The returned isomorphism is the canonical pair of left-derived lifts attached to the two
specified counits; no independent `Iso` or object is chosen. -/
def isoOfHomotopyModel (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F)
    [G.IsLeftDerivedFunctor β
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))] :
    derived F hF ≅ G :=
  by
    letI := isLeftDerivedHomotopy F hF hAug
    exact Functor.leftDerivedUnique (LF := derived F hF) (LF' := G)
      (α := homotopyCounit F hF) (α'₂ := β)
      (W := HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))

/-- Native uniqueness preserves the specified counit, in the inverse direction. -/
@[reassoc (attr := simp)]
theorem isoOfHomotopyModel_inv_homotopyCounit_app
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F)
    [G.IsLeftDerivedFunctor β
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))]
    (K : HomotopyCategory (SheafOfModules.{w} R) (ComplexShape.up ℤ)) :
    (isoOfHomotopyModel F hF hAug G β).inv.app (DerivedCategory.Qh.obj K) ≫
      (homotopyCounit F hF).app K = β.app K := by
  letI := isLeftDerivedHomotopy F hF hAug
  simpa [isoOfHomotopyModel, Functor.leftDerivedUnique, Functor.leftDerivedNatIso] using
    (Functor.leftDerivedNatTrans_app G (derived F hF) β (homotopyCounit F hF)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      (𝟙 (Functor.Homotopy.toDerived F)) K)

@[reassoc (attr := simp)]
theorem isoOfHomotopyModel_hom_homotopyCounit_app
    (G : DerivedCategory (SheafOfModules.{w} R) ⥤ DerivedCategory D)
    (β : DerivedCategory.Qh ⋙ G ⟶ Functor.Homotopy.toDerived F)
    [G.IsLeftDerivedFunctor β
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))]
    (K : HomotopyCategory (SheafOfModules.{w} R) (ComplexShape.up ℤ)) :
    (isoOfHomotopyModel F hF hAug G β).hom.app (DerivedCategory.Qh.obj K) ≫
      β.app K = (homotopyCounit F hF).app K := by
  letI := isLeftDerivedHomotopy F hF hAug
  simpa [isoOfHomotopyModel, Functor.leftDerivedUnique, Functor.leftDerivedNatIso] using
    (Functor.leftDerivedNatTrans_app (derived F hF) G (homotopyCounit F hF) β
      (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      (𝟙 (Functor.Homotopy.toDerived F)) K)

end CategoryTheory.Functor.CellModel
