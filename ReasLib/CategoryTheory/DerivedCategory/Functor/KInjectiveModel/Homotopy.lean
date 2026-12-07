module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import Mathlib.CategoryTheory.Localization.Opposite

/-! # The K-injective universal model on the homotopy category

The unit descends the specified cochain unit through the native homotopy quotient.
Universal maps are the same actual cochain-model extension maps, with their input
comparison transported through the native quotient factorization isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w uC vC uD vD wC wD

namespace CategoryTheory.Functor.KInjectiveModel.Homotopy

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

variable [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]

/-- The specified cochain unit expressed between functors precomposed by the homotopy quotient. -/
def unitOnCochains :
    HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ Functor.Homotopy.toDerived F ⟶
      HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⋙ derived F :=
  (Functor.Homotopy.cochainIso F).hom ≫ KInjectiveModel.unit F ≫
    (isoWhiskerRight (DerivedCategory.quotientCompQhIso C) (derived F)).inv ≫
    (Functor.associator _ _ _).hom

/-- Native quotient descent preserves the actual augmentation components of the cochain unit. -/
def unit : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ derived F :=
  CategoryTheory.Quotient.natTransLift _ (unitOnCochains F)

/-- On a cochain representative, the descended unit has exactly the supplied component. -/
@[simp]
theorem unit_app_quotient (A : CochainComplex C ℤ) :
    (unit F).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A) =
      (unitOnCochains F).app A := rfl

/-- A homotopy-source extension supplies a cochain-source extension through native comparisons. -/
def extensionOnCochains
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G) :
    ordinaryCochain F ⟶ DerivedCategory.Q ⋙ G :=
  (Functor.Homotopy.cochainIso F).inv ≫
    whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    (isoWhiskerRight (DerivedCategory.quotientCompQhIso C) G).hom

/-- The universal map is the actual cochain-model descent for the transported comparison. -/
def extensionDesc
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G) : derived F ⟶ G :=
  KInjectiveModel.extensionDesc F G (extensionOnCochains F G β)

/-- The descended unit satisfies the universal comparison equation. -/
theorem extensionDesc_fac
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G) :
    unit F ≫ whiskerLeft DerivedCategory.Qh (extensionDesc F G β) = β := by
  apply CategoryTheory.Quotient.natTrans_ext
  ext A
  let δ := KInjectiveModel.extensionDesc F G (extensionOnCochains F G β)
  have h := NatTrans.congr_app
    (KInjectiveModel.extensionDesc_fac F G (extensionOnCochains F G β)) A
  simp only [extensionOnCochains, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, isoWhiskerRight_hom, Functor.whiskerRight_app,
    Category.comp_id, Category.id_comp, Category.assoc] at h
  change (KInjectiveModel.unit F).app A ≫ δ.app (DerivedCategory.Q.obj A) =
    (Functor.Homotopy.cochainIso F).inv.app A ≫
      β.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A) ≫
      G.map ((DerivedCategory.quotientCompQhIso C).hom.app A) at h
  change (unitOnCochains F).app A ≫
    δ.app (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A)) =
      β.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj A)
  simp only [unitOnCochains, NatTrans.comp_app, isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id, Category.id_comp, Category.assoc]
  erw [δ.naturality ((DerivedCategory.quotientCompQhIso C).inv.app A)]
  rw [← Category.assoc ((KInjectiveModel.unit F).app A), h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← G.map_comp,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]
  erw [G.map_id]
  exact Category.comp_id _

/-- The initial-extension arrow stores the same actual universal map. -/
def initialExtensionDesc
    (E : Functor.LeftExtension (DerivedCategory.Qh (C := C)) (Functor.Homotopy.toDerived F)) :
    Functor.LeftExtension.mk (derived F) (unit F) ⟶ E :=
  StructuredArrow.homMk (extensionDesc F E.right E.hom)
    (extensionDesc_fac F E.right E.hom)

/-- Transport of the homotopy unit and a derived morphism recovers the cochain unit
and the same morphism. -/
theorem extensionOnCochains_unit
    (G : DerivedCategory C ⥤ DerivedCategory D) (γ : derived F ⟶ G) :
    extensionOnCochains F G (unit F ≫ whiskerLeft DerivedCategory.Qh γ) =
      KInjectiveModel.unit F ≫ whiskerLeft DerivedCategory.Q γ := by
  ext A
  simp only [extensionOnCochains, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, isoWhiskerRight_hom, Functor.whiskerRight_app,
    unit_app_quotient, Category.comp_id, Category.id_comp, Category.assoc]
  simp only [unitOnCochains, NatTrans.comp_app, Functor.associator_hom_app,
    isoWhiskerRight_inv, Functor.whiskerRight_app,
    Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% γ.naturality ((DerivedCategory.quotientCompQhIso C).inv.app A)]
  simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id_app,
    Functor.map_id, Category.comp_id]

/-- The comparison with the descended augmentation determines the universal arrow. -/
theorem initialExtensionDesc_unique
    (E : Functor.LeftExtension (DerivedCategory.Qh (C := C)) (Functor.Homotopy.toDerived F))
    (m : Functor.LeftExtension.mk (derived F) (unit F) ⟶ E) :
    m = initialExtensionDesc F E := by
  let E' := Functor.LeftExtension.mk E.right (extensionOnCochains F E.right E.hom)
  have hm : KInjectiveModel.unit F ≫ whiskerLeft DerivedCategory.Q m.right =
      extensionOnCochains F E.right E.hom := by
    rw [← extensionOnCochains_unit]
    exact congrArg (extensionOnCochains F E.right) (StructuredArrow.w m)
  let m' : Functor.LeftExtension.mk (derived F) (KInjectiveModel.unit F) ⟶ E' :=
    StructuredArrow.homMk m.right hm
  apply StructuredArrow.hom_ext
  have h := congrArg (fun f : Functor.LeftExtension.mk (derived F)
      (KInjectiveModel.unit F) ⟶ E' => f.right)
    (KInjectiveModel.initialExtensionDesc_unique F E' m')
  exact h

/-- The actual homotopy-source universal witness. -/
def initialWitness :
    (Functor.LeftExtension.mk (derived F) (unit F)).IsUniversal :=
  IsInitial.ofUniqueHom (initialExtensionDesc F) (initialExtensionDesc_unique F)

/-- The existing model functor, equipped with the descended unit, is right derived. -/
instance isRightDerived :
    (derived F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) where
  isLeftKanExtension := { nonempty_isUniversal := ⟨initialWitness F⟩ }

/-- Native existence stores the constructed homotopy-source universal witness. -/
instance hasRightDerived :
    (Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  Functor.HasRightDerivedFunctor.mk' (RF := derived F) (α := unit F)

/-- Compare the specified model with any supplied homotopy-source right-derived model.
The source universal maps are the explicit augmentation maps above. -/
def isoOfModel
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (β : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G)
    [G.IsRightDerivedFunctor β (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    derived F ≅ G :=
  Functor.rightDerivedUnique (RF := derived F) (RF' := G) (α := unit F) (α'₂ := β)
    (W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

end CategoryTheory.Functor.KInjectiveModel.Homotopy


namespace CategoryTheory.Functor.KInjectiveModel.Homotopy

open CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe h uH vH wG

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
theorem postcompose {H : Type h} [Category.{vH} H]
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


end

end CategoryTheory.Functor.KInjectiveModel.Homotopy
