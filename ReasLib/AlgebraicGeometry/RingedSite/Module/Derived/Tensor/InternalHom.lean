module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom.Bifunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Complex
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso

/-! # Derived tensor and sheaf internal Hom -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules.RingedSite SheafOfModules.RingedSite.RingedSiteDerived

noncomputable section

universe u v

namespace RingedSite.Hom.ModuleDerived.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

set_option backward.isDefEq.respectTransparency false in
/-- Actual strict sheaf-Hom precomposition is compatible with evaluation.
This is an equality of cochain maps, before passing to the derived category. -/
theorem strictInternalHom_uncurry_precomp
    {F G : CochainComplex (ringedSiteModuleCategory J O) ℤ} (f : F ⟶ G)
    (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    CochainComplex.InternalHom.uncurry ((InternalHom.strictInternalHom.map f.op).app I) =
      HomologicalComplex.tensorHom f
        (𝟙 (CochainComplex.InternalHom.obj G I)) ≫
          CochainComplex.InternalHom.uncurry (𝟙 (CochainComplex.InternalHom.obj G I)) := by
  letI tensorExists : ∀ X Y : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasTensor X Y :=
    fun _ _ _ ↦ Limits.HasColimitsOfShape.has_colimit _
  letI goodLeft : ∀ X Y Z : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasGoodTensor₁₂Tensor X Y Z :=
    fun _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  letI goodRight : ∀ X Y Z : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasGoodTensorTensor₂₃ X Y Z :=
    fun _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  letI tensorExt : ∀ X Y Z W : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasTensor₄ObjExt X Y Z W :=
    fun _ _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  letI preservesLeft : ∀ X,
      Limits.PreservesColimit (Functor.empty.{0} (ringedSiteModuleCategory J O))
        ((curriedTensor (ringedSiteModuleCategory J O)).obj X) :=
    fun _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  letI preservesRight : ∀ X,
      Limits.PreservesColimit (Functor.empty.{0} (ringedSiteModuleCategory J O))
        ((curriedTensor (ringedSiteModuleCategory J O)).flip.obj X) :=
    fun _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  letI closed := @CochainComplex.InternalHom.monoidalClosed
    (ringedSiteModuleCategory J O)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance tensorExists goodLeft goodRight tensorExt
    preservesLeft preservesRight
  have hu (X Z Y : CochainComplex (ringedSiteModuleCategory J O) ℤ)
      (g : Z ⟶ CochainComplex.InternalHom.obj X Y) :
      MonoidalClosed.uncurry g = CochainComplex.InternalHom.uncurry g := by
    change ((Adjunction.mkOfHomEquiv
      (CochainComplex.InternalHom.coreHomEquiv X)).homEquiv Z Y).symm g = _
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  change CochainComplex.InternalHom.uncurry ((MonoidalClosed.pre f).app I) = _
  rw [← hu, MonoidalClosed.uncurry_pre, ← MonoidalClosed.uncurry_id_eq_ev, hu]
  rfl

private abbrev model (K : RingedSiteDerived.max J O) :=
  SheafOfModules.CellReplacement.model
    ((DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
      RingedSiteDerived.max J O).objPreimage K)

private theorem model_flat (K : RingedSiteDerived.max J O) : (model O K).IsKFlat :=
  SheafOfModules.RingedSite.CellReplacement.model_isKFlat _

private def flatModelIso (K : RingedSiteDerived.max J O) :
    DerivedCategory.Q.obj (model O K) ≅ K :=
  -- This derived category uses the standard localization. Its inverse is the formal
  -- inverse edge of the actual augmentation; quasi-isomorphy supplies its membership proof.
  Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (up ℤ))
    (SheafOfModules.CellReplacement.augmentation _)
    (SheafOfModules.CellReplacement.augmentation_quasiIso _) ≪≫
    (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
      RingedSiteDerived.max J O).objObjPreimageIso K

private theorem pairs_reach
    (P : ModuleHomotopy.{max u v} (RingedSite.ofCommRingSheaf J O) ×
      ModuleHomotopy.{max u v} (RingedSite.ofCommRingSheaf J O)) :
    ∃ P', ∃ s : P' ⟶ P, (P'.1.IsKFlat ∧ P'.2.IsKFlat) ∧ qis O s := by
  obtain ⟨r⟩ := (SheafOfModules.RingedSite.KFlat.hasResolutions (O := O)) P.1
  obtain ⟨s⟩ := (SheafOfModules.RingedSite.KFlat.hasResolutions (O := O)) P.2
  exact ⟨(r.X₁.obj, s.X₁.obj), (r.w, s.w), ⟨r.X₁.property, s.X₁.property⟩,
    r.hw, s.hw⟩

private theorem pairs_invert
    {P P' : ModuleHomotopy.{max u v} (RingedSite.ofCommRingSheaf J O) ×
      ModuleHomotopy.{max u v} (RingedSite.ofCommRingSheaf J O)}
    (f : P ⟶ P') (hP : P.1.IsKFlat ∧ P.2.IsKFlat)
    (hP' : P'.1.IsKFlat ∧ P'.2.IsKFlat) (hf : qis O f) :
    IsIso ((sourceFunctor O).map f) := by
  have hmon := HomotopyCategory.KFlat.quasiIsoIsMonoidal
    (C := ringedSiteModuleCategory J O)
  have ht := @MorphismProperty.tensorHom_mem _ _
    (HomotopyCategory.KFlat.quasiIso (C := ringedSiteModuleCategory J O)) _ hmon
    ⟨P.1, hP.1⟩ ⟨P'.1, hP'.1⟩ (ObjectProperty.homMk f.1)
    ⟨P.2, hP.2⟩ ⟨P'.2, hP'.2⟩ (ObjectProperty.homMk f.2) hf.1 hf.2
  exact (NatIso.isIso_map_iff
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso
      (C := ringedSiteModuleCategory J O)) f).mp
    (Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (up ℤ)) _ ht)

private theorem pairs_compute
    (X Y : ModuleHomotopy.{max u v} (RingedSite.ofCommRingSheaf J O))
    (hX : X.IsKFlat) (hY : Y.IsKFlat) :
    Functor.LeftDerived.ComputesAt (sourceFunctor O) (qis O) (X, Y) :=
  Functor.LeftDerived.ComputesAt.of_mem_subset (sourceFunctor O) (qis O)
    (fun P ↦ P.1.IsKFlat ∧ P.2.IsKFlat) (pairs_reach O) (pairs_invert O) ⟨hX, hY⟩

private theorem hasPointwiseTensor :
    (sourceFunctor O).HasPointwiseLeftDerivedFunctor (qis O) :=
  Functor.LeftDerived.EverywhereDefined.hasPointwise_of_subset (sourceFunctor O) (qis O)
    (fun P ↦ P.1.IsKFlat ∧ P.2.IsKFlat) (pairs_reach O) (pairs_invert O)

private def tensorModelIso (K L : RingedSiteDerived.max J O) :
    obj O K L ≅ DerivedCategory.Q.obj (model O K ⊗ model O L) := by
  let P := ((HomotopyCategory.quotient _ (up ℤ)).obj (model O K),
    (HomotopyCategory.quotient _ (up ℤ)).obj (model O L))
  let e : (functor O).obj ((localization O).obj P) ≅ (sourceFunctor O).obj P :=
    @Functor.LeftDerived.ComputesAt.counitIso _ _ _ _ _ _
      (sourceFunctor O) (qis O) inferInstance (localization O) inferInstance
      (hasPointwiseTensor O) P
      (pairs_compute O P.1 P.2 (model_flat O K) (model_flat O L))
  exact (functor O).mapIso
      ((Iso.prod
        ((DerivedCategory.quotientCompQhIso _).app (model O K) ≪≫ flatModelIso O K)
        ((DerivedCategory.quotientCompQhIso _).app (model O L) ≪≫ flatModelIso O L)).symm) ≪≫
    e ≪≫
    DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso (model O K) (model O L)

private def homModelIso (L M : RingedSiteDerived.max J O) :
    InternalHom.obj L M ≅
      DerivedCategory.Q.obj
        (CochainComplex.InternalHom.obj (model O L) (InternalHom.injectiveModel M)) := by
  let f := SheafOfModules.CellReplacement.augmentation
    ((DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
      RingedSiteDerived.max J O).objPreimage L)
  have hq := InternalHom.strictInternalHom_quasiIso_precomp f
    (SheafOfModules.CellReplacement.augmentation_quasiIso _) (InternalHom.injectiveModel M)
  -- As above, use the specified inverse edge of this internal-Hom map.
  exact Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (up ℤ))
    ((InternalHom.strictInternalHom.map f.op).app (InternalHom.injectiveModel M)) hq

/-- Compare the strict Hom model to the fixed K-injective replacement of its derived object.
The lift is selected using the proved K-injectivity of the replacement, independently of
K-flatness of either source model. -/
private def homModelToInjective (L M : RingedSiteDerived.max J O) :
    CochainComplex.InternalHom.obj (model O L) (InternalHom.injectiveModel M) ⟶
      InternalHom.injectiveModel (InternalHom.obj L M) :=
  InternalHom.liftToInjectiveModel _ _ (homModelIso O L M).inv

private theorem homModelToInjective_quasiIso (L M : RingedSiteDerived.max J O) :
    QuasiIso (homModelToInjective O L M) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso (ringedSiteModuleCategory J O) _).1
  have h : DerivedCategory.Q.map (homModelToInjective O L M) =
      (homModelIso O L M).inv ≫ (InternalHom.injectiveModelIso (InternalHom.obj L M)).inv := by
    apply (cancel_mono (InternalHom.injectiveModelIso (InternalHom.obj L M)).hom).1
    simpa only [homModelToInjective, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      InternalHom.liftToInjectiveModel_fac _ _ (homModelIso O L M).inv
  rw [h]
  infer_instance

private def curryOfModelIso (K L M T : RingedSiteDerived.max J O)
    (e : T ≅ DerivedCategory.Q.obj (model O K ⊗ model O L)) (f : T ⟶ M) :
    K ⟶ InternalHom.obj L M :=
  (flatModelIso O K).inv ≫
    DerivedCategory.Q.map
      (CochainComplex.InternalHom.curry
        ((β_ (model O L) (model O K)).hom ≫
          InternalHom.liftToInjectiveModel _ M (e.inv ≫ f))) ≫
    (homModelIso O L M).inv

/-- Uncurrying uses an actual map into the fixed K-injective replacement of RHom, followed
by the formal inverse edge of its tensor comparison. No lift into the strict Hom complex is
selected using its deferred K-injectivity proof. -/
private def uncurryOfModelIso (K L M T : RingedSiteDerived.max J O)
    (e : T ≅ DerivedCategory.Q.obj (model O K ⊗ model O L))
    (f : K ⟶ InternalHom.obj L M) : T ⟶ M := by
  let q := homModelToInjective O L M
  letI : QuasiIso q := homModelToInjective_quasiIso O L M
  let tq := HomologicalComplex.tensorHom q (𝟙 (model O L))
  have htq : QuasiIso tq :=
    _root_.CochainComplex.IsKFlat.quasiIso_tensorHom_left (model_flat O L) q
  exact e.hom ≫
    DerivedCategory.Q.map
      (HomologicalComplex.tensorHom
        (InternalHom.liftToInjectiveModel _ (InternalHom.obj L M)
          ((flatModelIso O K).hom ≫ f)) (𝟙 (model O L))) ≫
    (Localization.Construction.wIso
      (W := HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (up ℤ))
      tq htq).inv ≫
    DerivedCategory.Q.map
      ((β_ _ (model O L)).hom ≫ CochainComplex.InternalHom.uncurry (𝟙 _)) ≫
    (InternalHom.injectiveModelIso M).hom

/-- Currying a derived tensor morphism gives a morphism into derived sheaf internal Hom. -/
def curry (K L M : RingedSiteDerived.max J O) (f : obj O K L ⟶ M) :
    K ⟶ InternalHom.obj L M :=
  curryOfModelIso O K L M _ (tensorModelIso O K L) f

/-- Uncurrying a morphism into derived sheaf internal Hom gives a derived tensor morphism. -/
def uncurry (K L M : RingedSiteDerived.max J O) (f : K ⟶ InternalHom.obj L M) :
    obj O K L ⟶ M :=
  uncurryOfModelIso O K L M _ (tensorModelIso O K L) f

/-- Currying after uncurrying recovers the morphism into derived sheaf internal Hom. -/
theorem curry_uncurry (K L M : RingedSiteDerived.max J O)
    (f : K ⟶ InternalHom.obj L M) :
    curry O K L M (uncurry O K L M f) = f := sorry

/-- Uncurrying after currying recovers the derived tensor morphism. -/
theorem uncurry_curry (K L M : RingedSiteDerived.max J O) (f : obj O K L ⟶ M) :
    uncurry O K L M (curry O K L M f) = f := sorry

/-- Derived sheaf internal Hom represents morphisms out of the derived tensor product. -/
@[expose]
def homEquiv (K L M : RingedSiteDerived.max J O) :
    (K ⟶ InternalHom.obj L M) ≃ (obj O K L ⟶ M) where
  toFun := uncurry O K L M
  invFun := curry O K L M
  left_inv := curry_uncurry O K L M
  right_inv := uncurry_curry O K L M


private theorem curryOfModelIso_eq (K L M T : RingedSiteDerived.max J O)
    (e : T ≅ DerivedCategory.Q.obj (model O K ⊗ model O L)) (f : T ⟶ M) :
    curryOfModelIso O K L M T e f =
      curry O K L M ((tensorModelIso O K L).hom ≫ e.inv ≫ f) := by
  simp only [curry, curryOfModelIso, Iso.inv_hom_id_assoc]

private theorem uncurryOfModelIso_eq (K L M T : RingedSiteDerived.max J O)
    (e : T ≅ DerivedCategory.Q.obj (model O K ⊗ model O L))
    (f : K ⟶ InternalHom.obj L M) :
    uncurryOfModelIso O K L M T e f =
      e.hom ≫ (tensorModelIso O K L).inv ≫ uncurry O K L M f := by
  simp only [uncurry, uncurryOfModelIso, Iso.inv_hom_id_assoc]

/-- The equivalence is assembled from explicit maps on the supplied tensor presentation.
The total-derived tensor is used only in the proofs that the two maps are inverse. -/
private def homEquivOfModelIso (K L M T : RingedSiteDerived.max J O)
    (e : T ≅ DerivedCategory.Q.obj (model O K ⊗ model O L)) :
    (T ⟶ M) ≃ (K ⟶ InternalHom.obj L M) where
  toFun := curryOfModelIso O K L M T e
  invFun := uncurryOfModelIso O K L M T e
  left_inv f := by
    rw [uncurryOfModelIso_eq, curryOfModelIso_eq, uncurry_curry]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  right_inv f := by
    rw [curryOfModelIso_eq, uncurryOfModelIso_eq]
    simpa only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using curry_uncurry O K L M f


/-! The preceding `tensorModelIso` computes the total left-derived bifunctor `obj`.
The canonical monoidal structure on the derived category is the K-flat localization tensor,
so its tensor object needs a separate, explicit comparison with the same cell-replacement
models.  The maps below use only the localization edge of the cell replacement and the
monoidal comparison of the canonical K-flat localization; no inverse is selected from a
proposition-level existence statement. -/

section CanonicalTensor

variable [UnivLE.{max u v, max u v}]
variable [RingedSite.Hom.ModuleDerived.KFlat.HomotopyTensorDescends (O := O)]
variable [RingedSite.Hom.ModuleDerived.KFlat.TensorDescends (O := O)]
variable [RingedSite.Hom.ModuleDerived.KFlat.IsLocalization (O := O)]

local instance canonicalMonoidalCategory :
    MonoidalCategory (RingedSiteDerived.max J O) :=
  RingedSite.Hom.ModuleDerived.monoidalCategory O

/-- The cell replacement computes the chosen derived object. -/
private def canonicalTensorModelIsoOfComplex
    (P Q : CochainComplex (ringedSiteModuleCategory J O) ℤ)
    (hP : P.IsKFlat) (hQ : Q.IsKFlat) :
    DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj Q ≅
      DerivedCategory.Q.obj (P ⊗ Q) :=
  tensorIso
      ((DerivedCategory.quotientCompQhIso _).app P).symm
      ((DerivedCategory.quotientCompQhIso _).app Q).symm ≪≫
    DerivedCategory.KFlat.mapTensorIso
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj P, hP⟩
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj Q, hQ⟩ ≪≫
    (DerivedCategory.Qh : HomotopyCategory (ringedSiteModuleCategory J O) (up ℤ) ⥤
      RingedSiteDerived.max J O).mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient _ (up ℤ)) P Q) ≪≫
    (DerivedCategory.quotientCompQhIso (ringedSiteModuleCategory J O)).app (P ⊗ Q)

/-- The canonical K-flat tensor is computed by the two specified cell replacements. -/
private def canonicalTensorModelIso (K L : RingedSiteDerived.max J O) :
    K ⊗ L ≅ DerivedCategory.Q.obj (model O K ⊗ model O L) :=
  tensorIso (flatModelIso O K).symm (flatModelIso O L).symm ≪≫
    canonicalTensorModelIsoOfComplex O (model O K) (model O L)
      (model_flat O K) (model_flat O L)

/-- The canonical K-flat localization tensor and the total left-derived bifunctor
are computed by the same specified cell replacements. Both directions are actual
localization morphisms, independent of any deferred comparison-isomorphism proof. -/
def canonicalTensorIso (K L : RingedSiteDerived.max J O) :
    K ⊗ L ≅ obj O K L :=
  canonicalTensorModelIso O K L ≪≫ (tensorModelIso O K L).symm

/-- The canonical Hom equivalence is computed directly on the specified K-flat models.
Its maps do not select a total-derived tensor functor or a lift into a merely asserted
K-injective strict Hom complex. -/
def canonicalTensorHomEquiv (K L M : RingedSiteDerived.max J O) :
    (K ⊗ L ⟶ M) ≃ (L ⟶ InternalHom.obj K M) :=
  homEquivOfModelIso O L K M (K ⊗ L)
    ((β_ L K).symm ≪≫ canonicalTensorModelIso O L K)

/-- Currying for the canonical K-flat tensor and the actual sheaf-valued derived internal Hom. -/
def canonicalTensorCurry (K L M : RingedSiteDerived.max J O) (f : K ⊗ L ⟶ M) :
    L ⟶ InternalHom.obj K M :=
  canonicalTensorHomEquiv O K L M f

/-- Uncurrying for the canonical K-flat tensor and the actual sheaf-valued derived internal Hom. -/
def canonicalTensorUncurry (K L M : RingedSiteDerived.max J O)
    (f : L ⟶ InternalHom.obj K M) : K ⊗ L ⟶ M :=
  (canonicalTensorHomEquiv O K L M).symm f

theorem canonicalTensorUncurry_curry (K L M : RingedSiteDerived.max J O)
    (f : K ⊗ L ⟶ M) :
    canonicalTensorUncurry O K L M (canonicalTensorCurry O K L M f) = f := by
  exact (canonicalTensorHomEquiv O K L M).symm_apply_apply f

theorem canonicalTensorCurry_uncurry (K L M : RingedSiteDerived.max J O)
    (f : L ⟶ InternalHom.obj K M) :
    canonicalTensorCurry O K L M (canonicalTensorUncurry O K L M f) = f := by
  exact (canonicalTensorHomEquiv O K L M).apply_symm_apply f

/-- The evaluation map obtained by uncurrying the identity of the actual derived internal Hom. -/
def canonicalTensorEvaluation (K M : RingedSiteDerived.max J O) :
    K ⊗ InternalHom.obj K M ⟶ M :=
  canonicalTensorUncurry O K (InternalHom.obj K M) M (𝟙 _)

theorem canonicalTensorHomEquiv_naturality_left (K : RingedSiteDerived.max J O)
    {L' L M : RingedSiteDerived.max J O} (f : L' ⟶ L)
    (g : L ⟶ InternalHom.obj K M) :
    (canonicalTensorHomEquiv O K L' M).symm (f ≫ g) =
      K ◁ f ≫ (canonicalTensorHomEquiv O K L M).symm g := by
  sorry

theorem canonicalTensorHomEquiv_naturality_right (K L : RingedSiteDerived.max J O)
    {M M' : RingedSiteDerived.max J O} (f : K ⊗ L ⟶ M) (g : M ⟶ M') :
    canonicalTensorHomEquiv O K L M' (f ≫ g) =
      canonicalTensorHomEquiv O K L M f ≫ (InternalHom.targetFunctor K).map g := by
  sorry

/-- The actual K-injective sheaf RHom is right adjoint to the canonical derived tensor. -/
def canonicalTensorAdjunction (K : RingedSiteDerived.max J O) :
    MonoidalCategory.tensorLeft K ⊣ InternalHom.targetFunctor K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := canonicalTensorHomEquiv O K
      homEquiv_naturality_left_symm := canonicalTensorHomEquiv_naturality_left O K
      homEquiv_naturality_right := fun {L _ _} f g ↦
        canonicalTensorHomEquiv_naturality_right O K L f g }

@[simp]
theorem canonicalTensorAdjunction_counit (K M : RingedSiteDerived.max J O) :
    (canonicalTensorAdjunction O K).counit.app M =
      canonicalTensorEvaluation O K M := by
  rfl

/-- Concrete closed structure whose internal Hom is the actual K-injective sheaf RHom. -/
@[implicit_reducible, expose]
def monoidalClosed :
    MonoidalClosed (RingedSiteDerived.max J O) :=
  { closed := fun K ↦
      { rightAdj := InternalHom.targetFunctor K
        adj := canonicalTensorAdjunction O K } }

/-- The closed owner computes the actual sheaf-valued derived internal Hom on objects. -/
@[simp]
theorem monoidalClosed_ihom_obj (K M : RingedSiteDerived.max J O) :
    (MonoidalClosed.ihomOf (monoidalClosed O) K).obj M = InternalHom.obj K M := rfl

/-- Source-order currying for the actual sheaf Hom is natural in its target. -/
theorem canonicalBraidedHomEquiv_natural_right (K L : RingedSiteDerived.max J O)
    {M N : RingedSiteDerived.max J O} (f : K ⊗ L ⟶ M) (g : M ⟶ N) :
    letI := monoidalClosed O
    MonoidalClosed.braidedHomEquiv K L N (f ≫ g) =
      MonoidalClosed.braidedHomEquiv K L M f ≫ (InternalHom.targetFunctor L).map g := by
  letI := monoidalClosed O
  simp only [MonoidalClosed.braidedHomEquiv, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    ParametrizedAdjunction.homEquiv_eq]
  change (canonicalTensorAdjunction O L).homEquiv K N ((β_ K L).inv ≫ (f ≫ g)) =
    (canonicalTensorAdjunction O L).homEquiv K M ((β_ K L).inv ≫ f) ≫
      (InternalHom.targetFunctor L).map g
  simpa only [Category.assoc] using
    (canonicalTensorAdjunction O L).homEquiv_naturality_right ((β_ K L).inv ≫ f) g


/-- Source-order currying agrees with the explicit maps on the total-derived tensor. -/
theorem braidedHomEquiv_total (K L M : RingedSiteDerived.max J O)
    (f : obj O K L ⟶ M) :
    letI := monoidalClosed O
    MonoidalClosed.braidedHomEquiv K L M ((canonicalTensorIso O K L).hom ≫ f) =
      (homEquiv O K L M).symm f := by
  letI := monoidalClosed O
  simp only [MonoidalClosed.braidedHomEquiv, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    ParametrizedAdjunction.homEquiv_eq]
  change (canonicalTensorAdjunction O L).homEquiv K M
    ((β_ K L).inv ≫ ((canonicalTensorIso O K L).hom ≫ f)) = _
  rw [canonicalTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change curryOfModelIso O K L M (L ⊗ K)
    ((β_ K L).symm ≪≫ canonicalTensorModelIso O K L)
    ((β_ K L).inv ≫ ((canonicalTensorIso O K L).hom ≫ f)) = curry O K L M f
  simp [curryOfModelIso, canonicalTensorIso, curry]


/-- The actual sheaf-valued derived internal Hom is canonically identified with the internal Hom
selected by any other closed owner on the same canonical K-flat tensor. -/
def canonicalTargetFunctorIsoIhom
    (H : MonoidalClosed (RingedSiteDerived.max J O)) (K : RingedSiteDerived.max J O) :
    InternalHom.targetFunctor K ≅ MonoidalClosed.ihomOf H K :=
  (canonicalTensorAdjunction O K).rightAdjointUniq (MonoidalClosed.adjunctionOf H K)

@[reassoc]
theorem canonicalTargetFunctorIsoIhom_evaluation
    (H : MonoidalClosed (RingedSiteDerived.max J O)) (K M : RingedSiteDerived.max J O) :
    K ◁ (canonicalTargetFunctorIsoIhom O H K).hom.app M ≫
        ((H.closed K).adj).counit.app M =
      canonicalTensorEvaluation O K M := by
  rw [← canonicalTensorAdjunction_counit]
  exact (canonicalTensorAdjunction O K).rightAdjointUniq_hom_app_counit
    ((H.closed K).adj) M

end CanonicalTensor

end RingedSite.Hom.ModuleDerived.Tensor
