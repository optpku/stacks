module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.Objectwise
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import ReasLib.CategoryTheory.Sites.HigherDirectImage

/-!
# The specified constant-coefficient module comparison

The forward functor is the existing constant-module sheafification. The reverse
functor restricts scalars along the actual constant-ring sheafification unit.
In particular it does not forget to abelian sheaves and assert that injectives
are preserved. The section comparison below is the unit of this adjunction.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.HigherDirectImage.ModuleCoefficientComparison

set_option backward.isDefEq.respectTransparency false

section Site

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [Ring Λ]
/-- The regular module detects sections, so the additive presheaf of a
module-valued sheaf is a sheaf even when the site universe is larger than the
coefficient universe. No large-limit preservation assumption is needed. -/
theorem underlyingAdditive_isSheaf (F : Sheaf J (ModuleCat.{w} Λ)) :
    Presheaf.IsSheaf J (Sheaf.ConstantModule.presheaf F).presheaf := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{w})
  change Presheaf.IsSheaf J (F.obj ⋙ CategoryTheory.forget (ModuleCat.{w} Λ))
  let e : coyoneda.obj (Opposite.op (ModuleCat.of Λ Λ)) ≅ CategoryTheory.forget (ModuleCat.{w} Λ) :=
    NatIso.ofComponents (fun M => Equiv.toIso
      { toFun := fun (g : ModuleCat.of Λ Λ ⟶ M) => g.hom (1 : Λ)
        invFun := fun m => ModuleCat.ofHom
          { toFun := fun r => r • m
            map_add' := fun r s => add_smul r s m
            map_smul' := fun r s => mul_smul r s m }
        left_inv := by
          intro g
          apply ModuleCat.hom_ext
          apply LinearMap.ext_ring
          simp
        right_inv := by intro m; simp })
      (by intro M N g; ext h; rfl)
  apply (isSheaf_iff_isSheaf_of_type J _).mpr
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft F.obj e)
    (F.property (ModuleCat.of Λ Λ))

/-- Forget the scalar action on the actual sections of a small-ring module sheaf. -/
def underlyingAbelian (Λ₀ : Type) [Ring Λ₀]
    (F : Sheaf J (ModuleCat.{w} Λ₀)) : Sheaf J AddCommGrpCat.{w} :=
  ⟨F.obj ⋙ forget₂ (ModuleCat.{w} Λ₀) AddCommGrpCat.{w}, by
    apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{w})
    change Presheaf.IsSheaf J (F.obj ⋙ CategoryTheory.forget (ModuleCat.{w} Λ₀))
    let P := ModuleCat.of Λ₀ (ULift.{w} Λ₀)
    let e : coyoneda.obj (Opposite.op P) ≅ CategoryTheory.forget (ModuleCat.{w} Λ₀) :=
      NatIso.ofComponents (fun M => Equiv.toIso
        { toFun := fun (g : P ⟶ M) => g.hom (ULift.up (1 : Λ₀))
          invFun := fun m => ModuleCat.ofHom
            { toFun := fun r => r.down • m
              map_add' := fun r s => add_smul r.down s.down m
              map_smul' := fun r s => mul_smul r s.down m }
          left_inv := by
            intro g
            apply ModuleCat.hom_ext
            ext r
            have hr : r = r.down • (ULift.up (1 : Λ₀) : ULift.{w} Λ₀) := by
              ext
              simp
            change r.down • g.hom (ULift.up (1 : Λ₀)) = g.hom r
            conv_rhs => rw [hr]
            exact (g.hom.map_smul r.down (ULift.up (1 : Λ₀))).symm
          right_inv := by intro m; simp })
        (by intro M N g; ext h; rfl)
    apply (isSheaf_iff_isSheaf_of_type J _).mpr
    exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft F.obj e) (F.property P)⟩

variable [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

abbrev ringSheaf : Sheaf J RingCat.{w} :=
  (constantSheaf J RingCat.{w}).obj (RingCat.of Λ)

abbrev toNative : Sheaf J (ModuleCat.{w} Λ) ⥤ SheafOfModules.{w} (ringSheaf J Λ) :=
  Sheaf.ConstantModule.sheafFunctor

/-- Scalar restriction uses the sheafification unit, not a selected ring map. -/
abbrev restricted : SheafOfModules.{w} (ringSheaf J Λ) ⥤
    _root_.PresheafOfModules.{w} (Sheaf.ConstantModule.Presheaf.ring (C := C) (Λ := Λ)) :=
  SheafOfModules.forget _ ⋙
    _root_.PresheafOfModules.restrictScalars (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))

/-- The underlying additive presheaf is unchanged by scalar restriction. -/
theorem fromNative_isSheaf (M : SheafOfModules.{w} (ringSheaf J Λ)) :
    Presheaf.IsSheaf J
      (Sheaf.ConstantModule.Presheaf.toObj ((restricted J Λ).obj M)) := by
  apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp J
    (Sheaf.ConstantModule.Presheaf.toObj ((restricted J Λ).obj M))
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
  exact M.isSheaf

/-- The explicit reverse functor: keep sections and restrict the scalar action. -/
def fromNative : SheafOfModules.{w} (ringSheaf J Λ) ⥤ Sheaf J (ModuleCat.{w} Λ) where
  obj M := ⟨Sheaf.ConstantModule.Presheaf.toObj ((restricted J Λ).obj M),
    fromNative_isSheaf J Λ M⟩
  map h := ⟨Sheaf.ConstantModule.Presheaf.toMap ((restricted J Λ).map h)⟩
  map_id M := by ext U x; rfl
  map_comp h k := by ext U x; rfl

/-- Conversion on Hom sets has the same section maps in both directions. -/
def restrictedHomEquiv (F : Sheaf J (ModuleCat.{w} Λ))
    (M : SheafOfModules.{w} (ringSheaf J Λ)) :
    (Sheaf.ConstantModule.presheaf F ⟶ (restricted J Λ).obj M) ≃
      (F ⟶ (fromNative J Λ).obj M) where
  toFun h := ⟨Sheaf.ConstantModule.Presheaf.toMap h⟩
  invFun h :=
    { app := fun U => ModuleCat.ofHom
        (X := (Sheaf.ConstantModule.presheaf F).obj U)
        (Y := ((restricted J Λ).obj M).obj U) (h.hom.app U).hom
      naturality := by
        intro U V k
        ext x
        exact ConcreteCategory.congr_hom (h.hom.naturality k) x }
  left_inv h := by ext U x; rfl
  right_inv h := by ext U x; rfl

/-- The actual sheafification adjunction, followed by the sectionwise Hom
identification. No isomorphism is supplied by the caller. -/
def homEquiv (F : Sheaf J (ModuleCat.{w} Λ))
    (M : SheafOfModules.{w} (ringSheaf J Λ)) :
    ((toNative J Λ).obj F ⟶ M) ≃ (F ⟶ (fromNative J Λ).obj M) :=
  ((_root_.PresheafOfModules.sheafificationAdjunction
    (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).trans
      (restrictedHomEquiv J Λ F M)

/-- Naturality inherited from the module-sheafification adjunction. -/
theorem homEquiv_left {F G : Sheaf J (ModuleCat.{w} Λ)}
    (M : SheafOfModules.{w} (ringSheaf J Λ)) (h : F ⟶ G)
    (k : G ⟶ (fromNative J Λ).obj M) :
    (homEquiv J Λ F M).symm (h ≫ k) =
      (toNative J Λ).map h ≫ (homEquiv J Λ G M).symm k := by
  change ((_root_.PresheafOfModules.sheafificationAdjunction
    (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).symm
      ((restrictedHomEquiv J Λ F M).symm (h ≫ k)) =
    (_root_.PresheafOfModules.sheafification
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).map
        (Sheaf.ConstantModule.presheafMap h) ≫
      ((_root_.PresheafOfModules.sheafificationAdjunction
        (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).symm
          ((restrictedHomEquiv J Λ G M).symm k)
  rw [← Adjunction.homEquiv_naturality_left_symm]
  congr 1

/-- Naturality on the native side. -/
theorem homEquiv_right (F : Sheaf J (ModuleCat.{w} Λ))
    {M N : SheafOfModules.{w} (ringSheaf J Λ)}
    (h : (toNative J Λ).obj F ⟶ M) (k : M ⟶ N) :
    homEquiv J Λ F N (h ≫ k) =
      homEquiv J Λ F M h ≫ (fromNative J Λ).map k := by
  change (restrictedHomEquiv J Λ F N)
    (((_root_.PresheafOfModules.sheafificationAdjunction
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ N) (h ≫ k)) = _
  rw [Adjunction.homEquiv_naturality_right]
  ext U x
  rfl

def adjunction : toNative J Λ ⊣ fromNative J Λ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv J Λ
      homEquiv_naturality_left_symm := fun h k => homEquiv_left J Λ _ h k
      homEquiv_naturality_right := fun h k => homEquiv_right J Λ _ h k }

/-- The specified section map is the module-sheafification unit. -/
abbrev sectionComparison (F : Sheaf J (ModuleCat.{w} Λ)) :
    F ⟶ (fromNative J Λ).obj ((toNative J Λ).obj F) :=
  (adjunction J Λ).unit.app F

/-- The comparison sends a section to its actual module-sheafification image. -/
theorem sectionComparison_apply (F : Sheaf J (ModuleCat.{w} Λ))
    (U : Cᵒᵖ) (x : F.obj.obj U) :
    (sectionComparison J Λ F).hom.app U x =
      (((_root_.PresheafOfModules.sheafificationAdjunction
        (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).unit.app
          (Sheaf.ConstantModule.presheaf F)).app U) x := by
  change (((restrictedHomEquiv J Λ F ((toNative J Λ).obj F))
    (((_root_.PresheafOfModules.sheafificationAdjunction
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ _) (𝟙 _))).hom.app U) x = _
  rw [Adjunction.homEquiv_unit]
  simp only [Functor.map_id, Category.comp_id]
  rfl

/-- Module sheafification of an already sheaf-valued module is an isomorphism,
as detected on its underlying additive presheaf. -/
theorem sectionComparison_isIso (F : Sheaf J (ModuleCat.{w} Λ)) :
    IsIso (sectionComparison J Λ F) := by
  letI := isIso_toSheafify J (underlyingAdditive_isSheaf J Λ F)
  letI : (sheafToPresheaf J (ModuleCat.{w} Λ)).ReflectsIsomorphisms :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{w} Λ)).reflectsIsomorphisms
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf J (ModuleCat.{w} Λ))]
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  change IsIso ((sectionComparison J Λ F).hom.app U)
  rw [← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
  have h : (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).map
        ((sectionComparison J Λ F).hom.app U) =
      (toSheafify J (Sheaf.ConstantModule.presheaf F).presheaf).app U := by
    ext x
    exact sectionComparison_apply J Λ F U x
  rw [h]
  infer_instance

/-- Scalar restriction followed by module sheafification recovers the native
module, as detected by the additive-sheafification counit. -/
theorem counit_isIso (M : SheafOfModules.{w} (ringSheaf J Λ)) :
    IsIso ((adjunction J Λ).counit.app M) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
  change IsIso ((SheafOfModules.toSheaf _).map
    (((PresheafOfModules.sheafificationAdjunction
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).symm
        ((restrictedHomEquiv J Λ ((fromNative J Λ).obj M) M).symm (𝟙 _))))
  simp only [PresheafOfModules.sheafificationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  erw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  let A : Sheaf J AddCommGrpCat.{w} := (SheafOfModules.toSheaf (ringSheaf J Λ)).obj M
  change IsIso (((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv
    ((sheafToPresheaf J AddCommGrpCat.{w}).obj A) A).symm (𝟙 _))
  rw [Adjunction.homEquiv_symm_id]
  infer_instance

/-- The equivalence uses only inverses of the specified unit and counit,
whose inverse certificates are proved above. -/
def coefficientEquivalence : Sheaf J (ModuleCat.{w} Λ) ≌
    SheafOfModules.{w} (ringSheaf J Λ) := by
  letI : ∀ F, IsIso ((adjunction J Λ).unit.app F) :=
    fun F => sectionComparison_isIso J Λ F
  letI (M : SheafOfModules.{w} (ringSheaf J Λ)) := counit_isIso J Λ M
  exact (adjunction J Λ).toEquivalence

/-- Section comparison on every site object, with its prescribed direction. -/
def sectionsIso (F : Sheaf J (ModuleCat.{w} Λ)) (U : Cᵒᵖ) :
    F.obj.obj U ≅ ((fromNative J Λ).obj ((toNative J Λ).obj F)).obj.obj U := by
  letI := sectionComparison_isIso J Λ F
  exact (sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U).mapIso
      (asIso (sectionComparison J Λ F))

@[reassoc]
theorem sectionComparison_naturality {F G : Sheaf J (ModuleCat.{w} Λ)} (h : F ⟶ G) :
    h ≫ sectionComparison J Λ G = sectionComparison J Λ F ≫
      (fromNative J Λ).map ((toNative J Λ).map h) :=
  (adjunction J Λ).unit.naturality h

/-- In particular the comparison commutes with the actual colimit injections;
no assumption that either comparison functor preserves this colimit is used. -/
@[reassoc]
theorem sectionComparison_colimit_ι {I : Type*} [Category I]
    (D : I ⥤ Sheaf J (ModuleCat.{w} Λ)) [HasColimit D] (i : I) :
    colimit.ι D i ≫ sectionComparison J Λ (colimit D) =
      sectionComparison J Λ (D.obj i) ≫
        (fromNative J Λ).map ((toNative J Λ).map (colimit.ι D i)) :=
  sectionComparison_naturality J Λ (colimit.ι D i)

/-- The native colimit comparison is the actual `colimit.post`. -/
def nativeColimitComparison {I : Type*} [Category I]
    (D : I ⥤ Sheaf J (ModuleCat.{w} Λ)) [HasColimit D]
    [HasColimit (D ⋙ toNative J Λ)] :
    colimit (D ⋙ toNative J Λ) ⟶ (toNative J Λ).obj (colimit D) :=
  colimit.post D (toNative J Λ)

/-- The specified native colimit comparison is invertible because module
sheafification is the left adjoint constructed above. -/
theorem nativeColimitComparison_isIso {I : Type*} [Category I]
    (D : I ⥤ Sheaf J (ModuleCat.{w} Λ)) [HasColimit D]
    [HasColimit (D ⋙ toNative J Λ)] :
    IsIso (nativeColimitComparison J Λ D) := by
  letI := (adjunction J Λ).isLeftAdjoint
  exact inferInstanceAs (IsIso (colimit.post D (toNative J Λ)))

@[reassoc]
theorem nativeColimitComparison_ι {I : Type*} [Category I]
    (D : I ⥤ Sheaf J (ModuleCat.{w} Λ)) [HasColimit D]
    [HasColimit (D ⋙ toNative J Λ)] (i : I) :
    colimit.ι (D ⋙ toNative J Λ) i ≫ nativeColimitComparison J Λ D =
      (toNative J Λ).map (colimit.ι D i) :=
  colimit.ι_post D (toNative J Λ) i

/-- Additivity is computed on the unchanged section maps. -/
instance fromNative_additive : (fromNative J Λ).Additive where
  map_add := by intros; ext U x; rfl

/-- The explicit coefficient equivalence makes both coefficient functors exact. -/
instance toNative_isEquivalence : (toNative J Λ).IsEquivalence := by
  change (coefficientEquivalence J Λ).functor.IsEquivalence
  infer_instance

instance fromNative_isEquivalence : (fromNative J Λ).IsEquivalence := by
  change (coefficientEquivalence J Λ).inverse.IsEquivalence
  infer_instance

/-- The forward functor is additive because its specified inverse is additive. -/
instance toNative_additive : (toNative J Λ).Additive := by
  letI : (toNative J Λ ⋙ fromNative J Λ).Additive :=
    Functor.additive_of_iso (coefficientEquivalence J Λ).unitIso
  exact Functor.additive_of_comp_faithful (toNative J Λ) (fromNative J Λ)

/-- Evaluation after the specified scalar restriction is ordinary module evaluation.
Both directions keep every section unchanged. -/
def fromNativeEvaluationIso (U : Cᵒᵖ) :
    fromNative J Λ ⋙ (sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
      (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U) ≅
    SheafOfModules.evaluation (ringSheaf J Λ) U ⋙
      ModuleCat.restrictScalars ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom :=
  Iso.refl _

/-- Injective presentations on the native coefficient model are transported
from the actual ordinary module resolutions through the proved equivalence. -/
theorem native_enoughInjectives
    [HasSheafify J (ModuleCat.{w} Λ)]
    [HasInjectiveResolutions (Sheaf J (ModuleCat.{w} Λ))] :
    EnoughInjectives (SheafOfModules.{w} (ringSheaf J Λ)) := by
  letI : EnoughInjectives (Sheaf J (ModuleCat.{w} Λ)) :=
    { presentation F := by
        let I := injectiveResolution F
        exact ⟨{ J := I.cocomplex.X 0
                 f := I.ι.f 0
                 injective := I.injective 0
                 mono := by dsimp only [I]; infer_instance }⟩ }
  exact EnoughInjectives.of_equivalence (fromNative J Λ)

section DerivedEvaluation

variable [HasSheafify J (ModuleCat.{w} Λ)] [HasSheafify J AddCommGrpCat.{w}]
variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{w} Λ))]
variable [HasInjectiveResolutions (SheafOfModules.{w} (ringSheaf J Λ))]

/-- Transport an actual native injective resolution through the proved inverse
coefficient equivalence. Every data field is the image of the given resolution. -/
def fromNativeResolution {M : SheafOfModules.{w} (ringSheaf J Λ)}
    (I : InjectiveResolution M) : InjectiveResolution ((fromNative J Λ).obj M) := by
  let G := fromNative J Λ
  letI : G.PreservesHomology := Functor.preservesHomologyOfExact _
  exact
    { cocomplex := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
      ι := (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℕ) 0).inv.app M ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
      injective n := G.injective_obj_of_injective (I.injective n)
      quasiIso := by
        letI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι G
        exact _root_.quasiIso_comp _ _ }

/-- The derived evaluation comparison is computed using a native resolution and
its explicitly transported ordinary module resolution. Scalar restriction is exact. -/
def derivedFromNativeEvaluationObjIso (U : Cᵒᵖ) (q : ℕ)
    (M : SheafOfModules.{w} (ringSheaf J Λ)) :
    ((sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
      (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U).rightDerived q).obj
        ((fromNative J Λ).obj M) ≅
    (ModuleCat.restrictScalars
      ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom).obj
        (((SheafOfModules.evaluation (ringSheaf J Λ) U).rightDerived q).obj M) := by
  let E := sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U
  let N := SheafOfModules.evaluation (ringSheaf J Λ) U
  let T := ModuleCat.restrictScalars
    ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom
  letI : T.PreservesHomology := Functor.preservesHomologyOfExact _
  let I := injectiveResolution M
  exact (fromNativeResolution J Λ I).isoRightDerivedObj E q ≪≫
    (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso T q) ≪≫
    T.mapIso (I.isoRightDerivedObj N q).symm

/-- Naturality uses the actual resolution descents. The augmentation identity and
homology naturality ensure compatibility with every coefficient transition. -/
theorem derivedFromNativeEvaluationObjIso_naturality
    (U : Cᵒᵖ) (q : ℕ) {M M' : SheafOfModules.{w} (ringSheaf J Λ)} (f : M ⟶ M') :
    ((sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
      (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U).rightDerived q).map
        ((fromNative J Λ).map f) ≫ (derivedFromNativeEvaluationObjIso J Λ U q M').hom =
      (derivedFromNativeEvaluationObjIso J Λ U q M).hom ≫
        (ModuleCat.restrictScalars
          ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom).map
            (((SheafOfModules.evaluation (ringSheaf J Λ) U).rightDerived q).map f) := by
  let G := fromNative J Λ
  let E := sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U
  let N := SheafOfModules.evaluation (ringSheaf J Λ) U
  let T := ModuleCat.restrictScalars
    ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom
  letI : T.PreservesHomology := Functor.preservesHomologyOfExact _
  let I := injectiveResolution M
  let K := injectiveResolution M'
  let φ := InjectiveResolution.desc f K I
  let ψ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let O := fromNativeResolution J Λ I
  let Q := fromNativeResolution J Λ K
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ K.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun t => t.f 0) (InjectiveResolution.desc_commutes f K I)
  have hψ : O.ι.f 0 ≫ ψ.f 0 = G.map f ≫ Q.ι.f 0 := by
    change (𝟙 _ ≫ G.map (I.ι.f 0)) ≫ G.map (φ.f 0) =
      G.map f ≫ (𝟙 _ ≫ G.map (K.ι.f 0))
    simpa only [Category.id_comp, ← G.map_comp] using congrArg G.map hφ
  have hO := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (G.map f) O Q ψ hψ E q
  have hN := InjectiveResolution.isoRightDerivedObj_inv_naturality f I K φ hφ N q
  have hT := congrArg (fun t => T.map t) hN
  simp only [T.map_comp, Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hT
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, G] at hO
  have hH := HomologicalComplex.mapHomologyIso_hom_naturality
    ((N.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) T q
  change HomologicalComplex.homologyMap
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
      (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.cocomplex).mapHomologyIso T q).hom =
    (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso T q).hom ≫
      T.map (HomologicalComplex.homologyMap
        ((N.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q) at hH
  simp only [derivedFromNativeEvaluationObjIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  change (E.rightDerived q).map (G.map f) ≫
      (Q.isoRightDerivedObj E q).hom ≫
        (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.cocomplex).mapHomologyIso T q).hom ≫
        T.map (K.isoRightDerivedObj N q).inv =
    (O.isoRightDerivedObj E q).hom ≫
      (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso T q).hom ≫
      T.map (I.isoRightDerivedObj N q).inv ≫ T.map ((N.rightDerived q).map f)
  calc
    _ = (O.isoRightDerivedObj E q).hom ≫
        HomologicalComplex.homologyMap ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
        (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.cocomplex).mapHomologyIso T q).hom ≫
        T.map (K.isoRightDerivedObj N q).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫
          (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.cocomplex).mapHomologyIso T q).hom ≫
          T.map (K.isoRightDerivedObj N q).inv) hO
    _ = (O.isoRightDerivedObj E q).hom ≫
        (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso T q).hom ≫
        T.map (HomologicalComplex.homologyMap
          ((N.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q) ≫
        T.map (K.isoRightDerivedObj N q).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => (O.isoRightDerivedObj E q).hom ≫ t ≫ T.map (K.isoRightDerivedObj N q).inv) hH
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => (O.isoRightDerivedObj E q).hom ≫
          (((N.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso T q).hom ≫ t)
        hT.symm

/-- The specified natural identification of ordinary and native derived evaluation. -/
def derivedFromNativeEvaluationIso (U : Cᵒᵖ) (q : ℕ) :
    fromNative J Λ ⋙ (sheafToPresheaf J (ModuleCat.{w} Λ) ⋙
      (CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj U).rightDerived q ≅
    (SheafOfModules.evaluation (ringSheaf J Λ) U).rightDerived q ⋙
      ModuleCat.restrictScalars ((Sheaf.ConstantModule.ringMap (J := J) (R := Λ)).app U).hom :=
  NatIso.ofComponents (derivedFromNativeEvaluationObjIso J Λ U q)
    (fun f => derivedFromNativeEvaluationObjIso_naturality J Λ U q f)

end DerivedEvaluation

end Site

section Schemes

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology RingCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology RingCat.{u}]

/-- The constant-ring map for direct image is the sheafification adjunct of
pulling back the constant-ring unit. -/
def constantRingPushforwardMap :
    ringSheaf Y.smallEtaleTopology Λ ⟶
      ((smallEtalePullback f).sheafPushforwardContinuous RingCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).obj
          (ringSheaf X.smallEtaleTopology Λ) :=
  ((sheafificationAdjunction Y.smallEtaleTopology RingCat.{u}).homEquiv _ _).symm
    (whiskerLeft (smallEtalePullback f).op
      (Sheaf.ConstantModule.ringMap (J := X.smallEtaleTopology) (R := Λ)))

/-- The actual native direct image, using the specified constant-ring map. -/
abbrev nativePushforward :
    SheafOfModules.{u} (ringSheaf X.smallEtaleTopology Λ) ⥤
      SheafOfModules.{u} (ringSheaf Y.smallEtaleTopology Λ) :=
  SheafOfModules.pushforward (constantRingPushforwardMap f Λ)

/-- Forgetting the native direct image to additive sheaves is the usual
continuous direct image. This is a computation, not a preservation-of-injectives
assertion. -/
def nativePushforward_additiveIso :
    nativePushforward f Λ ⋙ SheafOfModules.toSheaf _ ≅
      SheafOfModules.toSheaf _ ⋙
        (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology := Iso.refl _

/-- The specified constant-ring direct image extends the constant-presheaf unit. -/
@[reassoc]
theorem constantRingPushforwardMap_unit :
    Sheaf.ConstantModule.ringMap (J := Y.smallEtaleTopology) (R := Λ) ≫
      (constantRingPushforwardMap f Λ).hom =
    whiskerLeft (smallEtalePullback f).op
      (Sheaf.ConstantModule.ringMap (J := X.smallEtaleTopology) (R := Λ)) := by
  exact ((sheafificationAdjunction Y.smallEtaleTopology RingCat.{u}).homEquiv
    ((Functor.const Y.Etaleᵒᵖ).obj (RingCat.of Λ))
    (((smallEtalePullback f).sheafPushforwardContinuous RingCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj (ringSheaf X.smallEtaleTopology Λ))).apply_symm_apply
    (whiskerLeft (smallEtalePullback f).op
      (Sheaf.ConstantModule.ringMap (J := X.smallEtaleTopology) (R := Λ)))

/-- Additivity of actual native pushforward is sectionwise additivity. -/
instance nativePushforward_additive : (nativePushforward f Λ).Additive where
  map_add := by intros; ext U x; rfl


variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [X.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u}]
variable [X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of the native direct image is ordinary module-valued direct
image. Both section maps are the identity; linearity is the constant-ring
unit identity above. -/
def pushforwardFromNativeIso :
    nativePushforward f Λ ⋙ fromNative Y.smallEtaleTopology Λ ≅
      fromNative X.smallEtaleTopology Λ ⋙
        (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology := by
  have h (U : Y.Etaleᵒᵖ) (r : Λ) :
      (constantRingPushforwardMap f Λ).hom.app U
          ((Sheaf.ConstantModule.ringMap (J := Y.smallEtaleTopology) (R := Λ)).app U r) =
        (Sheaf.ConstantModule.ringMap (J := X.smallEtaleTopology) (R := Λ)).app
          ((smallEtalePullback f).op.obj U) r :=
    ConcreteCategory.congr_hom (congr_app (constantRingPushforwardMap_unit f Λ) U) r
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine
      { hom := ⟨{ app := fun U => ?_, naturality := ?_ }⟩
        inv := ⟨{ app := fun U => ?_, naturality := ?_ }⟩
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · exact ModuleCat.ofHom
        (X := ((fromNative Y.smallEtaleTopology Λ).obj
          ((nativePushforward f Λ).obj M)).obj.obj U)
        (Y := ((fromNative X.smallEtaleTopology Λ).obj M).obj.obj
          ((smallEtalePullback f).op.obj U))
        { toFun := id
          map_add' := by intros; rfl
          map_smul' := by
            intro r x
            exact congrArg
              (fun a : (ringSheaf X.smallEtaleTopology Λ).obj.obj ((smallEtalePullback f).op.obj U) =>
                @SMul.smul _ (M.val.obj ((smallEtalePullback f).op.obj U))
                  (M.val.obj ((smallEtalePullback f).op.obj U)).isModule.toSMul a x) (h U r) }
    · intros; ext x; rfl
    · exact ModuleCat.ofHom
        (X := ((fromNative X.smallEtaleTopology Λ).obj M).obj.obj
          ((smallEtalePullback f).op.obj U))
        (Y := ((fromNative Y.smallEtaleTopology Λ).obj
          ((nativePushforward f Λ).obj M)).obj.obj U)
        { toFun := id
          map_add' := by intros; rfl
          map_smul' := by
            intro r x
            exact congrArg
              (fun a : (ringSheaf X.smallEtaleTopology Λ).obj.obj ((smallEtalePullback f).op.obj U) =>
                @SMul.smul _ (M.val.obj ((smallEtalePullback f).op.obj U))
                  (M.val.obj ((smallEtalePullback f).op.obj U)).isModule.toSMul a x) (h U r).symm }
    · intros; ext x; rfl
    · ext U x; rfl
    · ext U x; rfl
  · intros M N g
    ext U x
    rfl

/-- The forward coefficient square is obtained from the sectionwise identity
square by the unit and counit of the specified coefficient equivalences. -/
def pushforwardToNativeIso :
    (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology ⋙ toNative Y.smallEtaleTopology Λ ≅
      toNative X.smallEtaleTopology Λ ⋙ nativePushforward f Λ := by
  let P := (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let eX := coefficientEquivalence X.smallEtaleTopology Λ
  let eY := coefficientEquivalence Y.smallEtaleTopology Λ
  exact (Functor.leftUnitor (P ⋙ eY.functor)).symm ≪≫
    isoWhiskerRight eX.unitIso (P ⋙ eY.functor) ≪≫
    Functor.associator eX.functor eX.inverse (P ⋙ eY.functor) ≪≫
    isoWhiskerLeft eX.functor
      ((Functor.associator eX.inverse P eY.functor).symm ≪≫
        isoWhiskerRight (pushforwardFromNativeIso f Λ).symm eY.functor ≪≫
        Functor.associator (nativePushforward f Λ) eY.inverse eY.functor ≪≫
        isoWhiskerLeft (nativePushforward f Λ) eY.counitIso ≪≫
        Functor.rightUnitor _)

/-- The coefficient square is the identity on every section. -/
@[simp]
theorem pushforwardFromNativeIso_hom_app_apply
    (M : SheafOfModules.{u} (ringSheaf X.smallEtaleTopology Λ))
    (U : Y.Etaleᵒᵖ) (x : M.val.obj ((smallEtalePullback f).op.obj U)) :
    (((pushforwardFromNativeIso f Λ).hom.app M).hom.app U) x = x := rfl

/-- Inverse section formula for the specified coefficient square. -/
@[simp]
theorem pushforwardFromNativeIso_inv_app_apply
    (M : SheafOfModules.{u} (ringSheaf X.smallEtaleTopology Λ))
    (U : Y.Etaleᵒᵖ) (x : M.val.obj ((smallEtalePullback f).op.obj U)) :
    (((pushforwardFromNativeIso f Λ).inv.app M).hom.app U) x = x := rfl

/-- The specified square commutes with actual native colimit injections. -/
@[reassoc]
theorem pushforwardFromNativeIso_colimit_ι {I : Type*} [Category I]
    (D : I ⥤ SheafOfModules.{u} (ringSheaf X.smallEtaleTopology Λ))
    [HasColimit D] (i : I) :
    (nativePushforward f Λ ⋙ fromNative Y.smallEtaleTopology Λ).map (colimit.ι D i) ≫
        (pushforwardFromNativeIso f Λ).hom.app (colimit D) =
      (pushforwardFromNativeIso f Λ).hom.app (D.obj i) ≫
        (fromNative X.smallEtaleTopology Λ ⋙
          (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).map (colimit.ι D i) :=
  (pushforwardFromNativeIso f Λ).hom.naturality (colimit.ι D i)


end Schemes

/-- Vanishing is detected after the module/abelian higher-direct-image
comparison. This concerns the ordinary derived functor of the very same
continuous pushforward. Forgetting scalars need not preserve injectives;
a proof must instead compare pushforward-acyclic resolutions. -/
theorem ordinary_isZero_of_underlying_higherDirectImage_isZero
    {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type) [CommRing Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
    (h : IsZero (Sheaf.higherDirectImage (JC := X.smallEtaleTopology)
      (JD := Y.smallEtaleTopology) (smallEtalePullback f)
      (underlyingAbelian X.smallEtaleTopology Λ M) q)) :
    IsZero ((((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology).rightDerived q).obj M) := by
  sorry

end AlgebraicGeometry.Scheme.Etale.HigherDirectImage.ModuleCoefficientComparison
