module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Over
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Complex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.RingedSiteDerived

attribute [instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

noncomputable section

universe u v

namespace RingedSite.Hom.ModuleDerived.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}}

/-- The explicit K-injective replacement of an ordinary derived representative. -/
def injectiveModel (K : max J O) : CochainComplex (ringedSiteModuleCategory J O) ℤ :=
  (CochainComplex.KInjectiveResolution.Construction.replacement
    (ringedSiteModuleCategory J O)).obj
      ((DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).objPreimage K)

/-- The selected K-injective representative has derived image isomorphic to the given object. -/
def injectiveModelIso (K : max J O) :
    (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).obj
      (injectiveModel K) ≅ K :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (.up ℤ))
    ((CochainComplex.KInjectiveResolution.Construction.augmentation
      (ringedSiteModuleCategory J O)).app (DerivedCategory.Q.objPreimage K))
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso
      (ringedSiteModuleCategory J O) _)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso K

/-- The explicit replacement representative is K-injective. -/
instance injectiveModel_isKInjective (K : max J O) : (injectiveModel K).IsKInjective :=
  CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (ringedSiteModuleCategory J O) _

/-- The derived image of the product-valued sheaf internal-Hom complex of two models. -/
def objOfModels (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) : max J O :=
  let tensorExists : ∀ X Y : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasTensor X Y :=
    fun _ _ _ ↦ Limits.HasColimitsOfShape.has_colimit _
  let goodLeft : ∀ X Y Z : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasGoodTensor₁₂Tensor X Y Z :=
    fun _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  let goodRight : ∀ X Y Z : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasGoodTensorTensor₂₃ X Y Z :=
    fun _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  let tensorExt : ∀ X Y Z W : GradedObject ℤ (ringedSiteModuleCategory J O),
      GradedObject.HasTensor₄ObjExt X Y Z W :=
    fun _ _ _ _ _ _ ↦ Limits.PreservesColimitsOfShape.preservesColimit
  (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).obj
    (@CochainComplex.InternalHom.obj (ringedSiteModuleCategory J O)
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance tensorExists goodLeft goodRight tensorExt
      (fun _ ↦ Limits.PreservesColimitsOfShape.preservesColimit)
      (fun _ ↦ Limits.PreservesColimitsOfShape.preservesColimit) F I)

/-- Sheaf-valued derived internal Hom, computed with a K-injective target representative. -/
def obj (L N : max J O) : max J O :=
  objOfModels
    ((DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).objPreimage L)
    (injectiveModel N)

/-- Any source model and any K-injective target model compute sheaf-valued derived internal Hom. -/
theorem obj_model (L N : max J O)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) [I.IsKInjective]
    (sourceIso :
      (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).obj F ≅ L)
    (targetIso :
      (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).obj I ≅ N) :
    IsIsomorphic (obj L N) (objOfModels F I) := sorry

section ModelSections

set_option backward.isDefEq.respectTransparency false

/-- The actual product-valued sheaf Hom complex before localization. -/
abbrev modelComplex (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    CochainComplex (ringedSiteModuleCategory J O) ℤ :=
  (strictInternalHom.obj (Opposite.op F)).obj I

/-- This is precisely the complex used by the existing derived object. -/
theorem objOfModels_eq (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    objOfModels F I =
      (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
        max J O).obj (modelComplex F I) := rfl

/-- Additive sections at a site object, with the module universe fixed explicitly. -/
abbrev sectionFunctor (U : C) : ringedSiteModuleCategory J O ⥤ AddCommGrpCat.{max u v} :=
  SheafOfModules.evaluation.{max u v} (ringSheaf J O) (Opposite.op U) ⋙
    forget₂ (_root_.ModuleCat.{max u v} ((ringSheaf J O).obj.obj (Opposite.op U)))
      AddCommGrpCat.{max u v}

instance sectionFunctor_additive (U : C) : (sectionFunctor (O := O) U).Additive where
  map_add := by intros; rfl

instance overFunctor_additive (U : C) :
    (SheafOfModules.overFunctor.{max u v} (ringSheaf J O) U).Additive where
  map_add := by intros; rfl

/-- Sections of the actual sheaf Hom complex, rather than a chosen isomorphic object. -/
def sectionsComplex (U : C) (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    CochainComplex AddCommGrpCat.{max u v} ℤ :=
  ((sectionFunctor (O := O) U).mapHomologicalComplex (.up ℤ)).obj (modelComplex F I)

/-- The specified complex restricted to the slice over `U`. -/
abbrev overComplex (U : C) (F : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    CochainComplex (SheafOfModules.{max u v} ((ringSheaf J O).over U)) ℤ :=
  ((SheafOfModules.overFunctor.{max u v} (ringSheaf J O) U).mapHomologicalComplex
    (.up ℤ)).obj F

/-- A section of the product sheaf gives its family of local homogeneous morphisms. -/
def sectionsCochain (U : C) (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    (sectionsComplex U F I).X n →+
      _root_.CochainComplex.HomComplex.Cochain (overComplex U F) (overComplex U I) n where
  toFun z := _root_.CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    ((sectionFunctor (O := O) U).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z ≫
        eqToHom (congrArg (overComplex U I).X hpq)
  map_zero' := by
    apply _root_.CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    simp only [_root_.CochainComplex.HomComplex.Cochain.mk_v,
      _root_.CochainComplex.HomComplex.Cochain.zero_v]
    erw [((sectionFunctor (O := O) U).map
      (Pi.π (CochainComplex.InternalHom.family F I n) p)).hom.map_zero]
    exact zero_comp
  map_add' z z' := by
    apply _root_.CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    simp only [_root_.CochainComplex.HomComplex.Cochain.mk_v,
      _root_.CochainComplex.HomComplex.Cochain.add_v]
    erw [((sectionFunctor (O := O) U).map
      (Pi.π (CochainComplex.InternalHom.family F I n) p)).hom.map_add]
    exact Preadditive.add_comp _ _ _ _ _ _

/-- Component formula: projection of the product section, with only degree reindexing. -/
@[simp]
theorem sectionsCochain_v (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ)
    (z : (sectionsComplex U F I).X n) (p q : ℤ) (hpq : p + n = q) :
    (sectionsCochain U F I n z).v p q hpq =
      ((sectionFunctor (O := O) U).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z ≫
          eqToHom (congrArg (overComplex U I).X hpq) := rfl

/-- Compatibility of product-section evaluation with the graded commutator differential. -/
theorem sectionsCochain_comm (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n m : ℤ) :
    AddCommGrpCat.ofHom (sectionsCochain U F I n) ≫
        (_root_.CochainComplex.HomComplex (overComplex U F) (overComplex U I)).d n m =
      (sectionsComplex U F I).d n m ≫
        AddCommGrpCat.ofHom (sectionsCochain U F I m) := sorry

/-- The actual chain map from sheaf Hom sections to the existing Hom complex on the slice. -/
def sectionsComparison (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    sectionsComplex U F I ⟶
      _root_.CochainComplex.HomComplex (overComplex U F) (overComplex U I) where
  f n := AddCommGrpCat.ofHom (sectionsCochain U F I n)
  comm' n m _ := sectionsCochain_comm U F I n m

/-- Degreewise computation of the chain comparison. -/
@[simp]
theorem sectionsComparison_f_v (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ)
    (z : (sectionsComplex U F I).X n) (p q : ℤ) (hpq : p + n = q) :
    ((sectionsComparison U F I).f n z).v p q hpq =
      ((sectionFunctor (O := O) U).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z ≫
          eqToHom (congrArg (overComplex U I).X hpq) := rfl

/-- Assemble a family of local homogeneous morphisms into a section of the product sheaf.
This is the product universal property after applying the actual section functor. -/
def sectionsComparisonDegreeInverse (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ) :
    (_root_.CochainComplex.HomComplex (overComplex U F) (overComplex U I)).X n ⟶
      (sectionsComplex U F I).X n :=
  (Limits.isLimitOfHasProductOfPreservesLimit (sectionFunctor (O := O) U)
    (CochainComplex.InternalHom.family F I n)).lift
      (Limits.Fan.mk _ fun p ↦ AddCommGrpCat.ofHom
        { toFun := fun z ↦ z.v p (p + n) rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })

/-- Product projections recover the supplied local morphisms. -/
@[reassoc (attr := simp)]
theorem sectionsComparisonDegreeInverse_π (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n p : ℤ) :
    sectionsComparisonDegreeInverse U F I n ≫
      (sectionFunctor (O := O) U).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p) =
      AddCommGrpCat.ofHom
        { toFun := fun z : _root_.CochainComplex.HomComplex.Cochain
              (overComplex U F) (overComplex U I) n ↦ z.v p (p + n) rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl } := by
  exact (Limits.isLimitOfHasProductOfPreservesLimit (sectionFunctor (O := O) U)
    (CochainComplex.InternalHom.family F I n)).fac _ (Discrete.mk p)

/-- The explicit degreewise inverse is a left inverse of section evaluation. -/
theorem sectionsComparisonDegree_left_inv (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ) :
    (sectionsComparison U F I).f n ≫ sectionsComparisonDegreeInverse U F I n = 𝟙 _ := by
  apply (Limits.isLimitOfHasProductOfPreservesLimit (sectionFunctor (O := O) U)
    (CochainComplex.InternalHom.family F I n)).hom_ext
  intro p
  rcases p with ⟨p⟩
  change ((sectionsComparison U F I).f n ≫ sectionsComparisonDegreeInverse U F I n) ≫
    (sectionFunctor (O := O) U).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p) =
    𝟙 _ ≫ (sectionFunctor (O := O) U).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)
  rw [Category.assoc, sectionsComparisonDegreeInverse_π]
  ext z
  change ((sectionFunctor (O := O) U).map
    (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z ≫
      eqToHom (congrArg (overComplex U I).X rfl) = _
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- The explicit degreewise inverse is a right inverse of section evaluation. -/
theorem sectionsComparisonDegree_right_inv (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ) :
    sectionsComparisonDegreeInverse U F I n ≫ (sectionsComparison U F I).f n = 𝟙 _ := by
  ext z
  apply _root_.CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  subst q
  change (((sectionsComparisonDegreeInverse U F I n ≫
    (sectionFunctor (O := O) U).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p))).hom z) ≫
        eqToHom (congrArg (overComplex U I).X rfl) = _
  rw [sectionsComparisonDegreeInverse_π]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- In every degree, the sections comparison is an isomorphism, with inverse assembled
by the product universal property. -/
theorem sectionsComparison_isIso (U : C)
    (F I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    IsIso (sectionsComparison U F I) := by
  letI (n : ℤ) : IsIso ((sectionsComparison U F I).f n) :=
    ⟨⟨sectionsComparisonDegreeInverse U F I n,
      sectionsComparisonDegree_left_inv U F I n,
      sectionsComparisonDegree_right_inv U F I n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The source comparison is the canonical Hom functor applied to the specified
augmentation, contravariantly. -/
def modelPre {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    modelComplex F I ⟶ modelComplex P I :=
  (strictInternalHom.map a.op).app I

/-- On a homogeneous component the source comparison is precisely local precomposition. -/
@[reassoc (attr := simp)]
theorem modelPre_f_π {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n p : ℤ) :
    (modelPre a I).f n ≫ Limits.Pi.π (CochainComplex.InternalHom.family P I n) p =
      Limits.Pi.π (CochainComplex.InternalHom.family F I n) p ≫
        SheafOfModules.RingedSite.InternalHom.pre O (a.f p) (I.X (p + n)) := sorry

/-- Stacks 0A95, source replacement with a fixed K-injective target. -/
theorem modelPre_quasiIso {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    [HasSheafify J AddCommGrpCat.{max u v}]
    (a : P ⟶ F) [QuasiIso a]
    (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) [I.IsKInjective] :
    QuasiIso (modelPre a I) := by
  have h := SheafOfModules.RingedSite.IHom.quasiIso_map a (𝟙 I)
    (inferInstance : QuasiIso a) (inferInstance : QuasiIso (𝟙 I))
  rw [(strictInternalHom.obj (Opposite.op F)).map_id, Category.id_comp] at h
  exact h

/-- Sections of the augmentation-induced sheaf Hom map. -/
def sectionsPre (U : C) {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    sectionsComplex U F I ⟶ sectionsComplex U P I :=
  ((sectionFunctor (O := O) U).mapHomologicalComplex (.up ℤ)).map (modelPre a I)

/-- Compare the specified source model to the Hom complex of its specified replacement.
No quasi-isomorphism or K-flatness is needed to construct the map itself. -/
def replacementComparison (U : C)
    {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    sectionsComplex U F I ⟶
      _root_.CochainComplex.HomComplex (overComplex U P) (overComplex U I) :=
  sectionsPre U a I ≫ sectionsComparison U P I

/-- The replacement comparison sends `z` to the family `a|U ≫ z` in every degree. -/
theorem replacementComparison_f_v (U : C)
    {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ)
    (z : (sectionsComplex U F I).X n) (p q : ℤ) (hpq : p + n = q) :
    ((replacementComparison U a I).f n z).v p q hpq =
      (a.f p).over U ≫ (sectionsCochain U F I n z).v p q hpq := by
  change ((sectionFunctor (O := O) U).map
      ((modelPre a I).f n ≫
        Limits.Pi.π (CochainComplex.InternalHom.family P I n) p)).hom z ≫
      eqToHom (congrArg (overComplex U I).X hpq) =
    (a.f p).over U ≫
      (((sectionFunctor (O := O) U).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z ≫
          eqToHom (congrArg (overComplex U I).X hpq))
  rw [modelPre_f_π]
  exact Category.assoc _ _ _

/-- The section comparison intertwines the augmentation map with actual Hom precomposition. -/
theorem replacementComparison_eq_precomp (U : C)
    {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    replacementComparison U a I = sectionsComparison U F I ≫
      CategoryTheory.CochainComplex.homComplexPrecomp
        (f := ((SheafOfModules.overFunctor.{max u v} (ringSheaf J O) U).mapHomologicalComplex
          (.up ℤ)).map a) (I := overComplex U I) := by
  ext n z
  apply _root_.CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  change ((replacementComparison U a I).f n z).v p q hpq =
    (CategoryTheory.CochainComplex.homComplexPrecompAddMonoidHom
      (f := ((SheafOfModules.overFunctor.{max u v} (ringSheaf J O) U).mapHomologicalComplex
        (.up ℤ)).map a) (I := overComplex U I) n
      ((sectionsComparison U F I).f n z)).v p q hpq
  rw [replacementComparison_f_v,
    CategoryTheory.CochainComplex.homComplexPrecompAddMonoidHom_v]
  rfl

/-- K-injectivity makes Hom precomposition by a quasi-isomorphism a quasi-isomorphism.
The homology map is checked against precomposition by the localized augmentation. -/
theorem homComplexPrecomp_quasiIso
    {A : Type*} [Category A] [Abelian A]
    {P F : CochainComplex A ℤ} (a : P ⟶ F) [QuasiIso a]
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    QuasiIso (CategoryTheory.CochainComplex.homComplexPrecomp (f := a) (I := I)) := by
  letI := HasDerivedCategory.standard A
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply (_root_.CochainComplex.Resolution.injectiveHomologyAddEquiv F I n).injective
    apply (cancel_epi (DerivedCategory.Q.map a)).mp
    rw [← _root_.CochainComplex.Resolution.injectiveHomologyAddEquiv_naturality_left a n x,
      ← _root_.CochainComplex.Resolution.injectiveHomologyAddEquiv_naturality_left a n y, h]
  · intro y
    obtain ⟨x, hx⟩ :=
      (_root_.CochainComplex.Resolution.injectiveHomologyAddEquiv F I n).surjective
        (inv (DerivedCategory.Q.map a) ≫
          _root_.CochainComplex.Resolution.injectiveHomologyAddEquiv P I n y)
    refine ⟨x,
      (_root_.CochainComplex.Resolution.injectiveHomologyAddEquiv P I n).injective ?_⟩
    rw [_root_.CochainComplex.Resolution.injectiveHomologyAddEquiv_naturality_left, hx,
      ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- The comparison along a specified quasi-isomorphism is a quasi-isomorphism on sections
when the target restricted to the slice is K-injective. -/
theorem replacementComparison_quasiIso (U : C)
    {P F : CochainComplex (ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) [QuasiIso a]
    (I : CochainComplex (ringedSiteModuleCategory J O) ℤ)
    [_root_.CochainComplex.IsKInjective (overComplex U I)] :
    QuasiIso (replacementComparison U a I) := by
  let G := SheafOfModules.overFunctor.{max u v} (ringSheaf J O) U
  letI : PreservesFiniteLimits G := by
    change PreservesFiniteLimits (SheafOfModules.Localization.restriction (ringSheaf J O) U)
    infer_instance
  letI : PreservesFiniteColimits G := by
    change PreservesFiniteColimits (SheafOfModules.Localization.restriction (ringSheaf J O) U)
    infer_instance
  let b : overComplex U P ⟶ overComplex U F := (G.mapHomologicalComplex (.up ℤ)).map a
  letI : QuasiIso b := by infer_instance
  letI := homComplexPrecomp_quasiIso b (overComplex U I)
  letI := sectionsComparison_isIso U F I
  rw [replacementComparison_eq_precomp]
  infer_instance

end ModelSections

/-- The displayed cell replacement of the source representative used by `obj`.
No model is selected from the proposition `obj_model`. -/
def flatSourceModel (L : max J O) : CochainComplex (ringedSiteModuleCategory J O) ℤ :=
  SheafOfModules.CellReplacement.model (DerivedCategory.Q.objPreimage L)

/-- The actual cell augmentation into the source representative of `obj`. -/
def flatSourceAugmentation (L : max J O) :
    flatSourceModel L ⟶ DerivedCategory.Q.objPreimage L :=
  SheafOfModules.CellReplacement.augmentation _

/-- The displayed source is K-flat, by the cell filtration. -/
theorem flatSourceModel_isKFlat [HasSheafify J AddCommGrpCat.{max u v}]
    (L : max J O) : (flatSourceModel L).IsKFlat :=
  SheafOfModules.RingedSite.CellReplacement.model_isKFlat _

/-- Exact sheafification proves invertibility of the specified cell augmentation. -/
theorem flatSourceAugmentation_quasiIso [HasSheafify J AddCommGrpCat.{max u v}]
    (L : max J O) : QuasiIso (flatSourceAugmentation L) :=
  SheafOfModules.CellReplacement.augmentation_quasiIso _

/-- The displayed source represents the original derived source, via its augmentation. -/
def flatSourceModelIso [HasSheafify J AddCommGrpCat.{max u v}]
    (L : max J O) :
    (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤ max J O).obj
      (flatSourceModel L) ≅ L := by
  exact Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (.up ℤ))
    (flatSourceAugmentation L) (flatSourceAugmentation_quasiIso L) ≪≫
      DerivedCategory.Q.objObjPreimageIso L

/-- The actual K-injective sheaf-Hom model obtained by replacing the source by cells. -/
def replacementModel (L M : max J O) : CochainComplex (ringedSiteModuleCategory J O) ℤ :=
  modelComplex (flatSourceModel L) (injectiveModel M)

/-- This specified model computes derived sections without a second replacement. -/
theorem replacementModel_isKInjective [HasSheafify J AddCommGrpCat.{max u v}]
    (L M : max J O) : (replacementModel L M).IsKInjective :=
  SheafOfModules.RingedSite.IHom.isKInjective_of_isKFlat (flatSourceModel_isKFlat L)

/-- The canonical comparison to the K-injective model is the image of actual
precomposition by the cell augmentation. Its inverse is unique. -/
def replacementModelIso [HasSheafify J AddCommGrpCat.{max u v}]
    (L M : max J O) :
    obj L M ≅ (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
      max J O).obj (replacementModel L M) := by
  letI := flatSourceAugmentation_quasiIso L
  exact Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ringedSiteModuleCategory J O) (.up ℤ))
    (modelPre (flatSourceAugmentation L) (injectiveModel M))
    (modelPre_quasiIso (flatSourceAugmentation L) (injectiveModel M))

/-- The forward comparison is fixed by the augmentation, not by an arbitrary iso. -/
@[simp]
theorem replacementModelIso_hom [HasSheafify J AddCommGrpCat.{max u v}]
    (L M : max J O) :
    (replacementModelIso L M).hom =
      DerivedCategory.Q.map (modelPre (flatSourceAugmentation L) (injectiveModel M)) := rfl

end RingedSite.Hom.ModuleDerived.InternalHom
