module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CellReplacement
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Relative

/-!
# Displayed cell models for complexes of sheaves of modules

The presheaf tower retains the original input and the augmentation given by the local cell
coordinates. Sheafification carries its actual terms, differentials and augmentation to sheaves.
Its increasing stage filtration attaches free cells with no new-component differential, which
is the filtration used to establish K-flatness over a commutative ring sheaf.
Over a general ring sheaf, relative flatness of the same stages and model is proved using
free tensor coordinates, the relative sheafification comparison, and sequential colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe w uC vC

namespace SheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (K : CochainComplex (SheafOfModules.{w} R) ℤ)

/-- The original underlying presheaf complex. -/
def underlying : CochainComplex (PresheafOfModules.{w} R.obj) ℤ :=
  ((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The original attaching tower, built from the local cycle and boundary coordinates. -/
def presheafModel : CochainComplex (PresheafOfModules.{w} R.obj) ℤ :=
  PresheafOfModules.CellReplacement.replacement (underlying K)

/-- Its specified presheaf augmentation to the original input. -/
def presheafAugmentation : presheafModel K ⟶ underlying K :=
  PresheafOfModules.CellReplacement.augmentation (underlying K)

/-- An actual sheafified term of the displayed tower's colimit. -/
def modelTerm (n : ℤ) : SheafOfModules.{w} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj ((presheafModel K).X n)

/-- The differential is the sheafification of the original attaching differential. -/
def modelDifferential (n : ℤ) : modelTerm K n ⟶ modelTerm K (n + 1) :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map ((presheafModel K).d n (n + 1))

/-- Sheafification preserves the square-zero equation of the specified differential. -/
theorem modelDifferential_sq (n : ℤ) :
    modelDifferential K n ≫ modelDifferential K (n + 1) = 0 := by
  dsimp only [modelDifferential, modelTerm]
  rw [← Functor.map_comp, (presheafModel K).d_comp_d, Functor.map_zero]
  rfl

/-- The actual global sheaf complex. -/
def model : CochainComplex (SheafOfModules.{w} R) ℤ :=
  CochainComplex.of (modelTerm K) (modelDifferential K) (modelDifferential_sq K)

/-- Each augmentation component is adjoint to the specified presheaf augmentation. -/
def augmentationTerm (n : ℤ) : modelTerm K n ⟶ K.X n :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv
    ((presheafModel K).X n) (K.X n)).symm ((presheafAugmentation K).f n)

/-- The actual augmentation to the original input complex. -/
def augmentation : model K ⟶ K where
  f := augmentationTerm K
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [model]
    rw [CochainComplex.of_d]
    exact ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right_square
      ((presheafModel K).d i (i + 1)) ((presheafAugmentation K).f (i + 1))
      ((presheafAugmentation K).f i) (K.d i (i + 1))
      ((presheafAugmentation K).comm i (i + 1)).symm).symm

/-- The adjunction recovers the original presheaf map on every term. -/
theorem augmentationTerm_adjoint (n : ℤ) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv
      ((presheafModel K).X n) (K.X n) (augmentationTerm K n) =
      (presheafAugmentation K).f n := Equiv.apply_symm_apply _ _

/-- Exact sheafification carries the specified cell augmentation to a quasi-isomorphism. -/
@[stacks 06YS "displayed cell augmentation"]
theorem augmentation_quasiIso [HasSheafify J AddCommGrpCat.{w}] :
    QuasiIso (augmentation K) := by
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  let e : model K ≅ (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (presheafModel K) :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      simp [model, modelTerm, modelDifferential, L]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  let c : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (underlying K) ⟶ K :=
    { f := fun n ↦ (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (K.X n)
      comm' := fun i j _ ↦
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.naturality
          (K.d i j)).symm }
  haveI : ∀ n, IsIso (c.f n) := fun n ↦
    (show IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app
      (K.X n)) from inferInstance)
  haveI : IsIso c := HomologicalComplex.Hom.isIso_of_components c
  haveI : QuasiIso (presheafAugmentation K) :=
    PresheafOfModules.CellReplacement.augmentation_quasiIso (underlying K)
  haveI : L.PreservesHomology := by dsimp only [L]; infer_instance
  haveI : L.Additive := Functor.additive_of_preserves_binary_products L
  haveI : QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (presheafAugmentation K)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (presheafAugmentation K) L
  have hfactor : e.hom ≫ (L.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (presheafAugmentation K) ≫ c = augmentation K := by
    ext n : 1
    change 𝟙 _ ≫ L.map ((presheafAugmentation K).f n) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (K.X n) =
      augmentationTerm K n
    rw [Category.id_comp]
    exact ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_counit
      _ _ _).symm
  rw [← hfactor]
  infer_instance

/-- Sheafify an actual finite stage, retaining its original differential and augmentation. -/
def stage (s : ℕ) : CochainComplex (SheafOfModules.{w} R) ℤ :=
  ((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (PresheafOfModules.CellReplacement.stage (underlying K) s).complex

/-- The stage inclusion is the sheafification of the actual old-summand inclusion. -/
def stageMap (s : ℕ) : stage K s ⟶ stage K (s + 1) :=
  ((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (PresheafOfModules.CellReplacement.transition (underlying K) s)

/-- The displayed sheaf tower is the image of the actual presheaf tower. -/
def stageDiagram : ℕ ⥤ CochainComplex (SheafOfModules.{w} R) ℤ :=
  PresheafOfModules.CellReplacement.diagram (underlying K) ⋙
    (PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- Sheafification commutes with the displayed colimit. The first comparison has identity
components, and the second is the canonical preservation comparison for this left adjoint. -/
def modelColimitIso : model K ≅ colimit (stageDiagram K) := by
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  letI : PreservesColimitsOfShape ℕ (L.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦ by
      change PreservesColimitsOfShape ℕ
        (HomologicalComplex.eval (PresheafOfModules.{w} R.obj) (ComplexShape.up ℤ) n ⋙ L)
      exact comp_preservesColimitsOfShape _ _)
  let e : model K ≅ (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (presheafModel K) :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      simp [model, modelTerm, modelDifferential, L]
      )
  exact e ≪≫ preservesColimitIso (L.mapHomologicalComplex (ComplexShape.up ℤ))
    (PresheafOfModules.CellReplacement.diagram (underlying K))

/-- The new free cells at a stage, with zero differential. The attaching differential takes
values in the old summand, so these are the actual quotient terms of the stage inclusion. -/
def stageLayer (s : ℕ) : CochainComplex (SheafOfModules.{w} R) ℤ :=
  CochainComplex.of
    (fun n ↦ (PresheafOfModules.sheafification (𝟙 R.obj)).obj
      (PresheafOfModules.CellReplacement.freeCells
        (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation n))
    (fun _ ↦ 0) (fun _ ↦ by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Projection onto the new cells is a complex map, although their inclusion need not be. -/
def stageProjection (s : ℕ) : stage K (s + 1) ⟶ stageLayer K s where
  f _ := (PresheafOfModules.sheafification (𝟙 R.obj)).map biprod.snd
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [stageLayer, stage, Functor.mapHomologicalComplex_obj_d,
      PresheafOfModules.CellReplacement.stage, PresheafOfModules.CellReplacement.Stage.next]
    rw [CochainComplex.of_d]
    rw [Functor.mapHomologicalComplex_obj_d]
    dsimp only [PresheafOfModules.CellReplacement.nextComplex]
    rw [CochainComplex.of_d]
    change (PresheafOfModules.sheafification (𝟙 R.obj)).map biprod.snd ≫ 0 =
      (PresheafOfModules.sheafification (𝟙 R.obj)).map
        (PresheafOfModules.CellReplacement.nextDifferential
          (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation i) ≫
        (PresheafOfModules.sheafification (𝟙 R.obj)).map biprod.snd
    rw [comp_zero, ← Functor.map_comp]
    have hd : PresheafOfModules.CellReplacement.nextDifferential
        (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation i ≫
        biprod.snd = 0 := by
      apply biprod.hom_ext' <;>
        simp [PresheafOfModules.CellReplacement.nextDifferential]
    rw [hd, Functor.map_zero]

/-- The actual short complex of old stage, attached stage, and new-cell layer in one degree. -/
def stageTermSequence (s : ℕ) (n : ℤ) : ShortComplex (SheafOfModules.{w} R) :=
  ShortComplex.mk ((stageMap K s).f n) ((stageProjection K s).f n) (by
    change (PresheafOfModules.sheafification (𝟙 R.obj)).map biprod.inl ≫
      (PresheafOfModules.sheafification (𝟙 R.obj)).map biprod.snd = 0
    rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero])

set_option backward.isDefEq.respectTransparency false in
/-- The splitting maps are sheafifications of the literal old projection and new inclusion. -/
def stageTermSplitting [HasSheafify J AddCommGrpCat.{w}] (s : ℕ) (n : ℤ) :
    (stageTermSequence K s n).Splitting := by
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  refine
    { r := L.map biprod.fst
      s := L.map biprod.inr
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · change L.map biprod.inl ≫ L.map biprod.fst = 𝟙 _
    rw [← L.map_comp, biprod.inl_fst, L.map_id]
  · change L.map biprod.inr ≫ L.map biprod.snd = 𝟙 _
    rw [← L.map_comp, biprod.inr_snd, L.map_id]
  · change L.map biprod.fst ≫ L.map biprod.inl +
      L.map biprod.snd ≫ L.map biprod.inr = 𝟙 _
    rw [← L.map_comp, ← L.map_comp, ← L.map_add, biprod.total, L.map_id]
    rfl

/-- In particular each displayed stage inclusion has its actual split short exact sequence. -/
theorem stageTermSequence_shortExact [HasSheafify J AddCommGrpCat.{w}] (s : ℕ) (n : ℤ) :
    (stageTermSequence K s n).ShortExact :=
  (stageTermSplitting K s n).shortExact

set_option backward.isDefEq.respectTransparency false in
/-- The actual presheaf stage terms have free sections, by induction on the displayed
old/new biproduct. This does not assert that sections of their sheafifications are free. -/
theorem stage_obj_free (s : ℕ) (n : ℤ) (U : Cᵒᵖ) :
    Module.Free (R.obj.obj U)
      (((PresheafOfModules.CellReplacement.stage (underlying K) s).complex.X n).obj U) := by
  induction s with
  | zero =>
      let E := HomologicalComplex.eval (PresheafOfModules.{w} R.obj) (ComplexShape.up ℤ) n ⋙
        PresheafOfModules.evaluation R.obj U
      letI : Subsingleton ((E.obj 0) : ModuleCat (R.obj.obj U)) :=
        ModuleCat.subsingleton_of_isZero (E.map_isZero (isZero_zero _))
      change Module.Free (R.obj.obj U) (E.obj 0)
      infer_instance
  | succ s ih =>
      let P := (PresheafOfModules.CellReplacement.stage (underlying K) s).complex.X n
      let Q := PresheafOfModules.CellReplacement.freeCells
        (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation n
      letI : Module.Free (R.obj.obj U) (P.obj U) := ih
      letI : Module.Free (R.obj.obj U) (Q.obj U) := by
        change Module.Free (R.obj.obj U)
          (((PresheafOfModules.CellReplacement.cells
            (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation n).obj U)
              →₀ R.obj.obj U)
        infer_instance
      letI : PreservesBinaryBiproducts (PresheafOfModules.evaluation.{w} R.obj U) :=
        preservesBinaryBiproducts_of_preservesBinaryCoproducts _
      letI : PreservesBinaryBiproduct P Q (PresheafOfModules.evaluation.{w} R.obj U) :=
        PreservesBinaryBiproducts.preserves
      let e := (PresheafOfModules.evaluation.{w} R.obj U).mapBiprod P Q ≪≫
        ModuleCat.biprodIsoProd (P.obj U) (Q.obj U)
      exact Module.Free.of_equiv e.symm.toLinearEquiv

end SheafOfModules.CellReplacement


namespace SheafOfModules.RingedSite.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}
variable (K : CochainComplex (ringedSiteModuleCategory.{uC, vC, w, w} J O) ℤ)

private theorem presheaf_exactSequentialColimits :
    HasExactColimitsOfShape ℕ (PresheafOfModules.{w} (ringSheaf J O).obj) := by
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{w} := AB5OfSize_of_univLE.{0, 0, w, w} _
  let F := PresheafOfModules.toPresheaf (ringSheaf J O).obj
  letI : F.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms F
  letI : ReflectsFiniteLimits F := reflectsFiniteLimits_of_reflectsIsomorphisms F
  exact HasExactColimitsOfShape.domain_of_functor ℕ F

/-- Exactness of the sequential colimits used by the actual cell tower follows from exact
pointwise colimits and the exact reflective sheafification adjunction. -/
theorem exactSequentialColimits :
    HasExactColimitsOfShape ℕ (ringedSiteModuleCategory.{uC, vC, w, w} J O) := by
  letI := presheaf_exactSequentialColimits (J := J) (O := O)
  exact (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).hasExactColimitsOfShape ℕ

private theorem flat_sequentialColimit
    (F : ℕ ⥤ ringedSiteModuleCategory.{uC, vC, w, w} J O)
    (hF : ∀ s, CategoryTheory.MonoidalCategory.IsFlat (F.obj s)) :
    CategoryTheory.MonoidalCategory.IsFlat (colimit F) := by
  let A := ringedSiteModuleCategory.{uC, vC, w, w} J O
  let T := F ⋙ CategoryTheory.MonoidalCategory.tensoringRight A
  letI := exactSequentialColimits (J := J) (O := O)
  letI : PreservesColimit F (CategoryTheory.MonoidalCategory.tensoringRight A) :=
    preservesColimit_of_evaluation _ _ (fun X ↦
      (show PreservesColimit F (CategoryTheory.MonoidalCategory.tensorLeft X) from inferInstance))
  let e := preservesColimitIso (CategoryTheory.MonoidalCategory.tensoringRight A) F ≪≫
    colimitIsoFlipCompColim T
  letI : PreservesFiniteLimits T.flip :=
    ⟨fun I _ _ ↦ preservesLimitsOfShape_of_evaluation T.flip I (fun s ↦ by
      letI := hF s
      change PreservesLimitsOfShape I (CategoryTheory.MonoidalCategory.tensorRight (F.obj s))
      infer_instance)⟩
  letI : PreservesFiniteLimits (T.flip ⋙ colim) := comp_preservesFiniteLimits _ _
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance :
      PreservesFiniteColimits (CategoryTheory.MonoidalCategory.tensorRight (colimit F)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.MonoidalCategory in
/-- Exact monoidal sheafification sends a sectionwise-flat module presheaf to a flat sheaf.
The comparison uses the actual reflective counit and the monoidal structure of sheafification. -/
private theorem sheafification_isFlat
    (P : PresheafOfModules.{w} (ringSheaf J O).obj)
    (hflat : ∀ U : C, Module.Flat (O.obj.obj (Opposite.op U)) (P.obj (Opposite.op U))) :
    CategoryTheory.MonoidalCategory.IsFlat
      ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj P) := by
  letI : Presheaf.IsLocallyInjective J (𝟙 (ringSheaf J O).obj) :=
    Presheaf.isLocallyInjective_of_injective J _ (fun _ ↦ Function.injective_id)
  letI : Presheaf.IsLocallySurjective J (𝟙 (ringSheaf J O).obj) :=
    Presheaf.isLocallySurjective_of_surjective J _ (fun _ ↦ Function.surjective_id)
  letI : (PresheafOfModules.sheafification.{w} (𝟙 (ringSheaf J O).obj)).Monoidal :=
    Tensor.sheafificationMonoidal O
  letI : PreservesFiniteLimits (tensorRight P) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _
      (fun (U : Cᵒᵖ) ↦ by
        letI := hflat U.unop
        exact isLimitOfPreserves
          (tensorRight (show ModuleCat (O.obj.obj U) from P.obj U))
          (isLimitOfPreserves (PresheafOfModules.evaluation _ U) hc))⟩⟩⟩⟩
  let L := PresheafOfModules.sheafification.{w} (𝟙 (ringSheaf J O).obj)
  let R := SheafOfModules.forget (ringSheaf J O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : PreservesFiniteLimits (R ⋙ tensorRight P) := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits ((R ⋙ tensorRight P) ⋙ L) := comp_preservesFiniteLimits _ _
  let e : tensorRight (L.obj P) ≅ (R ⋙ tensorRight P) ⋙ L :=
    (tensorRight (L.obj P)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight (asIso adj.counit).symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L P) ≪≫
      (Functor.associator R (tensorRight P) L).symm
  change CategoryTheory.MonoidalCategory.IsFlat (L.obj P)
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance : PreservesFiniteColimits (tensorRight (L.obj P)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every stage term is flat: it is a finite iterative direct sum of the sheafified free cells.
The statement uses the canonical tensor structure over the commutative ring sheaf. -/
theorem stage_termwiseFlat (s : ℕ) :
    HomologicalComplex.IsTermwiseFlat (SheafOfModules.CellReplacement.stage K s) := by
  intro n
  apply sheafification_isFlat
  intro U
  letI : Module.Free (O.obj.obj (Opposite.op U))
      (((PresheafOfModules.CellReplacement.stage
        (SheafOfModules.CellReplacement.underlying K) s).complex.X n).obj (Opposite.op U)) :=
    SheafOfModules.CellReplacement.stage_obj_free K s n (Opposite.op U)
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each stage is K-flat. Its attaching filtration has zero-differential quotients consisting
of shifted flat free-cell sheaves; the differential of a new cell lands in the previous stage. -/
theorem stage_isKFlat (s : ℕ) :
    (SheafOfModules.CellReplacement.stage K s).IsKFlat := by
  letI := exactSequentialColimits (J := J) (O := O)
  letI : HasFiniteBiproducts (ringedSiteModuleCategory.{uC, vC, w, w} J O) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  letI : CountableAB4 (ringedSiteModuleCategory.{uC, vC, w, w} J O) :=
    CountableAB4.of_countableAB5 _
  induction s with
  | zero =>
      intro M _ hM
      apply HomologicalComplex.acyclic_of_isZero
      rw [IsZero.iff_id_eq_zero]
      ext n : 1
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      have hz : IsZero ((SheafOfModules.CellReplacement.stage K 0).X q) :=
        (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map_isZero
          ((HomologicalComplex.eval (PresheafOfModules.{w} (ringSheaf J O).obj)
            (ComplexShape.up ℤ) q).map_isZero (isZero_zero _))
      exact ((CategoryTheory.MonoidalCategory.tensorLeft (M.X p)).map_isZero hz).eq_of_src _ _
  | succ s ih =>
      let S := ShortComplex.mk (SheafOfModules.CellReplacement.stageMap K s)
        (SheafOfModules.CellReplacement.stageProjection K s) (by
          ext n : 1
          exact (SheafOfModules.CellReplacement.stageTermSequence K s n).zero)
      apply CochainComplex.IsKFlat.obj₂_of_degreewiseSplitting S
        (SheafOfModules.CellReplacement.stageTermSplitting K s) ih
      change (CategoryTheory.GradedObject.zeroDifferential
        (fun n ↦ (SheafOfModules.CellReplacement.stageLayer K s).X n)).IsKFlat
      apply CochainComplex.IsKFlat.zeroDifferential
      intro n
      apply sheafification_isFlat
      intro U
      change Module.Flat (O.obj.obj (Opposite.op U))
        (((PresheafOfModules.CellReplacement.cells
          (PresheafOfModules.CellReplacement.stage
            (SheafOfModules.CellReplacement.underlying K) s).augmentation n).obj
              (Opposite.op U)) →₀ O.obj.obj (Opposite.op U))
      infer_instance

/-- The displayed cell model is termwise flat: its terms are the filtered colimits of the
flat stage terms under the specified split inclusions. -/
@[stacks 06YS "displayed flat-term model"]
theorem model_termwiseFlat :
    HomologicalComplex.IsTermwiseFlat (SheafOfModules.CellReplacement.model K) := by
  intro n
  let E := HomologicalComplex.eval (ringedSiteModuleCategory.{uC, vC, w, w} J O)
    (ComplexShape.up ℤ) n
  let F := SheafOfModules.CellReplacement.stageDiagram K
  let e := E.mapIso (SheafOfModules.CellReplacement.modelColimitIso K) ≪≫
    preservesColimitIso E F
  exact CategoryTheory.MonoidalCategory.IsFlat.ofIso
    (flat_sequentialColimit (F ⋙ E) (fun s ↦ stage_termwiseFlat K s n)) e.symm

/-- The increasing displayed filtration makes the actual model K-flat. Filtered colimits
commute with the tensor totalizations and are exact on module sheaves. -/
@[stacks 06YS "displayed K-flat model"]
theorem model_isKFlat :
    (SheafOfModules.CellReplacement.model K).IsKFlat := by
  letI := exactSequentialColimits (J := J) (O := O)
  exact CochainComplex.IsKFlat.of_iso (CochainComplex.IsKFlat.colimit_of_exact
    (SheafOfModules.CellReplacement.stageDiagram K) (fun s ↦ stage_isKFlat K s))
    (SheafOfModules.CellReplacement.modelColimitIso K).symm

end SheafOfModules.RingedSite.CellReplacement

namespace SheafOfModules.RingedSite.Tensor.Relative

open Noncommutative

universe z

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{z}]

/-- The injectivity criterion for flatness of a left module over a possibly noncommutative
ring sheaf, using the canonical right-left tensor with values in additive sheaves. -/
def IsRelativelyFlat (N : LeftModule.{uC, vC, w, z} R) : Prop :=
  ∀ {M M' : RightModule.{uC, vC, w, z} R} (f : M ⟶ M') [Mono f],
    Mono ((bifunctor R).map (X := (M, N)) (Y := (M', N)) (f, 𝟙 N))

variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise injectivity of the actual relative tensor maps descends through module
sheafification, using the specified right-factor comparison. -/
theorem sheafification_isRelativelyFlat_of_injective
    (P : PresheafOfModules.{z} R.obj)
    (hP : ∀ (U : Cᵒᵖ) {M M' : ModuleCat.{z} (R.obj.obj U)ᵐᵒᵖ}
      (f : M ⟶ M') [Mono f], Function.Injective
        (map (RingHom.id (R.obj.obj U)) f.hom.toAddMonoidHom
          (AddMonoidHom.id (P.obj U)) (fun a m ↦ f.hom.map_smul (MulOpposite.op a) m)
          (fun _ _ ↦ rfl))) :
    IsRelativelyFlat R ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P) := by
  intro M M' f hf
  letI : Mono f := hf
  haveI : Mono f.val := inferInstanceAs
    (Mono ((SheafOfModules.forget (oppositeSheaf R)).map f))
  let g := presheafMap R.obj f.val (𝟙 P)
  haveI : Mono g := by
    haveI (U : Cᵒᵖ) : Mono (g.app U) := by
      apply ConcreteCategory.mono_of_injective
      have hfU : Mono (f.val.app U) := (ModuleCat.mono_iff_injective _).mpr
        (PresheafOfModules.injective_of_mono f.val U)
      exact @hP U _ _ (f.val.app U) hfU
    exact NatTrans.mono_of_mono_app g
  haveI : Presheaf.IsLocallyInjective J g :=
    Presheaf.isLocallyInjective_of_injective J g
      (fun U ↦ (AddCommGrpCat.mono_iff_injective (g.app U)).mp inferInstance)
  haveI : Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{z}).map g) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J g).mpr inferInstance
  haveI : Mono ((presheafToSheaf J AddCommGrpCat.{z}).map g) :=
    Sheaf.mono_of_isLocallyInjective _
  let a := relativeTensorSheafificationRightMap R M.val P
  let b := relativeTensorSheafificationRightMap R M'.val P
  let t := (bifunctor R).map
    (X := (M, (PresheafOfModules.sheafification (𝟙 R.obj)).obj P))
    (Y := (M', (PresheafOfModules.sheafification (𝟙 R.obj)).obj P))
    (f, 𝟙 _)
  haveI : IsIso a := relativeTensorSheafificationRightMap_isIso R M.val P
  haveI : IsIso b := relativeTensorSheafificationRightMap_isIso R M'.val P
  have h : a ≫ t = (presheafToSheaf J AddCommGrpCat.{z}).map g ≫ b := by
    dsimp only [a, b, t, g, relativeTensorSheafificationRightMap, bifunctor]
    rw [← Functor.map_comp, ← Functor.map_comp, ← presheafMap_comp, ← presheafMap_comp]
    simp
  haveI : Mono (a ≫ t) := by
    rw [h]
    infer_instance
  exact (mono_comp_iff_of_isIso a t).mp inferInstance

/-- The explicit free tensor coordinates verify the sectionwise injectivity criterion. -/
theorem sheafification_isRelativelyFlat_of_free
    (P : PresheafOfModules.{z} R.obj)
    (hP : ∀ U : Cᵒᵖ, Module.Free (R.obj.obj U) (P.obj U)) :
    IsRelativelyFlat R ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P) := by
  apply sheafification_isRelativelyFlat_of_injective
  intro U M M' f hf
  letI := hP U
  exact Module.Bimodule.RelativeTensor.injective_of_free_left f.hom
    ((ModuleCat.mono_iff_injective f).mp hf) _ (fun _ _ ↦ rfl)

section ModuleColimits

variable (A : Type w) [Ring A] (M : Type z) [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- Relative tensor with a fixed right module, in the left-module variable. -/
def moduleTensor : ModuleCat.{z} A ⥤ AddCommGrpCat.{z} where
  obj N := AddCommGrpCat.of (Product A M N)
  map g := AddCommGrpCat.ofHom (map (RingHom.id A) (AddMonoidHom.id M)
    g.hom.toAddMonoidHom (fun _ _ ↦ rfl) (fun a n ↦ g.hom.map_smul a n))
  map_id N := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl

/-- The left action on additive homomorphisms is precomposition by the right action. -/
abbrev moduleHomModule (Q : AddCommGrpCat.{z}) : Module A (M →+ Q) where
  smul a h := AddMonoidHom.mk' (fun m ↦ h (MulOpposite.op a • m))
    (fun m m' ↦ by rw [smul_add, map_add])
  one_smul h := by
    ext m
    change h (MulOpposite.op (1 : A) • m) = h m
    simp
  mul_smul a b h := by
    ext m
    change h (MulOpposite.op (a * b) • m) =
      h (MulOpposite.op b • (MulOpposite.op a • m))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero a := by ext m; rfl
  smul_add a h k := by ext m; rfl
  add_smul a b h := by
    ext m
    change h (MulOpposite.op (a + b) • m) =
      h (MulOpposite.op a • m) + h (MulOpposite.op b • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul h := by
    ext m
    change h (MulOpposite.op (0 : A) • m) = 0
    simp

/-- The additive Hom module with its explicit precomposition action. -/
abbrev moduleHomObj (Q : AddCommGrpCat.{z}) : ModuleCat.{z} A :=
  letI := moduleHomModule A M Q
  ModuleCat.of A (M →+ Q)

/-- Postcomposition on the explicit Hom modules. -/
abbrev moduleHom : AddCommGrpCat.{z} ⥤ ModuleCat.{z} A where
  obj := moduleHomObj A M
  map {X Y} h := by
    letI := moduleHomModule A M X
    letI := moduleHomModule A M Y
    exact ModuleCat.ofHom
      { toFun := fun g ↦ h.hom.comp g
        map_add' := by intro g g'; ext m; exact h.hom.map_add _ _
        map_smul' := by intros; ext m; rfl }
  map_id Q := by ext g m; rfl
  map_comp h k := by ext g m; rfl

/-- Currying a balanced map gives an actual left-linear map into the Hom module. -/
def moduleCurry (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A M).obj N ⟶ Q) : N ⟶ (moduleHom A M).obj Q := by
  letI := moduleHomModule A M Q
  exact ModuleCat.ofHom
    { toFun := fun n ↦ AddMonoidHom.mk'
        (fun m ↦ h (tmul A M N m n)) (fun m m' ↦ by
          exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulLeft
            (R := ℤ) (A := A) n).map_add m m')).trans (h.hom.map_add _ _))
      map_add' := by
        intro n n'
        ext m
        exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulRight
          (R := ℤ) (A := A) m).map_add n n')).trans (h.hom.map_add _ _)
      map_smul' := by
        intro a n
        ext m
        exact congrArg h (balance a m n).symm }

/-- The biadditive pairing obtained by evaluating a Hom-valued linear map. -/
def moduleUncurryPair (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) : M →ₗ[ℤ] N →ₗ[ℤ] Q := by
  letI := moduleHomModule A M Q
  let g' : N →ₗ[A] (M →+ Q) := g.hom
  exact LinearMap.mk₂ ℤ (fun m n ↦ g' n m)
    (fun m m' n ↦ (g' n).map_add m m')
    (fun c m n ↦ (g' n).map_zsmul c m)
    (fun m n n' ↦ congrArg (fun k : M →+ Q ↦ k m) (g'.map_add n n'))
    (fun c m n ↦ congrArg (fun k : M →+ Q ↦ k m) (map_zsmul g' c n))

/-- Evaluation descends through the balancing quotient. -/
def moduleUncurry (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) : (moduleTensor A M).obj N ⟶ Q := by
  letI := moduleHomModule A M Q
  let g' : N →ₗ[A] (M →+ Q) := g.hom
  exact AddCommGrpCat.ofHom (lift (moduleUncurryPair A M N Q g) (fun a m n ↦ by
    exact (congrArg (fun k : M →+ Q ↦ k m) (g'.map_smul a n)).symm)).toAddMonoidHom

@[simp] theorem moduleCurry_apply (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A M).obj N ⟶ Q) (n : N) (m : M) :
    moduleCurry A M N Q h n m = h (tmul A M N m n) := rfl

@[simp] theorem moduleUncurry_tmul (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) (m : M) (n : N) :
    moduleUncurry A M N Q g (tmul A M N m n) = g n m := rfl

/-- Relative tensor is a left adjoint, with both currying maps specified explicitly. -/
def moduleTensorAdjunction : moduleTensor A M ⊣ moduleHom A M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N Q ↦
        { toFun := moduleCurry A M N Q
          invFun := moduleUncurry A M N Q
          left_inv := by
            intro h
            apply AddCommGrpCat.hom_ext
            apply hom_ext
            intros
            rfl
          right_inv := by intro g; ext n m; rfl }
      homEquiv_naturality_left_symm := by
        intro N' N Q f g
        apply AddCommGrpCat.hom_ext
        apply hom_ext
        intros
        rfl
      homEquiv_naturality_right := by intros; ext n m; rfl }

variable {M' : Type z} [AddCommGroup M'] [Module Aᵐᵒᵖ M']

/-- A right-linear map induces a natural transformation of left-variable tensor functors. -/
def moduleTensorMap (f : M →ₗ[Aᵐᵒᵖ] M') : moduleTensor A M ⟶ moduleTensor A M' where
  app N := AddCommGrpCat.ofHom (map (RingHom.id A) f.toAddMonoidHom
    (AddMonoidHom.id N) (fun a m ↦ f.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl))
  naturality := by
    intro N N' g
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring a sequential colimit of free left modules preserves an injection of right
modules. The comparison is the colimit comparison for the explicit tensor-Hom adjunction. -/
theorem moduleTensorMap_injective_colimit
    (F : ℕ ⥤ ModuleCat.{z} A) (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ s, Module.Free A (F.obj s))
    (f : M →ₗ[Aᵐᵒᵖ] M') (hf : Function.Injective f) :
    Function.Injective ((moduleTensorMap A M f).app c.pt) := by
  letI : (moduleTensor A M).IsLeftAdjoint := (moduleTensorAdjunction A M).isLeftAdjoint
  letI : (moduleTensor A M').IsLeftAdjoint := (moduleTensorAdjunction A M').isLeftAdjoint
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{z} := AB5OfSize_of_univLE.{0, 0, z, z} _
  let α := Functor.whiskerLeft F (moduleTensorMap A M f)
  haveI (s : ℕ) : Mono (α.app s) := by
    apply ConcreteCategory.mono_of_injective
    letI := hF s
    exact Module.Bimodule.RelativeTensor.injective_of_free_left f hf
      (α.app s).hom (fun _ _ ↦ rfl)
  haveI : Mono α := NatTrans.mono_of_mono_app α
  let e := (isColimitOfPreserves (moduleTensor A M) hc).coconePointUniqueUpToIso
    (colimit.isColimit (F ⋙ moduleTensor A M))
  let e' := (isColimitOfPreserves (moduleTensor A M') hc).coconePointUniqueUpToIso
    (colimit.isColimit (F ⋙ moduleTensor A M'))
  have he (s : ℕ) : (moduleTensor A M).map (c.ι.app s) ≫ e.hom =
      colimit.ι (F ⋙ moduleTensor A M) s :=
    (isColimitOfPreserves (moduleTensor A M) hc).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) s
  have he' (s : ℕ) : (moduleTensor A M').map (c.ι.app s) ≫ e'.hom =
      colimit.ι (F ⋙ moduleTensor A M') s :=
    (isColimitOfPreserves (moduleTensor A M') hc).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) s
  have h : e.hom ≫ colim.map α = (moduleTensorMap A M f).app c.pt ≫ e'.hom := by
    apply (isColimitOfPreserves (moduleTensor A M) hc).hom_ext
    intro s
    change (moduleTensor A M).map (c.ι.app s) ≫ (e.hom ≫ colim.map α) =
      (moduleTensor A M).map (c.ι.app s) ≫ ((moduleTensorMap A M f).app c.pt ≫ e'.hom)
    calc
      _ = ((moduleTensor A M).map (c.ι.app s) ≫ e.hom) ≫ colim.map α :=
        (Category.assoc _ _ _).symm
      _ = colimit.ι (F ⋙ moduleTensor A M) s ≫ colim.map α :=
        congrArg (fun k ↦ k ≫ colim.map α) (he s)
      _ = α.app s ≫ colimit.ι (F ⋙ moduleTensor A M') s := colimit.ι_map α s
      _ = α.app s ≫ ((moduleTensor A M').map (c.ι.app s) ≫ e'.hom) :=
        congrArg (fun k ↦ α.app s ≫ k) (he' s).symm
      _ = (α.app s ≫ (moduleTensor A M').map (c.ι.app s)) ≫ e'.hom :=
        (Category.assoc _ _ _).symm
      _ = ((moduleTensor A M).map (c.ι.app s) ≫ (moduleTensorMap A M f).app c.pt) ≫ e'.hom :=
        congrArg (fun k ↦ k ≫ e'.hom) ((moduleTensorMap A M f).naturality (c.ι.app s)).symm
      _ = _ := Category.assoc _ _ _
  intro x y hxy
  apply (AddCommGrpCat.mono_iff_injective (e.hom ≫ colim.map α)).mp inferInstance
  exact (ConcreteCategory.congr_hom h x).trans
    ((congrArg e'.hom hxy).trans (ConcreteCategory.congr_hom h y).symm)

end ModuleColimits

end SheafOfModules.RingedSite.Tensor.Relative

namespace SheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (K : CochainComplex (SheafOfModules.{w} R) ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- Each actual stage term is relatively flat over the original general ring sheaf.
No commutative ring structure or externally supplied flat model is used. -/
theorem stage_isRelativelyFlat (s : ℕ) (n : ℤ) :
    RingedSite.Tensor.Relative.IsRelativelyFlat R ((stage K s).X n) := by
  apply RingedSite.Tensor.Relative.sheafification_isRelativelyFlat_of_free
  exact stage_obj_free K s n

set_option backward.isDefEq.respectTransparency false in
/-- The actual model terms are relatively flat. Before sheafification they are the
pointwise sequential colimits of the actual free stages, and the tensor-Hom adjunction
identifies their tensor maps with the colimits of the injective stage tensor maps. -/
theorem model_isRelativelyFlat (n : ℤ) :
    RingedSite.Tensor.Relative.IsRelativelyFlat R ((model K).X n) := by
  apply RingedSite.Tensor.Relative.sheafification_isRelativelyFlat_of_injective
  intro U M M' f hf
  let E := HomologicalComplex.eval (PresheafOfModules.{w} R.obj) (ComplexShape.up ℤ) n ⋙
    PresheafOfModules.evaluation R.obj U
  let F := PresheafOfModules.CellReplacement.diagram (underlying K)
  exact RingedSite.Tensor.Relative.moduleTensorMap_injective_colimit (R.obj.obj U) M
    (F ⋙ E) (E.mapCocone (colimit.cocone F))
    (isColimitOfPreserves E (colimit.isColimit F))
    (fun s ↦ stage_obj_free K s n U) f.hom ((ModuleCat.mono_iff_injective f).mp hf)

end SheafOfModules.CellReplacement

namespace SheafOfModules.RingedSite.Tensor.Relative.CoefficientChange

open SheafOfModules.RingedSite.Noncommutative

universe zL

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{max w zL}]

set_option backward.isDefEq.respectTransparency true in
/-- Relative flatness descends along coefficient lifting, using the explicit tensor comparison. -/
theorem isRelativelyFlat_inverse
    (N : LeftModule.{uC, vC, max w zL, max w zL} (CoefficientLift.ring.{uC, vC, w, zL} R))
    (hN : IsRelativelyFlat.{max w zL, uC, vC, max w zL} (CoefficientLift.ring.{uC, vC, w, zL} R) N) :
    IsRelativelyFlat.{w, uC, vC, max w zL} R
      ((CoefficientLift.equivalence.{uC, vC, w, zL} R).inverse.obj N) := by
  let E := CoefficientLift.equivalence.{uC, vC, w, zL} R
  let ER := (rightEquivalence.{uC, vC, w, zL} R).functor
  let T := bifunctor.{uC, vC, max w zL, max w zL} (CoefficientLift.ring.{uC, vC, w, zL} R)
  let eN := E.counitIso.app N
  let e (M : RightModule.{uC, vC, w, max w zL} R) :
      sheaf R M (E.inverse.obj N) ≅
        sheaf (CoefficientLift.ring.{uC, vC, w, zL} R) (ER.obj M) N :=
    sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N) ≪≫
      ((Functor.curry.obj T).obj (ER.obj M)).mapIso
        (X := E.functor.obj (E.inverse.obj N)) (Y := N) eN
  intro M M' f hf
  letI : ER.PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction
      (rightEquivalence.{uC, vC, w, zL} R).symm.toAdjunction
  have hm : Mono (ER.map f) := Functor.map_mono ER f
  have hNf := @hN (ER.obj M) (ER.obj M') (ER.map f) hm
  letI : Mono (T.map (X := (ER.obj M, N)) (Y := (ER.obj M', N)) (ER.map f, 𝟙 N)) := hNf
  have hraw := sheafIso_naturality.{uC, vC, w, zL} R M (E.inverse.obj N)
    (M' := M') (N' := E.inverse.obj N) f (𝟙 (E.inverse.obj N))
  have hn : (bifunctor.{uC, vC, w, max w zL} R).map
      (X := (M, E.inverse.obj N)) (Y := (M', E.inverse.obj N)) (f, 𝟙 (E.inverse.obj N)) ≫
        (sheafIso.{uC, vC, w, zL} R M' (E.inverse.obj N)).hom =
      (sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N)).hom ≫
        T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N)))
        (Y := (ER.obj M', E.functor.obj (E.inverse.obj N)))
        (ER.map f, 𝟙 (E.functor.obj (E.inverse.obj N))) := by
    exact hraw.trans
      (congrArg (fun g : E.functor.obj (E.inverse.obj N) ⟶ E.functor.obj (E.inverse.obj N) ↦ (sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N)).hom ≫ T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M', E.functor.obj (E.inverse.obj N))) (ER.map f, g))
        (E.functor.map_id (E.inverse.obj N)))
  have hc : T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N)))
        (Y := (ER.obj M', E.functor.obj (E.inverse.obj N)))
        (ER.map f, 𝟙 (E.functor.obj (E.inverse.obj N))) ≫
        T.map (X := (ER.obj M', E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M', N)) (𝟙 (ER.obj M'), eN.hom) =
      T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M, N)) (𝟙 (ER.obj M), eN.hom) ≫ T.map (X := (ER.obj M, N)) (Y := (ER.obj M', N)) (ER.map f, 𝟙 N) := by
    exact (((Functor.curry.obj T).map (ER.map f)).naturality eN.hom).symm
  have h : (bifunctor.{uC, vC, w, max w zL} R).map
      (X := (M, E.inverse.obj N)) (Y := (M', E.inverse.obj N)) (f, 𝟙 (E.inverse.obj N)) ≫ (e M').hom =
      (e M).hom ≫ T.map (X := (ER.obj M, N)) (Y := (ER.obj M', N)) (ER.map f, 𝟙 N) := by
    dsimp only [e, Iso.trans_hom, Functor.mapIso_hom]
    calc
      _ = ((bifunctor.{uC, vC, w, max w zL} R).map
      (X := (M, E.inverse.obj N)) (Y := (M', E.inverse.obj N)) (f, 𝟙 (E.inverse.obj N)) ≫
          (sheafIso.{uC, vC, w, zL} R M' (E.inverse.obj N)).hom) ≫ T.map (X := (ER.obj M', E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M', N)) (𝟙 (ER.obj M'), eN.hom) :=
        (Category.assoc _ _ _).symm
      _ = ((sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N)).hom ≫
          T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N)))
        (Y := (ER.obj M', E.functor.obj (E.inverse.obj N)))
        (ER.map f, 𝟙 (E.functor.obj (E.inverse.obj N)))) ≫
            T.map (X := (ER.obj M', E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M', N)) (𝟙 (ER.obj M'), eN.hom) := congrArg (fun g ↦ g ≫ _) hn
      _ = (sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N)).hom ≫
          (T.map (X := (ER.obj M, E.functor.obj (E.inverse.obj N))) (Y := (ER.obj M, N)) (𝟙 (ER.obj M), eN.hom) ≫ T.map (X := (ER.obj M, N)) (Y := (ER.obj M', N)) (ER.map f, 𝟙 N)) := by
        exact (Category.assoc _ _ _).trans
          (congrArg (fun k ↦ (sheafIso.{uC, vC, w, zL} R M (E.inverse.obj N)).hom ≫ k) hc)
      _ = _ := (Category.assoc _ _ _).symm
  have he : Mono (e M).hom :=
    @CategoryTheory.IsIso.mono_of_iso _ _ _ _ (e M).hom (e M).isIso_hom
  have hb : Mono ((e M).hom ≫ T.map (X := (ER.obj M, N))
      (Y := (ER.obj M', N)) (ER.map f, 𝟙 N)) := mono_comp' he hNf
  have ha : Mono ((bifunctor.{uC, vC, w, max w zL} R).map
      (X := (M, E.inverse.obj N)) (Y := (M', E.inverse.obj N))
        (f, 𝟙 (E.inverse.obj N)) ≫ (e M').hom) := h.symm ▸ hb
  exact @mono_of_mono _ _ _ _ _
    ((bifunctor.{uC, vC, w, max w zL} R).map
      (X := (M, E.inverse.obj N)) (Y := (M', E.inverse.obj N))
        (f, 𝟙 (E.inverse.obj N))) (e M').hom ha

end SheafOfModules.RingedSite.Tensor.Relative.CoefficientChange
