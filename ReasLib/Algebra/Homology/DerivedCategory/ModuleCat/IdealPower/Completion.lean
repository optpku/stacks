module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.HomotopyLimit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.CategoryTheory.Preadditive.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion from ideal-power quotient towers

This leaf owns the canonical maps from a derived module to the quotient-tensor stages and the
property that a morphism presents the corresponding derived-limit comparison.  Over a Noetherian
ring, a functor equipped with these comparisons is a left adjoint to the inclusion of
derived-complete objects.

@stack 0922
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace CategoryTheory.DerivedCategory.IdealPower

variable {A : Type u} [CommRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)

/-- The quotient map from the regular degree-zero module to the `n`th positive ideal-power
quotient stage. -/
@[stacks 0922 "regular module to an ideal-power quotient stage"]
abbrev quotientMap (I : Ideal A) (n : ℕ) :
    ModuleCat.single0 (ModuleCat.of A A) ⟶ stage I n :=
  ModuleCat.single0Functor.map
    (ModuleCat.ofHom
      (Submodule.mkQ ((I ^ (n + 1)) • (⊤ : Submodule A A))))

/-- The canonical map from `K` to the `n`th stage
`(A ⧸ I ^ (n + 1))[0] ⊗ᴸ K` of the ideal-power quotient tensor tower. -/
@[stacks 0922 "derived ideal-power completion stage map"]
noncomputable def toStage (I : Ideal A) (K : DMod) (n : ℕ) :
    K ⟶ (tensorSystem I K).obj (op n) :=
  (ModuleCat.DerivedAction.fixedRightActionIso K).inv ≫
    (derivedTensorProduct K).map (quotientMap I n)

/-- The canonical maps to ideal-power quotient tensor stages are compatible with successor
transitions in the inverse system. -/
@[stacks 0922 "compatibility of ideal-power completion stage maps"]
theorem toStage_comp_stepMap (I : Ideal A) (K : DMod) (n : ℕ) :
    toStage I K (n + 1) ≫ (tensorSystem I K).stepMap n = toStage I K n := by
  unfold toStage
  rw [tensorSystem_stepMap, Category.assoc, ← Functor.map_comp]
  congr 1
  unfold quotientMap step
  rw [← Functor.map_comp]
  congr 1

/-!
## A strict quotient model

Apply termwise completion to the specified semi-free replacement. The quotient tower is
surjective in every degree, so its ordinary inverse limit computes its homotopy limit. This
construction uses neither a choice of a completion object nor derived tensor on sequential
module systems. Its projections are the literal inverse-limit projections.
-/
namespace QuotientModel

local notation "CMod" => CochainComplex (ModuleCat A) ℤ

/-- The module functor of positive ideal-power quotients is additive. -/
instance quotient_additive (I : Ideal A) : (Ideal.PowerQuotient.positiveFunctor I).Additive where
  map_add := by
    intro M N f g
    ext n x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I ^ (n.unop + 1) • (⊤ : Submodule A M)) x
    rfl

/-- Completion of modules, with the positive quotient tower as its actual limit diagram. -/
def moduleFunctor (I : Ideal A) : ModuleCat A ⥤ ModuleCat A :=
  Ideal.PowerQuotient.positiveFunctor I ⋙ lim

instance moduleFunctor_additive (I : Ideal A) : (moduleFunctor I).Additive := by
  unfold moduleFunctor
  infer_instance

/-- The quotient functor at a specified positive exponent. -/
abbrev moduleStage (I : Ideal A) (n : ℕ) : ModuleCat A ⥤ ModuleCat A :=
  Ideal.PowerQuotient.positiveFunctor I ⋙ (evaluation ℕᵒᵖ (ModuleCat A)).obj (op n)

/-- The actual successor quotient map, natural in the module. -/
def moduleStep (I : Ideal A) (n : ℕ) : moduleStage I (n + 1) ⟶ moduleStage I n where
  app M := Ideal.PowerQuotient.positiveStep I M n
  naturality M N f := (Ideal.PowerQuotient.positiveMapApp_naturality I f n).symm

/-- The quotient maps, before taking any limit. -/
def moduleToStage (I : Ideal A) (n : ℕ) : 𝟭 (ModuleCat A) ⟶ moduleStage I n where
  app M := ModuleCat.ofHom (Submodule.mkQ (I ^ (n + 1) • (⊤ : Submodule A M)))
  naturality M N f := by
    ext x
    rfl

/-- The strict cone from a module to all its positive ideal-power quotients. -/
abbrev moduleCone (I : Ideal A) (M : ModuleCat A) :
    Cone (Ideal.PowerQuotient.positiveSystem I M) where
  pt := M
  π :=
    { app := fun n => (moduleToStage I n.unop).app M
      naturality := by
        intro n m f
        ext x
        rfl }

/-- The module completion map induced by the strict quotient cone. -/
def moduleUnit (I : Ideal A) : 𝟭 (ModuleCat A) ⟶ moduleFunctor I where
  app M := limit.lift _ (moduleCone I M)
  naturality M N f := by
    apply limit.hom_ext
    intro n
    change (f ≫ limit.lift _ (moduleCone I N)) ≫ limit.π _ n =
      (limit.lift _ (moduleCone I M) ≫ limMap (Ideal.PowerQuotient.positiveMap I f)) ≫
        limit.π _ n
    rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π,
      ← Category.assoc, limit.lift_π]
    exact (moduleToStage I n.unop).naturality f

/-- The actual inverse-limit projection, natural in the module. -/
def moduleProjection (I : Ideal A) (n : ℕ) : moduleFunctor I ⟶ moduleStage I n where
  app M := limit.π (Ideal.PowerQuotient.positiveSystem I M) (op n)
  naturality M N f := by
    exact limMap_π (Ideal.PowerQuotient.positiveMap I f) (op n)

@[reassoc (attr := simp)]
theorem moduleUnit_projection (I : Ideal A) (M : ModuleCat A) (n : ℕ) :
    (moduleUnit I).app M ≫ (moduleProjection I n).app M =
      (moduleToStage I n).app M :=
  limit.lift_π (moduleCone I M) (op n)

/-- Termwise completion of the functorial semi-free replacement. -/
def complexFunctor (I : Ideal A) : CMod ⥤ CMod :=
  ModuleCat.CellReplacement.functor A ⋙ (moduleFunctor I).mapHomologicalComplex (.up ℤ)

/-- The actual quotient complex at exponent `n + 1`, of the same replacement at every stage. -/
def complexStage (I : Ideal A) (n : ℕ) : CMod ⥤ CMod :=
  ModuleCat.CellReplacement.functor A ⋙ (moduleStage I n).mapHomologicalComplex (.up ℤ)

/-- Literal projections of the termwise inverse limit of quotient complexes. -/
def complexProjection (I : Ideal A) (n : ℕ) : complexFunctor I ⟶ complexStage I n :=
  Functor.whiskerLeft (ModuleCat.CellReplacement.functor A)
    ((moduleProjection I n).mapHomologicalComplex (.up ℤ))

/-- Successor transition of the strict quotient-complex model. -/
def complexStep (I : Ideal A) (n : ℕ) : complexStage I (n + 1) ⟶ complexStage I n :=
  Functor.whiskerLeft (ModuleCat.CellReplacement.functor A)
    ((moduleStep I n).mapHomologicalComplex (.up ℤ))

/-- The cochain tower uses a single functorial replacement for all positive exponents. -/
def complexSystem (I : Ideal A) (M : CMod) : SequentialInverseSystem CMod :=
  Functor.ofOpSequence (X := fun n => (complexStage I n).obj M)
    (fun n => (complexStep I n).app M)

/-- The strict inverse-limit projections commute with the specified successor transitions. -/
@[reassoc]
theorem complexProjection_step (I : Ideal A) (M : CMod) (n : ℕ) :
    (complexProjection I (n + 1)).app M ≫ (complexStep I n).app M =
      (complexProjection I n).app M := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact limit.w (Ideal.PowerQuotient.positiveSystem I
    ((ModuleCat.CellReplacement.replacement M).X i)) (homOfLE (Nat.le_succ n)).op

/-- The strict unit starts at the cell replacement, before its augmentation is inverted. -/
def complexUnit (I : Ideal A) : ModuleCat.CellReplacement.functor A ⟶ complexFunctor I :=
  Functor.whiskerLeft (ModuleCat.CellReplacement.functor A)
    ((moduleUnit I).mapHomologicalComplex (.up ℤ))

/-- The strict maps to quotient complexes. -/
def complexToStage (I : Ideal A) (n : ℕ) :
    ModuleCat.CellReplacement.functor A ⟶ complexStage I n :=
  Functor.whiskerLeft (ModuleCat.CellReplacement.functor A)
    ((moduleToStage I n).mapHomologicalComplex (.up ℤ))

@[reassoc (attr := simp)]
theorem complexUnit_projection (I : Ideal A) (M : CMod) (n : ℕ) :
    (complexUnit I).app M ≫ (complexProjection I n).app M =
      (complexToStage I n).app M := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact moduleUnit_projection I ((ModuleCat.CellReplacement.replacement M).X i) n

/-- Termwise completion preserves homotopy equivalences. A quasi-isomorphism between the
specified K-projective replacements is a homotopy equivalence. -/
theorem map_replacement_quasiIso (F : ModuleCat A ⥤ ModuleCat A) [F.Additive]
    {M N : CMod} (f : M ⟶ N) (hf : QuasiIso f) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
      (ModuleCat.CellReplacement.replacementMap f)) := by
  letI := hf
  letI := ModuleCat.CellReplacement.augmentation_quasiIso M
  letI := ModuleCat.CellReplacement.augmentation_quasiIso N
  have hcomp : QuasiIso
      (ModuleCat.CellReplacement.replacementMap f ≫ ModuleCat.CellReplacement.augmentation N) := by
    rw [ModuleCat.CellReplacement.replacementMap_augmentation]
    infer_instance
  have hmap : QuasiIso (ModuleCat.CellReplacement.replacementMap f) :=
    (quasiIso_iff_comp_right
      (ModuleCat.CellReplacement.replacementMap f)
      (ModuleCat.CellReplacement.augmentation N)).mp hcomp
  letI := ModuleCat.CellReplacement.replacement_isKProjective M
  letI := ModuleCat.CellReplacement.replacement_isKProjective N
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff
    (ModuleCat.CellReplacement.replacementMap f)).mp hmap
  rw [← he]
  exact (F.mapHomotopyEquiv e).quasiIso_hom

/-- Quasi-isomorphism invariance of the strict completion model. -/
theorem complexFunctor_map_quasiIso (I : Ideal A) {M N : CMod} (f : M ⟶ N)
    (hf : QuasiIso f) : QuasiIso ((complexFunctor I).map f) :=
  map_replacement_quasiIso (A := A) (moduleFunctor I) f hf

/-- The explicit cochain model followed by localization. -/
def cochainFunctor (I : Ideal A) : CMod ⥤ DMod := complexFunctor I ⋙ DerivedCategory.Q

/-- The strict model descends at quasi-isomorphisms. -/
theorem cochainFunctor_inverts (I : Ideal A) :
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ)).IsInvertedBy
      (cochainFunctor I) := by
  intro M N f hf
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
    ((complexFunctor I).map f) (complexFunctor_map_quasiIso I f hf)).isIso_hom

/-- The actual functor obtained by localizing termwise completion of semi-free complexes. -/
def functor (I : Ideal A) : DMod ⥤ DMod :=
  Localization.lift (cochainFunctor I) (cochainFunctor_inverts I) DerivedCategory.Q

/-- The native localization comparison with the displayed complex model. -/
def modelIso (I : Ideal A) : DerivedCategory.Q ⋙ functor I ≅ cochainFunctor I :=
  Localization.fac (cochainFunctor I) (cochainFunctor_inverts I) DerivedCategory.Q

/-- The quotient complex at a fixed exponent descends by the same K-projective argument. -/
theorem cochainStage_inverts (I : Ideal A) (n : ℕ) :
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ)).IsInvertedBy
      (complexStage I n ⋙ DerivedCategory.Q) := by
  intro M N f hf
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
    ((complexStage I n).map f) (map_replacement_quasiIso (moduleStage I n) f hf)).isIso_hom

/-- The actual derived quotient-stage functor. -/
def stageFunctor (I : Ideal A) (n : ℕ) : DMod ⥤ DMod :=
  Localization.lift (complexStage I n ⋙ DerivedCategory.Q) (cochainStage_inverts I n)
    DerivedCategory.Q

/-- The native stage-model comparison; both arrows are supplied by localization. -/
def stageModelIso (I : Ideal A) (n : ℕ) :
    DerivedCategory.Q ⋙ stageFunctor I n ≅ complexStage I n ⋙ DerivedCategory.Q :=
  Localization.fac (complexStage I n ⋙ DerivedCategory.Q) (cochainStage_inverts I n)
    DerivedCategory.Q

/-- Natural stage projections of the constructed completion functor. -/
def projection (I : Ideal A) (n : ℕ) : functor I ⟶ stageFunctor I n :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
    (DerivedCategory.Q ⋙ functor I) (DerivedCategory.Q ⋙ stageFunctor I n)
    (functor I) (stageFunctor I n)
    ((modelIso I).hom ≫ Functor.whiskerRight (complexProjection I n) DerivedCategory.Q ≫
      (stageModelIso I n).inv)

/-- The augmentation is inverted as a specified localization edge, uniformly on complexes. -/
def augmentationIso : ModuleCat.CellReplacement.functor A ⋙ DerivedCategory.Q ≅
    (DerivedCategory.Q : CMod ⥤ DMod) :=
  NatIso.ofComponents
    (fun M => Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
      (ModuleCat.CellReplacement.augmentation M)
      (ModuleCat.CellReplacement.augmentation_quasiIso M))
    (by
      intro M N f
      change DerivedCategory.Q.map (ModuleCat.CellReplacement.replacementMap f) ≫
          DerivedCategory.Q.map (ModuleCat.CellReplacement.augmentation N) =
        DerivedCategory.Q.map (ModuleCat.CellReplacement.augmentation M) ≫
          DerivedCategory.Q.map f
      rw [← Functor.map_comp, ← Functor.map_comp,
        ModuleCat.CellReplacement.replacementMap_augmentation])

/-- Descend the strict completion map through the same localization as the functor. -/
def unit (I : Ideal A) : 𝟭 DMod ⟶ functor I :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
    DerivedCategory.Q (DerivedCategory.Q ⋙ functor I) (𝟭 DMod) (functor I)
    (augmentationIso.inv ≫ Functor.whiskerRight (complexUnit I) DerivedCategory.Q ≫
      (modelIso I).inv)

/-- Projection to the displayed quotient complex. No derived-limit presentation is selected
from an existence proof. -/
def stageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (functor I).obj K ⟶ DerivedCategory.Q.obj ((complexStage I n).obj K.as.obj) :=
  (modelIso I).hom.app K.as.obj ≫
    DerivedCategory.Q.map ((complexProjection I n).app K.as.obj)

/-- The natural projection computes as the literal limit projection on the displayed model. -/
theorem projection_app (I : Ideal A) (K : DMod) (n : ℕ) :
    (projection I n).app K ≫ (stageModelIso I n).hom.app K.as.obj =
      stageProjection I K n := by
  change (projection I n).app (DerivedCategory.Q.obj K.as.obj) ≫ _ = _
  dsimp only [projection]
  rw [Localization.liftNatTrans_app]
  simp [stageProjection, Category.assoc]

/-- The displayed quotient tower, localized stage by stage. -/
def system (I : Ideal A) (K : DMod) : SequentialInverseSystem DMod :=
  complexSystem I K.as.obj ⋙ DerivedCategory.Q

/-- The actual projections are compatible with the actual tower maps. -/
@[reassoc]
theorem stageProjection_step (I : Ideal A) (K : DMod) (n : ℕ) :
    stageProjection I K (n + 1) ≫ (system I K).stepMap n =
      stageProjection I K n := by
  simp only [system, Functor.comp_map, complexSystem, SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap, Functor.ofOpSequence_map_homOfLE_succ]
  change ((modelIso I).hom.app K.as.obj ≫
      DerivedCategory.Q.map ((complexProjection I (n + 1)).app K.as.obj)) ≫
        DerivedCategory.Q.map ((complexStep I n).app K.as.obj) = _
  rw [Category.assoc, ← Functor.map_comp, complexProjection_step]
  rfl

/-- The projection formula is normalized by the literal quotient map of the same replacement. -/
theorem unit_stageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (unit I).app K ≫ stageProjection I K n =
      augmentationIso.inv.app K.as.obj ≫
        DerivedCategory.Q.map ((complexToStage I n).app K.as.obj) := by
  change (unit I).app (DerivedCategory.Q.obj K.as.obj) ≫ stageProjection I K n = _
  dsimp only [unit]
  rw [Localization.liftNatTrans_app]
  simp [stageProjection, Category.assoc, ← Functor.map_comp]

/-- The regular-module quotient is the usual quotient ring, with no selected equivalence. -/
def regularQuotientIso (J : Ideal A) :
    ModuleCat.of A (A ⧸ (J • (⊤ : Submodule A A))) ≅ ModuleCat.of A (A ⧸ J) :=
  eqToIso (by rw [Ideal.smul_eq_mul, Ideal.mul_top])

/-- The module tensor/quotient equivalence, with the actual regular-module quotient as input. -/
def moduleTensorQuotientIso (I : Ideal A) (n : ℕ) (M : ModuleCat A) :
    (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n ⊗ M) ≅
      (moduleStage I n).obj M :=
  (CategoryTheory.MonoidalCategory.tensorRight M).mapIso (regularQuotientIso (I ^ (n + 1))) ≪≫
    (TensorProduct.quotTensorEquivQuotSMul M (I ^ (n + 1))).toModuleIso

/-- The explicit module equivalences commute with the differential of any complex. -/
theorem moduleTensorQuotientIso_comm (I : Ideal A) (n : ℕ) (P : CMod) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (((CategoryTheory.MonoidalCategory.tensorLeft
        (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n)).mapHomologicalComplex
          (.up ℤ)).obj P).d i j ≫ (moduleTensorQuotientIso I n (P.X j)).hom =
      (moduleTensorQuotientIso I n (P.X i)).hom ≫
        (((moduleStage I n).mapHomologicalComplex (.up ℤ)).obj P).d i j := sorry

/-- The chain tensor/quotient equivalence is assembled from the specified module equivalences. -/
def termwiseTensorQuotientIso (I : Ideal A) (n : ℕ) (P : CMod) :
    (((CategoryTheory.MonoidalCategory.tensorLeft
      (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n)).mapHomologicalComplex
        (.up ℤ)).obj P) ≅ ((moduleStage I n).mapHomologicalComplex (.up ℤ)).obj P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => moduleTensorQuotientIso I n (P.X i))
    (fun i j h => (moduleTensorQuotientIso_comm I n P i j h).symm)

/-- Tensor with the degree-zero regular quotient, followed by degreewise reduction.
The braiding and collapse maps are the existing explicit chain isomorphisms. -/
def quotientTensorComplexIso (I : Ideal A) (n : ℕ) (P : CMod) :
    (HomologicalComplex.single (ModuleCat A) (.up ℤ) 0).obj
        (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n) ⊗ P ≅
      ((moduleStage I n).mapHomologicalComplex (.up ℤ)).obj P :=
  (β_ _ _) ≪≫
    CochainComplex.IsKFlat.tensorSingleZeroIso P _ ≪≫
    (NatIso.mapHomologicalComplex
      (CategoryTheory.BraidedCategory.tensorLeftIsoTensorRight
        (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n)) (.up ℤ)).symm.app P ≪≫
    termwiseTensorQuotientIso I n P

/-- Compare the displayed quotient of the single specified cell replacement with the standard
fixed-right tensor stage. All inverses are inverses of displayed chain or K-flat isomorphisms. -/
def displayedStageIso (I : Ideal A) (K : DMod) (n : ℕ) :
    DerivedCategory.Q.obj ((complexStage I n).obj K.as.obj) ≅
      (tensorSystem I K).obj (op n) :=
  let P := ModuleCat.CellReplacement.replacement K.as.obj
  let L := (HomologicalComplex.single (ModuleCat A) (.up ℤ) 0).obj
    (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n)
  (DerivedCategory.Q.mapIso (quotientTensorComplexIso I n P)).symm ≪≫
    DerivedCategory.Q.mapIso (β_ L P) ≪≫
    (ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft P L
      (ModuleCat.DerivedTensorCellModel.replacement_isKFlat K.as.obj)).symm ≪≫
    DerivedTensor.Bifunctor.comm _ _ ≪≫
    (DerivedTensor.Bifunctor.functor (C := ModuleCat A)).mapIso
      ((Iso.refl (DerivedCategory.Q.obj L)).prod (augmentationIso.app K.as.obj)) ≪≫
    (DerivedTensorProduct.objIsoBifunctor (stage I n) K).symm

/-- The descended strict quotient-stage functor computes the standard tensor stage. -/
def stageTensorIso (I : Ideal A) (K : DMod) (n : ℕ) :
    (stageFunctor I n).obj K ≅ (tensorSystem I K).obj (op n) :=
  (stageModelIso I n).app K.as.obj ≪≫ displayedStageIso I K n

/-- The standard tensor stage map in the input variable, transported from the bifunctor. -/
def tensorStageMap (I : Ideal A) {K L : DMod} (f : K ⟶ L) (n : ℕ) :
    (tensorSystem I K).obj (op n) ⟶ (tensorSystem I L).obj (op n) :=
  (DerivedTensorProduct.objIsoBifunctor (stage I n) K).hom ≫
    (DerivedTensor.Bifunctor.functor (C := ModuleCat A)).map (Prod.mkHom (𝟙 (stage I n)) f) ≫
    (DerivedTensorProduct.objIsoBifunctor (stage I n) L).inv

/-- Naturality of the specified stage comparison for arbitrary derived morphisms. -/
theorem stageTensorIso_naturality (I : Ideal A) {K L : DMod} (f : K ⟶ L) (n : ℕ) :
    (stageFunctor I n).map f ≫ (stageTensorIso I L n).hom =
      (stageTensorIso I K n).hom ≫ tensorStageMap I f n := sorry

/-- The displayed comparisons intertwine the strict quotient transitions and standard tensor
transitions; the two kinds of stages remain distinct. -/
theorem displayedStageIso_step (I : Ideal A) (K : DMod) (n : ℕ) :
    (system I K).stepMap n ≫ (displayedStageIso I K n).hom =
      (displayedStageIso I K (n + 1)).hom ≫ (tensorSystem I K).stepMap n := sorry

/-- Projection of the actual completion functor to the standard tensor tower. -/
def tensorStageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (functor I).obj K ⟶ (tensorSystem I K).obj (op n) :=
  stageProjection I K n ≫ (displayedStageIso I K n).hom

/-- The standard projection is the natural strict projection followed by the specified comparison. -/
theorem tensorStageProjection_eq (I : Ideal A) (K : DMod) (n : ℕ) :
    tensorStageProjection I K n = (projection I n).app K ≫ (stageTensorIso I K n).hom := by
  dsimp only [tensorStageProjection, stageTensorIso, Iso.trans_hom, Iso.app_hom]
  rw [← projection_app, Category.assoc]
  rfl

/-- Naturality of the standard tensor projections in the input derived object. -/
theorem tensorStageProjection_naturality (I : Ideal A) {K L : DMod}
    (f : K ⟶ L) (n : ℕ) :
    (functor I).map f ≫ tensorStageProjection I L n =
      tensorStageProjection I K n ≫ tensorStageMap I f n := by
  rw [tensorStageProjection_eq, tensorStageProjection_eq, ← Category.assoc,
    (projection I n).naturality f, Category.assoc, stageTensorIso_naturality,
    ← Category.assoc]

/-- The transported projections commute with standard tensor transitions. -/
theorem tensorStageProjection_step (I : Ideal A) (K : DMod) (n : ℕ) :
    tensorStageProjection I K (n + 1) ≫ (tensorSystem I K).stepMap n =
      tensorStageProjection I K n := by
  rw [tensorStageProjection, Category.assoc, ← displayedStageIso_step,
    ← Category.assoc, stageProjection_step]
  rfl

/-- The chain comparison sends the literal quotient map to the canonical standard stage map. -/
theorem displayedStageIso_toStage (I : Ideal A) (K : DMod) (n : ℕ) :
    augmentationIso.inv.app K.as.obj ≫
      DerivedCategory.Q.map ((complexToStage I n).app K.as.obj) ≫
        (displayedStageIso I K n).hom = toStage I K n := sorry

/-- The actual completion unit has the required standard-tensor stage formula. -/
theorem unit_tensorStageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (unit I).app K ≫ tensorStageProjection I K n = toStage I K n := by
  rw [tensorStageProjection, ← Category.assoc, unit_stageProjection,
    Category.assoc, displayedStageIso_toStage]

/-- The ordinary inverse limit maps to the product by its literal projections. -/
def complexToProduct (I : Ideal A) (M : CMod) :
    (complexFunctor I).obj M ⟶ ∏ᶜ (complexSystem I M).family :=
  Pi.lift (fun n => (complexProjection I n).app M)

/-- Compatibility of ordinary-limit projections annihilates the Milnor difference. -/
theorem complexToProduct_difference (I : Ideal A) (M : CMod) :
    complexToProduct I M ≫ (complexSystem I M).milnorDifferenceMap = 0 := by
  apply Pi.hom_ext
  intro n
  dsimp only [complexToProduct]
  rw [Category.assoc, SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Preadditive.comp_sub, ← Category.assoc, Pi.lift_π, Pi.lift_π]
  simp only [complexSystem, SequentialInverseSystem.transitionMap,
    Functor.ofOpSequence_map_homOfLE_succ, zero_comp]
  change (complexProjection I n).app M -
    (complexProjection I (n + 1)).app M ≫ (complexStep I n).app M = 0
  rw [complexProjection_step, sub_self]

/-- The canonical map from the ordinary limit to the homotopy limit, using zero homotopy. -/
def limitToCocone (I : Ideal A) (M : CMod) :
    (complexFunctor I).obj M ⟶
      CochainComplex.mappingCocone (complexSystem I M).milnorDifferenceMap :=
  CochainComplex.mappingCocone.lift (complexSystem I M).milnorDifferenceMap
    (complexToProduct I M) 0 (by rw [complexToProduct_difference]; simp)

/-- The quotient tower is surjective in every cochain degree. -/
theorem complexStep_surjective (I : Ideal A) (M : CMod) (n : ℕ) (i : ℤ) :
    Function.Surjective (((complexStep I n).app M).f i) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective
    (I ^ (n + 1) • (⊤ : Submodule A ((ModuleCat.CellReplacement.replacement M).X i))) x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- For this degreewise surjective quotient tower the canonical ordinary-limit inclusion is
 a quasi-isomorphism. This obligation concerns a specified map, not existence of a presentation. -/
theorem limitToCocone_quasiIso (I : Ideal A) (M : CMod) :
    QuasiIso (limitToCocone I M) := sorry

/-- The comparison to the localized mapping cocone inverts only the specified quasi-isomorphism. -/
def limitCoconeIso (I : Ideal A) (K : DMod) :
    (functor I).obj K ≅
      DerivedCategory.Q.obj
        (CochainComplex.mappingCocone (complexSystem I K.as.obj).milnorDifferenceMap) :=
  (modelIso I).app K.as.obj ≪≫
    Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ))
      (limitToCocone I K.as.obj) (limitToCocone_quasiIso I K.as.obj)

/-- Actual Milnor data of the strict quotient tower, transported from the displayed cocone. -/
def strictDerivedLimit (I : Ideal A) (K : DMod) :
    IsDerivedLimit (system I K) ((functor I).obj K) :=
  (MilnorModel.derivedLimit (complexSystem I K.as.obj)).of_iso (limitCoconeIso I K).symm

/-- The strict Milnor presentation recovers the literal inverse-limit projections. -/
@[simp]
theorem strictDerivedLimit_stageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (strictDerivedLimit I K).stageProjection n = stageProjection I K n := by
  simp only [strictDerivedLimit, IsDerivedLimit.stageProjection, IsDerivedLimit.ι,
    IsDerivedLimit.of_iso, HasMilnorTriangle.of_iso, HasMilnorTriangle.ObjectIso.inclusion]
  change ((limitCoconeIso I K).hom ≫
    (MilnorModel.derivedLimit (complexSystem I K.as.obj)).ι) ≫ _ = _
  rw [Category.assoc]
  change (limitCoconeIso I K).hom ≫
    (MilnorModel.derivedLimit (complexSystem I K.as.obj)).stageProjection n = _
  rw [MilnorModel.derivedLimit_stageProjection]
  simp [limitCoconeIso, stageProjection, ← Functor.map_comp, Category.assoc,
    limitToCocone, complexToProduct]

/-- The specified stage comparisons define a morphism of towers. -/
def towerHom (I : Ideal A) (K : DMod) : system I K ⟶ tensorSystem I K :=
  NatTrans.ofOpSequence (fun n => (displayedStageIso I K n).hom)
    (fun n => displayedStageIso_step I K n)

/-- The specified stage comparisons assemble to an isomorphism of towers. -/
def towerIso (I : Ideal A) (K : DMod) : system I K ≅ tensorSystem I K :=
  NatIso.ofComponents (fun n => displayedStageIso I K n.unop)
    (fun {_ _} f => (towerHom I K).naturality f)

/-- The standard tensor tower has the transported ordinary-limit Milnor presentation. -/
def derivedLimit (I : Ideal A) (K : DMod) :
    IsDerivedLimit (tensorSystem I K) ((functor I).obj K) :=
  (strictDerivedLimit I K).ofTowerIso (towerIso I K)

/-- The standard connecting morphism is transported along the specified tower and cocone
comparisons. This formula fixes its sign via mathlib's mapping-cocone triangle. -/
theorem derivedLimit_connecting (I : Ideal A) (K : DMod) :
    letI := (derivedLimit I K).hasProduct
    letI := (strictDerivedLimit I K).hasProduct
    (derivedLimit I K).milnor.δ =
      (SequentialInverseSystem.productIso (towerIso I K)).inv ≫
        (MilnorModel.connecting (complexSystem I K.as.obj) ≫
          (shiftFunctor DMod (1 : ℤ)).map (limitCoconeIso I K).inv) := rfl

/-- Its projections are exactly the standard stage projections already specified above. -/
@[simp]
theorem derivedLimit_stageProjection (I : Ideal A) (K : DMod) (n : ℕ) :
    (derivedLimit I K).stageProjection n = tensorStageProjection I K n := by
  rw [derivedLimit, IsDerivedLimit.ofTowerIso_stageProjection,
    strictDerivedLimit_stageProjection]
  rfl

end QuotientModel

/-- A morphism is the canonical comparison to the derived limit of the ideal-power quotient
tensor tower when its composites with all stage projections are the maps `toStage`. -/
@[stacks 0922 "derived ideal-power completion comparison"]
def IsCompletionComparison (I : Ideal A) (K L : DMod) (c : K ⟶ L) : Prop :=
  ∃ h : IsDerivedLimit (tensorSystem I K) L,
    ∀ n : ℕ, c ≫ h.stageProjection n = toStage I K n

/-- The defining specification of an ideal-power derived-completion comparison. -/
@[stacks 0922 "derived ideal-power completion comparison specification"]
theorem isCompletionComparison_iff (I : Ideal A) (K L : DMod) (c : K ⟶ L) :
    IsCompletionComparison I K L c ↔
      ∃ h : IsDerivedLimit (tensorSystem I K) L,
        ∀ n : ℕ, c ≫ h.stageProjection n = toStage I K n := Iff.rfl

/-- A comparison with a specified derived-limit presentation and specified stage maps.
Unlike `IsCompletionComparison`, this carries the presentation as data. -/
abbrev Comparison (I : Ideal A) (K L : DMod) (c : K ⟶ L) :=
  IsDerivedLimit.Comparison (tensorSystem I K) c (toStage I K)

/-- A supplied comparison exposes its actual derived-limit presentation. -/
abbrev Comparison.isDerivedLimit {I : Ideal A} {K L : DMod} {c : K ⟶ L}
    (hc : Comparison I K L c) : IsDerivedLimit (tensorSystem I K) L :=
  hc.derivedLimit

/-- The stage equation uses the presentation carried by the supplied comparison. -/
@[stacks 0922 "stage formula for an ideal-power completion comparison"]
theorem Comparison.comp_stageProjection {I : Ideal A} {K L : DMod} {c : K ⟶ L}
    (hc : Comparison I K L c) (n : ℕ) :
    c ≫ hc.isDerivedLimit.stageProjection n = toStage I K n :=
  IsDerivedLimit.Comparison.comp_stageProjection hc n

/-- Forgetting the presentation is a proposition; no data are selected in the reverse direction. -/
theorem Comparison.isCompletionComparison {I : Ideal A} {K L : DMod} {c : K ⟶ L}
    (hc : Comparison I K L c) : IsCompletionComparison I K L c :=
  ⟨hc.derivedLimit, hc.comp_stageProjection⟩

/-- The actual ordinary-limit construction, with the prescribed unit and standard stages. -/
def QuotientModel.comparison (I : Ideal A) (K : DMod) :
    Comparison I K ((QuotientModel.functor I).obj K) ((QuotientModel.unit I).app K) where
  derivedLimit := QuotientModel.derivedLimit I K
  comp_stageProjection n := by
    rw [QuotientModel.derivedLimit_stageProjection]
    exact QuotientModel.unit_tensorStageProjection I K n

/-- The strict quotient-model unit is a completion comparison with its prescribed
standard-tensor derived-limit presentation. -/
theorem QuotientModel.unit_isCompletionComparison (I : Ideal A) (K : DMod) :
    IsCompletionComparison I K ((QuotientModel.functor I).obj K)
      ((QuotientModel.unit I).app K) :=
  (QuotientModel.comparison I K).isCompletionComparison

/-- The quotient-tower completion is complete, without a Noetherian assumption. -/
theorem QuotientModel.obj_isDerivedComplete (I : Ideal A) (K : DMod) :
    ((QuotientModel.functor I).obj K).IsDerivedCompleteWithRespectTo I := sorry

/-- The canonical map from a reflector to the ordinary quotient-limit construction. -/
def reflectorComparison (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    R.obj K ⟶ (QuotientModel.functor I).obj K :=
  R.lift (QuotientModel.obj_isDerivedComplete I K) ((QuotientModel.unit I).app K)

/-- The reflector comparison preserves the specified completion units. -/
@[reassoc]
theorem unit_reflectorComparison (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    R.unit.app K ≫ reflectorComparison I R K = (QuotientModel.unit I).app K :=
  R.unit_comp_lift _ _

/-- Over a Noetherian ring this specified canonical comparison is invertible. -/
theorem reflectorComparison_isIso [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    IsIso (reflectorComparison I R K) := sorry

/-- The unique inverse of the canonical reflector comparison; no arbitrary isomorphism is input. -/
def reflectorComparisonIso [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    R.obj K ≅ (QuotientModel.functor I).obj K :=
  @asIso _ _ _ _ (reflectorComparison I R K) (reflectorComparison_isIso I R K)

/-- A reflector inherits actual standard-tower Milnor data along its canonical comparison. -/
def reflectorDerivedLimit [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    IsDerivedLimit (tensorSystem I K) (R.obj K) :=
  (QuotientModel.derivedLimit I K).of_iso (reflectorComparisonIso I R K).symm

/-- The transported stage projections are normalized by the specified canonical comparison. -/
@[simp]
theorem reflectorDerivedLimit_stageProjection [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) (n : ℕ) :
    (reflectorDerivedLimit I R K).stageProjection n =
      reflectorComparison I R K ≫ QuotientModel.tensorStageProjection I K n := by
  change (reflectorComparison I R K ≫ (QuotientModel.derivedLimit I K).ι) ≫ _ = _
  rw [Category.assoc]
  change reflectorComparison I R K ≫ (QuotientModel.derivedLimit I K).stageProjection n = _
  rw [QuotientModel.derivedLimit_stageProjection]

/-- The reflector connecting map uses the shifted inverse of its specified comparison. -/
theorem reflectorDerivedLimit_connecting [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    letI := (reflectorDerivedLimit I R K).hasProduct
    (reflectorDerivedLimit I R K).milnor.δ =
      (QuotientModel.derivedLimit I K).milnor.δ ≫
        (shiftFunctor DMod (1 : ℤ)).map (reflectorComparisonIso I R K).inv := rfl

/-- Actual comparison data for the supplied reflector and its original unit. -/
def reflectorComparisonData [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    Comparison I K (R.obj K) (R.unit.app K) where
  derivedLimit := reflectorDerivedLimit I R K
  comp_stageProjection n := by
    rw [reflectorDerivedLimit_stageProjection, ← Category.assoc, unit_reflectorComparison]
    exact QuotientModel.unit_tensorStageProjection I K n

/-- The current, explicit powered-Koszul reflector equipped with quotient-tower data. -/
def completionComparison [IsNoetherianRing A] (I : Ideal A) (K : DMod) :
    Comparison I K (K^∧[I, I.fg_of_isNoetherianRing])
      (_root_.DerivedCategory.toDerivedCompletion I I.fg_of_isNoetherianRing K) :=
  reflectorComparisonData I
    (_root_.DerivedCategory.DerivedCompletion.Construction.reflector I I.fg_of_isNoetherianRing) K

/-- Over a Noetherian ring, an ideal-power derived-completion comparison is invertible exactly
when its source is derived complete with respect to the ideal. -/
@[stacks 0922 "derived-complete criterion for ideal-power completion"]
theorem isDerivedComplete_iff_isIso
    [IsNoetherianRing A] (I : Ideal A) {K L : DMod} (c : K ⟶ L)
    (hc : IsCompletionComparison I K L c) :
    K.IsDerivedCompleteWithRespectTo I ↔ IsIso c := sorry
-- Proof strategy: use the Noetherian powered-Koszul pro-isomorphism to identify `hc` with
-- the canonical derived-completion unit, then apply the reflector fixed-point criterion.

/-- Over a Noetherian ring, a functor equipped with ideal-power quotient-tower completion
comparisons is adjoint to the inclusion of derived-complete objects, with the supplied comparison
as its unit. This identifies both the right adjoint and the unit; the functor and comparison are
still inputs to this criterion. -/
@[stacks 0922 "adjunction with the specified completion unit"]
theorem completionFunctor_exists_adjunction
    [IsNoetherianRing A] (I : Ideal A)
    (L : DMod ⥤ (_root_.DerivedCategory.derivedCompleteObjectProperty I).FullSubcategory)
    (η : 𝟭 DMod ⟶ L ⋙ (_root_.DerivedCategory.derivedCompleteObjectProperty I).ι)
    (hη : ∀ K : DMod, IsCompletionComparison I K (L.obj K).obj (η.app K)) :
    ∃ adj : L ⊣ (_root_.DerivedCategory.derivedCompleteObjectProperty I).ι,
      adj.unit = η := sorry
-- Proof strategy: identify each supplied comparison with the Noetherian completion universal
-- arrow, then assemble its Hom bijections into an adjunction whose unit is `η`.

/-- The left-adjoint criterion underlying Proposition 15.95.2. The stronger statement
`completionFunctor_exists_adjunction` also specifies the right adjoint and identifies the unit. -/
@[stacks 0922 "left-adjoint criterion for quotient-tower completion"]
theorem completionFunctor_isLeftAdjoint
    [IsNoetherianRing A] (I : Ideal A)
    (L : DMod ⥤ (_root_.DerivedCategory.derivedCompleteObjectProperty I).FullSubcategory)
    (η : 𝟭 DMod ⟶ L ⋙ (_root_.DerivedCategory.derivedCompleteObjectProperty I).ι)
    (hη : ∀ K : DMod, IsCompletionComparison I K (L.obj K).obj (η.app K)) :
    L.IsLeftAdjoint := by
  obtain ⟨adj, _⟩ := completionFunctor_exists_adjunction I L η hη
  exact ⟨⟨(_root_.DerivedCategory.derivedCompleteObjectProperty I).ι, ⟨adj⟩⟩⟩

/-- Over a Noetherian ring, the universal completion unit of any reflector is also the
comparison with the ideal-power quotient tensor tower. This is a proposition about the supplied
reflector; it does not select derived-limit data from the comparison assertion. -/
@[stacks 0922 "quotient-tower presentation of the reflection unit"]
theorem reflector_unit_isCompletionComparison
    [IsNoetherianRing A] (I : Ideal A)
    (R : _root_.DerivedCategory.DerivedCompletion.Reflector I) (K : DMod) :
    IsCompletionComparison I K (R.obj K) (R.unit.app K) :=
  (reflectorComparisonData I R K).isCompletionComparison
-- Proof strategy: compare powered Koszul towers and quotient towers using Noetherian
-- pro-isomorphisms, then identify the resulting universal arrow with the supplied reflector
-- unit. Both the derived-limit presentation and its stage equations must be established.

/-- Proposition 15.95.2 as an unconditional existence statement: the quotient-tower comparison
and its reflection adjunction exist together over every Noetherian ring. Unlike the criterion
`completionFunctor_exists_adjunction`, no completion functor or comparison is an input.

This proposition does not define a selected functor or unit. In particular, it must not be used
to choose completion data while the existence and quotient-tower comparison proofs are deferred.
-/
@[stacks 0922 "existence of quotient-tower completion with its specified adjunction"]
theorem exists_completionFunctor_adjunction
    [IsNoetherianRing A] (I : Ideal A) :
    ∃ (L : DMod ⥤ (_root_.DerivedCategory.derivedCompleteObjectProperty I).FullSubcategory)
      (η : 𝟭 DMod ⟶ L ⋙ (_root_.DerivedCategory.derivedCompleteObjectProperty I).ι),
      (∀ K : DMod, IsCompletionComparison I K (L.obj K).obj (η.app K)) ∧
      ∃ adj : L ⊣ (_root_.DerivedCategory.derivedCompleteObjectProperty I).ι,
        adj.unit = η := by
  let R := _root_.DerivedCategory.DerivedCompletion.Construction.reflector I
    I.fg_of_isNoetherianRing
  exact ⟨R.toFullSubcategory, R.unit,
    reflector_unit_isCompletionComparison I R, R.adjunction, rfl⟩

end CategoryTheory.DerivedCategory.IdealPower
