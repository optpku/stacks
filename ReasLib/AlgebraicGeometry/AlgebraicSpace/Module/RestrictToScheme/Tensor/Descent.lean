module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.AffinePresentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.FaithfullyFlat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Actual chart pullback and flat-cover detection for restriction tensors

The hypotheses below concern the actual scheme pullbacks of `restrictTensorLax`.
Flat local ring maps reflect both monomorphisms and epimorphisms on stalks.
Joint surjectivity then detects these two properties on the original map.

The detection lemmas are independent of the tensor comparison. The chart
comparison lemmas below concern the actual scheme pullback, rather than a
new morphism chosen between the same objects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme.TensorDescent

/-- Invertibility of the actual pullback detects invertibility on the stalk
under a point of a flat scheme morphism. The comparison used in the proof is
the canonical scalar-extension comparison, with its naturality square. -/
theorem stalk_isIso_of_flat_pullback {T V : Scheme.{u}}
    {F G : T.Modules} (f : F ⟶ G) (p : V ⟶ T) [AlgebraicGeometry.Flat p] (x : V)
    (h : IsIso ((Scheme.Modules.pullback p).map f)) :
    IsIso (RingedSpace.moduleStalkHom (X := T.toRingedSpace) (p x) f) := by
  let φ := (p.stalkMap x).hom
  have hφ : φ.FaithfullyFlat := by
    letI := φ.toAlgebra
    haveI : Module.Flat (T.presheaf.stalk (p x)) (V.presheaf.stalk x) :=
      AlgebraicGeometry.Flat.stalkMap p x
    haveI : IsLocalHom (algebraMap (T.presheaf.stalk (p x)) (V.presheaf.stalk x)) := by
      change IsLocalHom φ
      infer_instance
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  let E := ModuleCat.extendScalars φ
  letI : E.ReflectsMonomorphisms :=
    ModuleCat.ExtendScalars.reflectsMonomorphisms_of_faithfullyFlat φ hφ
  letI : E.ReflectsEpimorphisms :=
    ModuleCat.ExtendScalars.reflectsEpimorphisms_of_faithfullyFlat φ hφ
  haveI : IsIso ((RingedSpace.Hom.pullback p.toLRSHom.toShHom).map f) := h
  haveI : IsIso ((RingedSpace.stalkModuleFunctor (X := V.toRingedSpace) x).map
      ((RingedSpace.Hom.pullback p.toLRSHom.toShHom).map f)) := by infer_instance
  haveI : IsIso (E.map
      (RingedSpace.moduleStalkHom (X := T.toRingedSpace) (p x) f)) :=
    IsIso.of_isIso_fac_right
      (RingedSpace.Hom.pullbackStalkComparison_naturality p.toLRSHom.toShHom x f)
  haveI : Mono (RingedSpace.moduleStalkHom (X := T.toRingedSpace) (p x) f) :=
    E.mono_of_mono_map (by infer_instance)
  haveI : Epi (RingedSpace.moduleStalkHom (X := T.toRingedSpace) (p x) f) :=
    E.epi_of_epi_map (by infer_instance)
  exact isIso_of_mono_of_epi _

/-- Actual pullbacks along a jointly surjective flat family detect both
monicity and epicity. No Zariski-cover interpretation of the family is used. -/
theorem mono_epi_of_flat_cover {T : Scheme.{u}} {F G : T.Modules} (f : F ⟶ G)
    {I : Type*} {V : I → Scheme.{u}} (p : ∀ i, V i ⟶ T) [∀ i, AlgebraicGeometry.Flat (p i)]
    (hcover : ∀ x : T, ∃ i, ∃ y : V i, p i y = x)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (p i)).map f)) :
    Mono f ∧ Epi f := by
  have hstalk (x : T) :
      IsIso (RingedSpace.moduleStalkHom (X := T.toRingedSpace) x f) := by
    obtain ⟨i, y, rfl⟩ := hcover x
    exact stalk_isIso_of_flat_pullback f (p i) y (hlocal i)
  constructor
  · apply (RingedSpace.mono_iff_moduleStalkHom_mono f).2
    intro x
    letI := hstalk x
    infer_instance
  · apply (RingedSpace.epi_iff_moduleStalkHom_epi f).2
    intro x
    letI := hstalk x
    infer_instance

/-- Flat-cover detection in the category of scheme modules. The separate
Mono and Epi conclusions above are combined using its abelian structure. -/
theorem isIso_of_flat_cover {T : Scheme.{u}} {F G : T.Modules} (f : F ⟶ G)
    {I : Type*} {V : I → Scheme.{u}} (p : ∀ i, V i ⟶ T) [∀ i, AlgebraicGeometry.Flat (p i)]
    (hcover : ∀ x : T, ∃ i, ∃ y : V i, p i y = x)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (p i)).map f)) : IsIso f := by
  obtain ⟨hm, he⟩ := mono_epi_of_flat_cover f p hcover hlocal
  letI := hm
  letI := he
  exact isIso_of_mono_of_epi f

section TensorComparison


open Opposite CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite
open RingedSite.ToposHom

variable {S : Scheme.{u}} {T Z : Over S}

/-- The forward comparison is the mate of the actual direct-image unit. -/
theorem pullbackComparison_unit (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward t.left).map (pullbackComparison t M) =
    (Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M) := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).apply_symm_apply _

set_option maxHeartbeats 1600000 in
/-- Evaluation of the existing space direct-image tensor map on pure tensors. -/
theorem pushforwardTensorLax_tensorSection {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M N : X.Modules) (V : (smallEtaleSite Y)ᵒᵖ)
    (x : ((Modules.pushforward f).obj M).val.obj V)
    (y : ((Modules.pushforward f).obj N).val.obj V) :
    ((RelativeProj.pushforwardTensorLax f M N).val.app V).hom
        (RelativeProj.moduleTensorSection _ _ x y) =
      RelativeProj.pushforwardTensorSection f M N V.unop x y := by
  let O := commStructureSheaf Y
  let H := (Modules.toCommModules Y).obj ((Modules.pushforward f).obj (M ⊗ N))
  let b := RelativeProj.pushforwardTensorBilinear f M N
  have hk :
      (moduleSheafificationHomEquiv.{u + 1, u, u, u} O _ H).symm b.toHom =
        (moduleSheafification.{u + 1, u, u, u} O).map b.toHom ≫ (moduleSheafificationValIso.{u + 1, u, u, u} O H).hom := by
    change ((moduleSheafificationAdjunction.{u + 1, u, u, u} O).homEquiv _ _).symm
      ((𝟙 _) ≫ b.toHom ≫ (valRestrictionIso O H).hom) = _
    rw [Category.id_comp, Adjunction.homEquiv_counit, Functor.map_comp]
    simp only [moduleSheafificationValIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  have he : RelativeProj.pushforwardTensorLax f M N =
      RelativeProj.modulesTensorHom (SheafOfModules.RingedSite.BilinearMap.hom.{u + 1, u, u} (O := O) b) := by
    unfold RelativeProj.pushforwardTensorLax
    congr 1
    change _ = (ModuleSheafification.tensorObjIso O
      ((Modules.toCommModules Y).obj ((Modules.pushforward f).obj M))
      ((Modules.toCommModules Y).obj ((Modules.pushforward f).obj N))).hom ≫
        ((moduleSheafificationHomEquiv.{u + 1, u, u, u} O _ H).symm b.toHom ≫ 𝟙 H)
    rw [Category.comp_id]
    rw (config := { transparency := .all }) [hk]
    simp only [ModuleSheafification.tensorObjIso, Iso.trans_hom, Iso.symm_hom,
      tensorIso_hom, Category.assoc]
    all_goals rfl
  rw [he]
  change (SheafOfModules.RingedSite.BilinearMap.hom.{u + 1, u, u} (O := O) b).val.app V
      (tensorSection O V (RelativeProj.asCommSection _ x) (RelativeProj.asCommSection _ y)) = _
  exact SheafOfModules.RingedSite.BilinearMap.hom_tensorSection.{u + 1, u, u} b V _ _

set_option maxHeartbeats 1600000 in
/-- The specified Kan-extension tensor pairing evaluates to the pairing on
any supplied scheme chart of the fibre product. -/
theorem pushforwardTensorSection_evaluation {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M N : X.Modules) (V : smallEtaleSite Y)
    {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : ((Modules.pushforward f).obj M).val.obj (op V))
    (y : ((Modules.pushforward f).obj N).val.obj (op V)) :
    EtaleTopos.extensionEvaluation X (RelativeProj.moduleUnderlying (M ⊗ N)) a
      (RelativeProj.modulePushforwardForgetSection f (M ⊗ N) V
        (RelativeProj.pushforwardTensorSection f M N V x y)) =
      RelativeProj.moduleChartTensor f M N V (StructuredArrow.mk a.op) x y := by
  let Q := RelativeProj.moduleUnderlying (M ⊗ N)
  let W := (etaleBaseChange f).obj V
  let C := RelativeProj.pushforwardTensorCone f M N V x y
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  have he : (e.hom.app (M ⊗ N)).hom.app (op V)
      ((e.inv.app (M ⊗ N)).hom.app (op V)
        ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit))) =
      (EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit) :=
    congrArg (fun k ↦ k.hom.app (op V)
      ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit)))
        (e.inv_hom_id_app (M ⊗ N))
  change EtaleTopos.extensionEvaluation X Q a
      ((e.hom.app (M ⊗ N)).hom.app (op V)
        ((e.inv.app (M ⊗ N)).hom.app (op V)
          ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit)))) = _
  rw [he]
  have hπ : (EtaleTopos.fullChartExtension X Q).map a.op ≫
      (EtaleTopos.fullChartCounit X Q).app (op U) =
      limit.π (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj)
        (StructuredArrow.mk a.op) := by
    simp only [EtaleTopos.fullChartExtension, EtaleTopos.fullChartCounit,
      Functor.pointwiseRightKanExtension, Functor.pointwiseRightKanExtensionCounit]
    apply limit.lift_π
  have hv := congrArg (fun k ↦ k
    ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit)))
      (EtaleTopos.extensionEvaluationIso_hom_evaluation X Q a)
  change _ = EtaleTopos.extensionEvaluation X Q a
      ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit)) at hv
  rw [← hv]
  have hi := congrArg (fun k ↦ k (limit.lift _ C PUnit.unit))
    (EtaleTopos.extensionEvaluationIso X Q W).inv_hom_id
  change (EtaleTopos.extensionEvaluationIso X Q W).hom
      ((EtaleTopos.extensionEvaluationIso X Q W).inv (limit.lift _ C PUnit.unit)) =
        limit.lift _ C PUnit.unit at hi
  change (EtaleTopos.fullChartCounit X Q).app (op U)
      ((EtaleTopos.fullChartExtension X Q).map a.op
        ((EtaleTopos.extensionEvaluationIso X Q W).hom
          ((EtaleTopos.extensionEvaluationIso X Q W).inv
            (limit.lift _ C PUnit.unit)))) = _
  rw [hi]
  change ((EtaleTopos.fullChartExtension X Q).map a.op ≫
    (EtaleTopos.fullChartCounit X Q).app (op U)) (limit.lift _ C PUnit.unit) = _
  rw [hπ]
  exact congrArg (fun k ↦ k PUnit.unit) (limit.lift_π C (StructuredArrow.mk a.op))

/-- The chart value used by the tensor cone is the actual Kan evaluation. -/
theorem moduleChartValue_eq_evaluation {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y)
    (c : RelativeProj.pushforwardCharts f V)
    (s : ((Modules.pushforward f).obj M).val.obj (op V)) :
    RelativeProj.moduleChartValue f M V c s =
      EtaleTopos.extensionEvaluation X (RelativeProj.moduleUnderlying M) c.hom.unop
        (RelativeProj.modulePushforwardForgetSection f M V s) := by
  exact congrArg (fun k ↦ k (RelativeProj.modulePushforwardForgetSection f M V s))
    (EtaleTopos.extensionEvaluationIso_hom_evaluation X (RelativeProj.moduleUnderlying M)
      c.hom.unop)

set_option maxHeartbeats 1600000 in
/-- Direct image on a scheme open evaluates the native tensor pairing at
the graph of its inverse image. -/
theorem pushforwardComparison_tensorSection (t : T ⟶ Z) (M N : (ofOver T).Modules)
    (V : Z.left.Opensᵒᵖ)
    (x : ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V)
    (y : ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj N)).val.obj V) :
    pushforwardSection t (M ⊗ N) V.unop
      (toRestrictSection _ (RelativeProj.pushforwardTensorSection (ofOverMap t) M N
        (siteObject Z V.unop) (ofRestrictSection _ x) (ofRestrictSection _ y))) =
    toRestrictSection _ (RelativeProj.moduleTensorSection M N
      (ofRestrictSection M (pushforwardSection t M V.unop x))
      (ofRestrictSection N (pushforwardSection t N V.unop y))) := by
  have h := pushforwardTensorSection_evaluation (ofOverMap t) M N
    (siteObject Z V.unop) (preimageGraphOver t V.unop)
    (ofRestrictSection _ x) (ofRestrictSection _ y)
  dsimp only [RelativeProj.moduleChartTensor] at h
  rw [moduleChartValue_eq_evaluation, moduleChartValue_eq_evaluation] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- The scheme direct-image comparison preserves the specified tensor maps. -/
theorem pushforwardComparison_tensor (t : T ⟶ Z) (M N : (ofOver T).Modules) :
    restrictTensorLax ((Modules.pushforward (ofOverMap t)).obj M)
        ((Modules.pushforward (ofOverMap t)).obj N) ≫
      (Modules.restrictToScheme Z).map (RelativeProj.pushforwardTensorLax (ofOverMap t) M N) ≫
      pushforwardComparisonApp t (M ⊗ N) =
    (pushforwardComparisonApp t M ⊗ₘ pushforwardComparisonApp t N) ≫
      ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
        ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N) ≫
      (Scheme.Modules.pushforward t.left).map (restrictTensorLax M N) := by
  apply tensorSection_hom_ext Z.left.sheaf
  intro V x y
  change ((pushforwardComparisonApp t (M ⊗ N)).val.app V).hom
      ((((Modules.restrictToScheme Z).map
        (RelativeProj.pushforwardTensorLax (ofOverMap t) M N)).val.app V).hom
        ((restrictTensorLax _ _).val.app V (tensorSection Z.left.sheaf V x y))) = _
  rw [restrictTensorLax_tensorSection]
  change pushforwardSection t (M ⊗ N) V.unop
      (toRestrictSection _ (((RelativeProj.pushforwardTensorLax (ofOverMap t) M N).val.app
        (op (siteObject Z V.unop))).hom (RelativeProj.moduleTensorSection _ _
          (ofRestrictSection _ x) (ofRestrictSection _ y)))) = _
  rw [pushforwardTensorLax_tensorSection, pushforwardComparison_tensorSection]
  have hn := tensorSection_naturality Z.left.sheaf
    (pushforwardComparisonApp t M) (pushforwardComparisonApp t N) V x y
  have hp := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Z.left.sheaf) (O' := T.left.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
    ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N) V
    ((pushforwardComparisonApp t M).val.app V x) ((pushforwardComparisonApp t N).val.app V y)
  change _ = (restrictTensorLax M N).val.app ((Opens.map t.left.toLRSHom.toShHom.hom.base).op.obj V)
    ((ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
        ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N)).val.app V
      ((pushforwardComparisonApp t M ⊗ₘ pushforwardComparisonApp t N).val.app V
        (tensorSection Z.left.sheaf V x y)))
  rw [hn, hp, restrictTensorLax_tensorSection]
  rfl

set_option maxHeartbeats 1600000 in
/-- Naturality of the scheme direct-image tensor comparison, checked on
pure local tensors before using the sheaf tensor universal property. -/
@[reassoc]
theorem schemePushforwardTensor_naturality {X Y : Scheme.{u}} (p : X ⟶ Y)
    {A B C D : X.Modules} (a : A ⟶ B) (b : C ⟶ D) :
    ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C ≫
      (Scheme.Modules.pushforward p).map (a ⊗ₘ b) =
    ((Scheme.Modules.pushforward p).map a ⊗ₘ (Scheme.Modules.pushforward p).map b) ≫
      ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D := by
  apply tensorSection_hom_ext Y.sheaf
  intro V x y
  change (a ⊗ₘ b).val.app ((Opens.map p.toLRSHom.toShHom.hom.base).op.obj V)
      ((ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C).val.app V
          (tensorSection Y.sheaf V x y)) = _
  have h₀ := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Y.sheaf) (O' := X.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C V x y
  rw [h₀]
  change _ = (ModuleSheafification.pushforwardTensorComparison
      (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D).val.app V
    (((Scheme.Modules.pushforward p).map a ⊗ₘ (Scheme.Modules.pushforward p).map b).val.app V
      (tensorSection Y.sheaf V x y))
  rw [tensorSection_naturality Y.sheaf
    ((Scheme.Modules.pushforward p).map a) ((Scheme.Modules.pushforward p).map b) V x y]
  have h₁ := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Y.sheaf) (O' := X.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D V
    (((Scheme.Modules.pushforward p).map a).val.app V x)
    (((Scheme.Modules.pushforward p).map b).val.app V y)
  rw [h₁]
  exact tensorSection_naturality X.sheaf a b
    ((Opens.map p.toLRSHom.toShHom.hom.base).op.obj V) x y

set_option maxHeartbeats 1600000 in
/-- The original restriction comparison commutes with actual scheme pullback.
All four sides are specified maps: scheme tensor pullback, the two input
mates, the target mate, and the algebraic-space tensor pullback comparison.
No local invertibility hypothesis is used. -/
theorem restrictTensorLax_pullback (t : T ⟶ Z) (A B : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).map (restrictTensorLax A B) ≫
        pullbackComparison t (A ⊗ B) ≫
        (Modules.restrictToScheme T).map
          (RelativeProj.pullbackTensorIso (ofOverMap t) A B).hom =
      (Scheme.Modules.pullbackTensorIso t.left
        ((Modules.restrictToScheme Z).obj A) ((Modules.restrictToScheme Z).obj B)).hom ≫
        (pullbackComparison t A ⊗ₘ pullbackComparison t B) ≫
        restrictTensorLax ((Modules.pullback (ofOverMap t)).obj A)
          ((Modules.pullback (ofOverMap t)).obj B) := by
  let L := Scheme.Modules.pullback t.left
  let R := Scheme.Modules.pushforward t.left
  let E := Modules.pullback (ofOverMap t)
  let P := Modules.pushforward (ofOverMap t)
  let C := Modules.restrictToScheme T
  let D := Modules.restrictToScheme Z
  let adj := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let eadj := Modules.pullbackPushforwardAdjunction (ofOverMap t)
  let a : A ⟶ P.obj (E.obj A) := eadj.unit.app A
  let b : B ⟶ P.obj (E.obj B) := eadj.unit.app B
  let k := (RelativeProj.pullbackTensorIso (ofOverMap t) A B).hom
  have he : eadj.unit.app (A ⊗ B) ≫ P.map k =
      (a ⊗ₘ b) ≫ RelativeProj.pushforwardTensorLax (ofOverMap t) (E.obj A) (E.obj B) := by
    exact (eadj.homEquiv _ _).apply_symm_apply _
  have hq (M : (ofOver Z).Modules) :
      adj.homEquiv _ _ (pullbackComparison t M) =
        D.map (eadj.unit.app M) ≫ pushforwardComparisonApp t (E.obj M) :=
    (adj.homEquiv _ _).apply_symm_apply _
  have hs : adj.homEquiv _ _
      (Scheme.Modules.pullbackTensorIso t.left (D.obj A) (D.obj B)).hom =
      (adj.unit.app (D.obj A) ⊗ₘ adj.unit.app (D.obj B)) ≫
        ModuleSheafification.pushforwardTensorComparison
          (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
          (L.obj (D.obj A)) (L.obj (D.obj B)) := by
    rw [show (Scheme.Modules.pullbackTensorIso t.left (D.obj A) (D.obj B)).hom =
      _ from RingedSpace.Hom.pullbackTensorIso_hom_eq_adjunctionTranspose
        t.left.toLRSHom.toShHom (D.obj A) (D.obj B)]
    exact (adj.homEquiv _ _).apply_symm_apply _
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, hq]
  rw [adj.homEquiv_naturality_right, hs, Functor.map_comp]
  change restrictTensorLax A B ≫
      (D.map (eadj.unit.app (A ⊗ B)) ≫
        pushforwardComparisonApp t (E.obj (A ⊗ B))) ≫ R.map (C.map k) = _
  have hn := (pushforwardComparison t).naturality k
  change D.map (P.map k) ≫ pushforwardComparisonApp t (E.obj A ⊗ E.obj B) =
    pushforwardComparisonApp t (E.obj (A ⊗ B)) ≫ R.map (C.map k) at hn
  rw [Category.assoc, Category.assoc, ← hn, ← Category.assoc (D.map _),
    ← D.map_comp, he, D.map_comp]
  simp only [← Category.assoc]
  rw [← restrictTensorLax_naturality a b]
  simp only [Category.assoc]
  rw [pushforwardComparison_tensor]
  rw [schemePushforwardTensor_naturality_assoc]
  simp only [← Category.assoc]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [pullbackComparison_unit t A, pullbackComparison_unit t B]

/-- The actual scheme morphism underlying a chart of a represented space.
Yoneda supplies this morphism without choosing an atlas or factorization. -/
def chartMap (V : smallEtaleSite (ofOver Z)) : V.left ⟶ Z :=
  yonedaEquiv V.hom

@[simp]
theorem chartMap_hom (V : smallEtaleSite (ofOver Z)) :
    ofOverMap (chartMap V) = V.hom := by
  exact yonedaEquiv.symm_apply_apply V.hom

/-- Pullback to the supplied chart, identified with its actual étale
restriction by equality transport and the canonical restriction comparison. -/
def pullbackToChartIso (V : smallEtaleSite (ofOver Z)) (M : (ofOver Z).Modules) :
    (Modules.pullback (ofOverMap (chartMap V))).obj M ≅
      ((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj M) :=
  (eqToIso (congrArg Modules.pullback (chartMap_hom V))).app M ≪≫
    ((@Modules.restrictFunctorIsoPullback S (ofOver V.left) (ofOver Z)
      V.hom V.prop).app M).symm

/-- The actual scheme pullback comparison to the supplied chart module. -/
def chartComparison (V : smallEtaleSite (ofOver Z)) (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullback (chartMap V).left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme V.left).obj
        ((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj M) :=
  pullbackComparison (chartMap V) M ≫
    (Modules.restrictToScheme V.left).map (pullbackToChartIso V M).hom

/-- The tensor target comparison uses the original target mate followed by
the actual space tensor pullback and the two chart restrictions. -/
def chartTensorComparison (V : smallEtaleSite (ofOver Z)) (A B : (ofOver Z).Modules) :
    (Scheme.Modules.pullback (chartMap V).left).obj
        ((Modules.restrictToScheme Z).obj (A ⊗ B)) ⟶
      (Modules.restrictToScheme V.left).obj
        (((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj A) ⊗
          ((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj B)) :=
  pullbackComparison (chartMap V) (A ⊗ B) ≫
    (Modules.restrictToScheme V.left).map
      ((RelativeProj.pullbackTensorIso (ofOverMap (chartMap V)) A B).hom ≫
        ((pullbackToChartIso V A).hom ⊗ₘ (pullbackToChartIso V B).hom))

set_option maxHeartbeats 1600000 in
/-- The chart square for the original comparison, with all three actual
mates and the scheme tensor pullback. This equality holds before assuming
quasi-coherence or affineness of the chart. -/
theorem restrictTensorLax_chartPullback (V : smallEtaleSite (ofOver Z))
    (A B : (ofOver Z).Modules) :
    (Scheme.Modules.pullback (chartMap V).left).map (restrictTensorLax A B) ≫
        chartTensorComparison V A B =
      (Scheme.Modules.pullbackTensorIso (chartMap V).left
        ((Modules.restrictToScheme Z).obj A) ((Modules.restrictToScheme Z).obj B)).hom ≫
        (chartComparison V A ⊗ₘ chartComparison V B) ≫
        restrictTensorLax
          ((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj A)
          ((@Modules.restrictFunctor S (ofOver V.left) (ofOver Z) V.hom V.prop).obj B) := by
  have h := congrArg (fun k ↦ k ≫ (Modules.restrictToScheme V.left).map
    ((pullbackToChartIso V A).hom ⊗ₘ (pullbackToChartIso V B).hom))
      (restrictTensorLax_pullback (chartMap V) A B)
  simp only [Category.assoc] at h
  rw [← restrictTensorLax_naturality] at h
  simpa only [chartTensorComparison, chartComparison, Functor.map_comp,
    ← tensorHom_comp_tensorHom, Category.assoc] using h

/-- Quasi-coherence makes the actual chart mate invertible; no section
preimages or arbitrary isomorphism parameters are used by this declaration. -/
theorem chartComparison_isIso (V : smallEtaleSite (ofOver Z))
    (M : (ofOver Z).Modules) (hM : M.IsQuasicoherent) :
    IsIso (chartComparison V M) := by
  letI : IsIso (pullbackComparison (chartMap V) M) :=
    Modules.SchemeRestriction.pullbackComparison_isIso (chartMap V) M hM
  dsimp only [chartComparison]
  infer_instance

/-- The target comparison is invertible on the actual tensor of two
quasi-coherent modules. Its factors are all specified geometric maps. -/
theorem chartTensorComparison_isIso (V : smallEtaleSite (ofOver Z))
    (A B : (ofOver Z).Modules) (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) :
    IsIso (chartTensorComparison V A B) := by
  letI : A.IsQuasicoherent := hA
  letI : B.IsQuasicoherent := hB
  letI : IsIso (pullbackComparison (chartMap V) (A ⊗ B)) :=
    Modules.SchemeRestriction.pullbackComparison_isIso (chartMap V) (A ⊗ B)
      (Modules.isQuasicoherent_tensorObj A B)
  dsimp only [chartTensorComparison]
  infer_instance

/-- Each member of the supplied common affine étale atlas certifies the
actual scheme pullback of the original map. Local invertibility is obtained
from the two input presentations, rather than taken as a new hypothesis. -/
theorem affinePresentationCommonChart_pullback_isIso
    {A B : (ofOver Z).Modules} (D : A.QuasicoherentData) (E : B.QuasicoherentData)
    (c : affinePresentationCommonChart D E) :
    IsIso ((Scheme.Modules.pullback (chartMap c.chart.obj).left).map
      (restrictTensorLax A B)) := by
  letI := chartComparison_isIso c.chart.obj A D.isQuasicoherent
  letI := chartComparison_isIso c.chart.obj B E.isQuasicoherent
  letI := chartTensorComparison_isIso c.chart.obj A B D.isQuasicoherent E.isQuasicoherent
  letI := affinePresentationCommonChart.restrictTensorLax_isIso D E c
  exact IsIso.of_isIso_fac_right (restrictTensorLax_chartPullback c.chart.obj A B)

/-- The existing common atlas covers, and every member certifies the
actual pullback of the same original comparison. -/
theorem affinePresentationCommonChart_pullback_certificate
    {A B : (ofOver Z).Modules} (D : A.QuasicoherentData) (E : B.QuasicoherentData) :
    (smallEtaleTopology (ofOver Z)).CoversTop
        (fun c : affinePresentationCommonChart D E ↦ c.chart.obj) ∧
      ∀ c : affinePresentationCommonChart D E,
        IsIso ((Scheme.Modules.pullback (chartMap c.chart.obj).left).map
          (restrictTensorLax A B)) :=
  ⟨affinePresentationCommonChart_coversTop D E,
    affinePresentationCommonChart_pullback_isIso D E⟩

/-- The same original map has invertible actual pullback along every
further affine étale refinement, with the unchanged presentation indices. -/
theorem affinePresentationCommonChart_refinement_pullback_isIso
    {A B : (ofOver Z).Modules} (D : A.QuasicoherentData) (E : B.QuasicoherentData)
    (c : affinePresentationCommonChart D E) (W : affineEtaleSite (ofOver Z))
    (a : W.obj ⟶ c.chart.obj) :
    IsIso ((Scheme.Modules.pullback (chartMap W.obj).left).map (restrictTensorLax A B)) :=
  affinePresentationCommonChart_pullback_isIso D E (c.refine W a)

end TensorComparison

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme.TensorDescent

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- Detection for the original specified comparison. Its local hypotheses are
about the actual pullbacks of that morphism, rather than isomorphic objects or
an independently chosen comparison. On the common presentation atlas,
`TensorDescent.affinePresentationCommonChart_pullback_isIso` supplies these
local hypotheses. -/
theorem restrictTensorLax_isIso_of_flat_cover {U : Over S}
    (A B : (ofOver U).Modules) {I : Type*} {V : I → Scheme.{u}}
    (p : ∀ i, V i ⟶ U.left) [∀ i, AlgebraicGeometry.Flat (p i)]
    (hcover : ∀ x : U.left, ∃ i, ∃ y : V i, p i y = x)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (p i)).map (restrictTensorLax A B))) :
    IsIso (restrictTensorLax A B) :=
  RestrictToScheme.TensorDescent.isIso_of_flat_cover (restrictTensorLax A B) p hcover hlocal

/-- The specified tensor comparison descends from the common affine presentation
atlas. The quasi-coherent data are eliminated only inside this proposition. -/
theorem restrictTensorLax_isIso_descent {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] : IsIso (restrictTensorLax A B) := by
  obtain ⟨D⟩ := (inferInstance : A.IsQuasicoherent).nonempty_quasicoherentData
  obtain ⟨E⟩ := (inferInstance : B.IsQuasicoherent).nonempty_quasicoherentData
  let Y := fun c : RestrictToScheme.affinePresentationCommonChart D E ↦ c.chart.obj
  let p := fun c : RestrictToScheme.affinePresentationCommonChart D E ↦
    (RestrictToScheme.TensorDescent.chartMap (Y c)).left
  have hcover : ∀ x : U.left, ∃ c, ∃ y : (Y c).left.left, p c y = x :=
    smallEtaleTopology_covers_points Y
      (RestrictToScheme.affinePresentationCommonChart_coversTop D E)
  let terminalChart : smallEtaleSite (ofOver U) := smallEtaleSite.mk (𝟙 (ofOver U))
  have hp (c : RestrictToScheme.affinePresentationCommonChart D E) :
      AlgebraicGeometry.Etale (p c) := by
    let a : Y c ⟶ terminalChart := MorphismProperty.CostructuredArrow.homMk
      (RestrictToScheme.TensorDescent.chartMap (Y c)) trivial (by
        change ofOverMap (RestrictToScheme.TensorDescent.chartMap (Y c)) ≫
          𝟙 (ofOver U) = (Y c).hom
        rw [Category.comp_id]
        exact RestrictToScheme.TensorDescent.chartMap_hom (Y c))
    exact RestrictToScheme.chartHom_etale a
  letI : ∀ c, AlgebraicGeometry.Flat (p c) := fun c ↦ by
    letI := hp c
    infer_instance
  exact RestrictToScheme.TensorDescent.isIso_of_flat_cover (restrictTensorLax A B) p
    hcover (RestrictToScheme.TensorDescent.affinePresentationCommonChart_pullback_isIso D E)

end AlgebraicGeometry.AlgebraicSpace.Modules
