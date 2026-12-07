module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor

/-!
# The specified comparisons on quasi-coherent modules

The counit and pullback comparisons below are maps of the actual geometric
adjunctions. Invertibility is asserted only on quasi-coherent inputs.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
variable {S : Scheme.{u}} {T Z : Over S}

/-- The extension counit is invertible on quasi-coherent modules. -/
instance counit_isIso (Z : Over S) (M : (ofOver Z).Modules) [M.IsQuasicoherent] : IsIso ((extensionAdjunction Z).counit.app M) :=
  (counitIso Z M).isIso_hom

/-- The unique inverse of the specified unit on quasi-coherent scheme modules.
Its remaining indirect proof debt is the named `extension_unit_isIso` theorem. -/
def unitInverse (Z : Over S) (M : Z.left.Modules) [M.IsQuasicoherent] :
    (Modules.restrictToScheme Z).obj ((extension Z).obj M) ⟶ M := by
  exact @inv _ _ _ _ ((extensionAdjunction Z).unit.app M)
    (extension_unit_isIso Z M inferInstance)

/-- The canonical comparison and its specified inverse give an isomorphism on quasi-coherent inputs. -/
def unitIso (Z : Over S) (M : Z.left.Modules) [M.IsQuasicoherent] : M ≅ (Modules.restrictToScheme Z).obj ((extension Z).obj M) := by
  exact @asIso _ _ _ _ ((extensionAdjunction Z).unit.app M)
    (extension_unit_isIso Z M inferInstance)

/-- The extension unit is invertible on quasi-coherent scheme modules. -/
instance unit_isIso (Z : Over S) (M : Z.left.Modules) [M.IsQuasicoherent] : IsIso ((extensionAdjunction Z).unit.app M) :=
  (unitIso Z M).isIso_hom

/-- Extension of the Zariski pullback maps to the etale pullback by the counit. -/
def extensionPullbackComparison (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    (extension T).obj ((Scheme.Modules.pullback t.left).obj
      ((Modules.restrictToScheme Z).obj M)) ⟶ (Modules.pullback (ofOverMap t)).obj M :=
  (extensionPullbackIso t).hom.app ((Modules.restrictToScheme Z).obj M) ≫
    (Modules.pullback (ofOverMap t)).map ((extensionAdjunction Z).counit.app M)

/-- The extension-pullback comparison is invertible on quasi-coherent modules. -/
instance extensionPullbackComparison_isIso (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] : IsIso (extensionPullbackComparison t M) :=
  ((extensionPullbackIso t).app ((Modules.restrictToScheme Z).obj M) ≪≫
    (Modules.pullback (ofOverMap t)).mapIso (counitIso Z M)).isIso_hom

/-- On QCoh this adjoint map is invertible, without an etale hypothesis on `t`. -/
instance pullbackComparison_isIso (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] : IsIso (pullbackComparison t M) :=
  (restrictPullbackIso t M).isIso_inv

section ChartRefinement

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The extension/pullback comparison is the extension-adjoint transpose of
the scheme restriction/pullback comparison. -/
theorem extensionPullbackComparison_transpose (t : T ⟶ Z) (N : (ofOver Z).Modules) :
    (extensionAdjunction T).homEquiv _ _ (extensionPullbackComparison t N) =
      pullbackComparison t N := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let B := extensionAdjunction T
  let C := extensionAdjunction Z
  let D := Modules.pullbackPushforwardAdjunction (ofOverMap t)
  apply (A.homEquiv _ _).injective
  rw [← Equiv.trans_apply,
    ← congrFun (congrFun (Adjunction.comp_homEquiv A B) _) _]
  change (A.comp B).homEquiv _ _
    ((extensionPullbackIso t).hom.app _ ≫
      (Modules.pullback (ofOverMap t)).map (C.counit.app N)) = _
  dsimp only [extensionPullbackIso]
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_unit]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change C.homEquiv _ _
      (D.homEquiv _ _ ((Modules.pullback (ofOverMap t)).map (C.counit.app N))) ≫
        (pushforwardComparisonIso t).hom.app ((Modules.pullback (ofOverMap t)).obj N) = _
  have hn := D.unit.naturality (C.counit.app N)
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj] at hn
  rw [D.homEquiv_unit, ← hn,
    C.homEquiv_naturality_right, ← C.homEquiv_symm_id N,
    Equiv.apply_symm_apply]
  simp only [Category.id_comp]
  exact (A.homEquiv _ _).apply_symm_apply _ |>.symm

/-- The actual extension counit is compatible with the specified pullback mate. -/
@[reassoc]
theorem extensionPullbackIso_counit (t : T ⟶ Z) (N : (ofOver Z).Modules) :
    (extension T).map (pullbackComparison t N) ≫
        (extensionAdjunction T).counit.app ((Modules.pullback (ofOverMap t)).obj N) =
      extensionPullbackComparison t N := by
  exact (congrArg ((extensionAdjunction T).homEquiv _ _).symm
    (extensionPullbackComparison_transpose t N)).symm.trans
      (((extensionAdjunction T).homEquiv _ _).symm_apply_apply _)

/-- Transport the source chart module to a refinement, using the actual
restriction/pullback and composition comparisons. -/
def chartPullbackIso {X : AlgebraicSpace S} {W U : smallEtaleSite X}
    (u : W ⟶ U) (M : X.Modules) :
    (Modules.pullback (ofOverMap u.left)).obj
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ≅
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) :=
  ((Modules.restrictFunctorIsoPullback (ofOverMap u.left)).app _).symm ≪≫
    (chartRestrictionIso u).app M

/-- The specified scheme-module transport on a refinement. -/
def chartSchemePullbackComparison {X : AlgebraicSpace S} {W U : smallEtaleSite X}
    (u : W ⟶ U) (M : X.Modules) :
    (Scheme.Modules.pullback u.left.left).obj
        ((Modules.restrictToScheme U.left).obj
          ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)) ⟶
      (Modules.restrictToScheme W.left).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) :=
  pullbackComparison u.left _ ≫
    (Modules.restrictToScheme W.left).map (chartPullbackIso u M).hom

/-- Transport between the two actual extension objects over a refinement.
Its data are the existing extension/pullback isomorphism and the forward
scheme comparison; no local inverse or counit invertibility is used. -/
def chartExtensionTransport {X : AlgebraicSpace S} {W U : smallEtaleSite X}
    (u : W ⟶ U) (M : X.Modules) :
    (Modules.pullback (ofOverMap u.left)).obj
        ((extension U.left).obj ((Modules.restrictToScheme U.left).obj
          ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M))) ⟶
      (extension W.left).obj ((Modules.restrictToScheme W.left).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)) :=
  (extensionPullbackIso u.left).inv.app _ ≫
    (extension W.left).map (chartSchemePullbackComparison u M)

/-- On QCoh, scheme transport along a refinement is invertible. -/
instance chartSchemePullbackComparison_isIso {X : AlgebraicSpace S}
    {W U : smallEtaleSite X} (u : W ⟶ U) (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (chartSchemePullbackComparison u M) := by
  dsimp only [chartSchemePullbackComparison]
  infer_instance

/-- The specified extension transport is invertible on QCoh, using only
the pre-existing restriction/pullback comparison. -/
instance chartExtensionTransport_isIso {X : AlgebraicSpace S}
    {W U : smallEtaleSite X} (u : W ⟶ U) (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (chartExtensionTransport u M) := by
  dsimp only [chartExtensionTransport]
  letI : IsIso ((extensionPullbackIso u.left).inv.app
      ((Modules.restrictToScheme U.left).obj
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M))) :=
    ((extensionPullbackIso u.left).app _).isIso_inv
  infer_instance

/-- The specified transport commutes with the two counits. -/
@[reassoc]
theorem chartExtensionTransport_counit {X : AlgebraicSpace S}
    {W U : smallEtaleSite X} (u : W ⟶ U) (M : X.Modules) :
    chartExtensionTransport u M ≫ (extensionAdjunction W.left).counit.app
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) =
      (Modules.pullback (ofOverMap u.left)).map
          ((extensionAdjunction U.left).counit.app
            ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)) ≫
        (chartPullbackIso u M).hom := by
  dsimp only [chartExtensionTransport, chartSchemePullbackComparison]
  have hn := (extensionAdjunction W.left).counit.naturality (chartPullbackIso u M).hom
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hn
  rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, hn]
  rw [← Category.assoc ((extension W.left).map _), extensionPullbackIso_counit]
  dsimp only [extensionPullbackComparison]
  simp only [← Category.assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.comp_obj, Category.id_comp]

/-- Local inverses from arbitrary presentations commute with every chart
refinement under the specified extension transport. -/
theorem chartExtensionLocalInverse_refinement {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U : smallEtaleSite X} (u : W ⟶ U)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over W) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (Q : (M.over W).Presentation) :
    (Modules.pullback (ofOverMap u.left)).map (chartExtensionLocalInverse M U P) ≫
        chartExtensionTransport u M =
      (chartPullbackIso u M).hom ≫ chartExtensionLocalInverse M W Q := by
  have cancel {A : (ofOver W.left).Modules}
      {f g : A ⟶ (extension W.left).obj ((Modules.restrictToScheme W.left).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M))}
      (h : f ≫ (extensionAdjunction W.left).counit.app _ =
        g ≫ (extensionAdjunction W.left).counit.app _) : f = g := by
    have h' := congrArg (fun k ↦ k ≫ chartExtensionLocalInverse M W Q) h
    simpa only [CategoryTheory.Functor.comp_obj, Category.assoc, counit_chartExtensionLocalInverse,
      Category.comp_id] using h'
  apply cancel
  rw [Category.assoc, chartExtensionTransport_counit, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, chartExtensionLocalInverse_counit, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc, chartExtensionLocalInverse_counit,
    Category.comp_id]

/-- View a local inverse on a refinement as a map with the source chart's
original module. All three factors are specified geometric maps. -/
def chartTransportedLocalInverse {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U : smallEtaleSite X} (u : W ⟶ U)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) ⟶
      (extension W.left).obj ((Modules.restrictToScheme W.left).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)) :=
  (chartPullbackIso u M).inv ≫
    (Modules.pullback (ofOverMap u.left)).map (chartExtensionLocalInverse M U P) ≫
      chartExtensionTransport u M

/-- A transported inverse cancels the counit on an arbitrary refinement;
no presentation on the refinement is required. -/
@[reassoc (attr := simp)]
theorem chartTransportedLocalInverse_counit {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U : smallEtaleSite X} (u : W ⟶ U)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    chartTransportedLocalInverse M u P ≫ (extensionAdjunction W.left).counit.app
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) = 𝟙 _ := by
  dsimp only [chartTransportedLocalInverse]
  rw [Category.assoc, Category.assoc, chartExtensionTransport_counit,
    ← Category.assoc ((Modules.pullback _).map _), ← CategoryTheory.Functor.map_comp,
    chartExtensionLocalInverse_counit, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- The counit also cancels the transported inverse on every refinement. -/
@[reassoc (attr := simp)]
theorem counit_chartTransportedLocalInverse {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U : smallEtaleSite X} (u : W ⟶ U)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    (extensionAdjunction W.left).counit.app
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) ≫
      chartTransportedLocalInverse M u P = 𝟙 _ := by
  apply (cancel_epi (chartExtensionTransport u M)).mp
  rw [← Category.assoc, chartExtensionTransport_counit]
  dsimp only [chartTransportedLocalInverse]
  rw [Category.assoc, ← Category.assoc (chartPullbackIso u M).hom,
    Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, counit_chartExtensionLocalInverse, CategoryTheory.Functor.map_id]
  simp only [CategoryTheory.Functor.comp_obj, Category.id_comp, Category.comp_id]

/-- Transport of a local inverse agrees with descent from any presentation
on the refinement. -/
theorem chartTransportedLocalInverse_eq {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U : smallEtaleSite X} (u : W ⟶ U)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over W) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (Q : (M.over W).Presentation) :
    chartTransportedLocalInverse M u P = chartExtensionLocalInverse M W Q := by
  dsimp only [chartTransportedLocalInverse]
  rw [chartExtensionLocalInverse_refinement M u P Q]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Different chart presentations give the same actual local map on every
common refinement. No presentation or local inverse on the refinement is an input. -/
theorem chartExtensionLocalInverse_commonRefinement {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] {W U V : smallEtaleSite X} (u : W ⟶ U) (v : W ⟶ V)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over V) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (Q : (M.over V).Presentation) :
    chartTransportedLocalInverse M u P = chartTransportedLocalInverse M v Q := by
  calc
    chartTransportedLocalInverse M u P =
        chartTransportedLocalInverse M u P ≫
          ((extensionAdjunction W.left).counit.app _ ≫
            chartTransportedLocalInverse M v Q) := by
      rw [counit_chartTransportedLocalInverse]
      simp only [CategoryTheory.Functor.comp_obj, Category.comp_id]
    _ = chartTransportedLocalInverse M v Q := by
      rw [← Category.assoc, chartTransportedLocalInverse_counit, Category.id_comp]

end ChartRefinement

/-- QCoh tensor powers restrict by the actual lax unit/tensor maps. -/
def tensorPowerComparison (Z : Over S) (L : (ofOver Z).Modules) (n : ℕ) :
    RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n ⟶
      (Modules.restrictToScheme Z).obj (tensorPowerUnit L n) :=
  Nat.rec (unitMap Z)
    (fun k rec ↦ (𝟙 _ ⊗ₘ rec) ≫ Modules.restrictTensorLax L (tensorPowerUnit L k)) n

/-- The recursive tensor-power comparison is bijective on sections of quasi-coherent inputs. -/
theorem tensorPowerComparison_bijective (Z : Over S) (L : (ofOver Z).Modules)
    [L.IsQuasicoherent] (n : ℕ) (V : Z.left.Opensᵒᵖ) :
    Function.Bijective ((tensorPowerComparison Z L n).val.app V).hom := by
  have hqc : ∀ k, (tensorPowerUnit L k).IsQuasicoherent := by
    intro k
    induction k with
    | zero =>
        change (SheafOfModules.unit (structureSheaf (ofOver Z))).IsQuasicoherent
        infer_instance
    | succ k ih =>
        letI := ih
        change (L ⊗ tensorPowerUnit L k).IsQuasicoherent
        infer_instance
  have hiso : ∀ k, IsIso (tensorPowerComparison Z L k) := by
    intro k
    induction k with
    | zero =>
        change IsIso (unitMap Z)
        infer_instance
    | succ k ih =>
        letI := ih
        letI := hqc k
        change IsIso ((𝟙 _ ⊗ₘ tensorPowerComparison Z L k) ≫
          Modules.restrictTensorLax L (tensorPowerUnit L k))
        exact ((Iso.refl _ ⊗ᵢ asIso (tensorPowerComparison Z L k)) ≪≫
          Modules.restrictTensorIso L (tensorPowerUnit L k)).isIso_hom
  letI := hiso n
  exact ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation Z.left.ringCatSheaf V).map (tensorPowerComparison Z L n))

/-- Sectionwise preimages of the canonical comparison, with zero fallback, define its inverse. -/
def tensorPowerInverse (Z : Over S) (L : (ofOver Z).Modules) [L.IsQuasicoherent] (n : ℕ) :
    (Modules.restrictToScheme Z).obj (tensorPowerUnit L n) ⟶ RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n := by
  let A := RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n
  let B := (Modules.restrictToScheme Z).obj (tensorPowerUnit L n)
  let f : A ⟶ B := tensorPowerComparison Z L n
  let inv := fun (V : Z.left.Opensᵒᵖ) ↦ preimageOr 0 (fun x ↦ (f.val.app V).hom x)
  have laws :
      (∀ V (x y : B.val.obj V), inv V (x + y) = inv V x + inv V y) ∧
      (∀ V (r : Z.left.ringCatSheaf.obj.obj V) (x : B.val.obj V), inv V (r • x) = r • inv V x) ∧
      (∀ {V W : Z.left.Opensᵒᵖ} (i : V ⟶ W) (x : B.val.obj V),
        A.val.map i (inv V x) = inv W (B.val.map i x)) := by
    have hbij (V : Z.left.Opensᵒᵖ) : Function.Bijective (fun x ↦ (f.val.app V).hom x) :=
      tensorPowerComparison_bijective Z L n V
    have hright (V : Z.left.Opensᵒᵖ) :
        Function.RightInverse (inv V) (fun x ↦ (f.val.app V).hom x) :=
      preimageOr_rightInverse 0 _ (hbij V).2
    refine ⟨?_, ?_, ?_⟩
    · intro V x y
      apply (hbij V).1
      calc
        (f.val.app V).hom (inv V (x + y)) = x + y := hright V _
        _ = (f.val.app V).hom (inv V x) + (f.val.app V).hom (inv V y) :=
          (congrArg₂ (· + ·) (hright V x) (hright V y)).symm
        _ = (f.val.app V).hom (inv V x + inv V y) :=
          ((f.val.app V).hom.map_add _ _).symm
    · intro V r x
      apply (hbij V).1
      calc
        (f.val.app V).hom (inv V (r • x)) = r • x := hright V _
        _ = r • (f.val.app V).hom (inv V x) :=
          (congrArg (r • ·) (hright V x)).symm
        _ = (f.val.app V).hom (r • inv V x) :=
          ((f.val.app V).hom.map_smul r _).symm
    · intro V W i x
      apply (hbij W).1
      exact (PresheafOfModules.naturality_apply f.val i (inv V x)).trans
        ((congrArg (fun y ↦ B.val.map i y) (hright V x)).trans (hright W _).symm)
  exact { val := {
    app := fun V ↦ @ModuleCat.ofHom (Z.left.ringCatSheaf.obj.obj V) _
      (B.val.obj V) (A.val.obj V)
      (B.val.obj V).isAddCommGroup (B.val.obj V).isModule
      (A.val.obj V).isAddCommGroup (A.val.obj V).isModule {
      toFun := inv V
      map_add' := laws.1 V
      map_smul' := laws.2.1 V }
    naturality := by
      intro V W i
      ext x
      exact (laws.2.2 i x).symm } }

/-- The canonical comparison and its specified inverse give an isomorphism on quasi-coherent inputs. -/
def tensorPowerIso (Z : Over S) (L : (ofOver Z).Modules) [L.IsQuasicoherent] (n : ℕ) : RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n ≅ (Modules.restrictToScheme Z).obj (tensorPowerUnit L n) := by
  let hom : RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n ⟶ (Modules.restrictToScheme Z).obj (tensorPowerUnit L n) := tensorPowerComparison Z L n
  let inv : (Modules.restrictToScheme Z).obj (tensorPowerUnit L n) ⟶ RingedSpace.TensorPower.sheaf ((Modules.restrictToScheme Z).obj L) n := tensorPowerInverse Z L n
  have laws : hom ≫ inv = 𝟙 _ ∧ inv ≫ hom = 𝟙 _ := by
    constructor
    · apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro V
      ext x
      exact preimageOr_apply 0 _ (tensorPowerComparison_bijective Z L n V).1 x
    · apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro V
      ext x
      exact preimageOr_rightInverse 0 _ (tensorPowerComparison_bijective Z L n V).2 x
  exact ⟨hom, inv, laws.1, laws.2⟩

/-- The recursive tensor-power comparison is invertible on quasi-coherent modules. -/
instance tensorPowerComparison_isIso (Z : Over S) (L : (ofOver Z).Modules) [L.IsQuasicoherent] (n : ℕ) : IsIso (tensorPowerComparison Z L n) :=
  (tensorPowerIso Z L n).isIso_hom

/-- An invertible module on this small etale site is quasi-coherent. -/
theorem invertible_isQuasicoherent (Z : Over S) (L : (ofOver Z).Modules)
    (hL : isInvertibleObject L) : L.IsQuasicoherent := by
  letI := hL
  exact Modules.isQuasicoherent_of_isInvertible L

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

