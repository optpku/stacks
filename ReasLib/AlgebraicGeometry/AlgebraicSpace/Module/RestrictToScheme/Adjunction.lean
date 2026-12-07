module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
import Mathlib.CategoryTheory.Sites.LocalProperties

/-!
# Quasi-coherent unit and counit of extension and restriction

These properties are kept next to the specified extension/restriction adjunction.
The unit uses the explicit comparison with represented pullback sections.
The counit is constructed on local presentations and detected on their covering
family by the sheaf gluing theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
variable {S : Scheme.{u}}

/-- The original quasi-coherent input supplies quasi-coherence on each chart.
Transport its local presentations along the specified restriction/pullback
comparison, without requiring binary products of the presentation site. -/
instance chartModule_isQuasicoherent {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] (U : smallEtaleSite X) :
    ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).IsQuasicoherent := by
  let e := @Modules.restrictIsoPullback S (ofOver U.left) X M U.hom U.prop
  have h := Modules.pullback_isQuasicoherent U.hom M
  obtain ⟨q⟩ := h.nonempty_quasicoherentData
  refine ⟨⟨{ I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }⟩⟩
  intro i
  let f := e.inv.over (q.X i)
  haveI : IsIso f := inferInstanceAs
    (IsIso ((SheafOfModules.overFunctor _ (q.X i)).map e.inv))
  letI : Epi f := CategoryTheory.IsIso.epi_of_iso f
  letI : Mono f := CategoryTheory.IsIso.mono_of_iso f
  let generators := (q.presentation i).generators.ofEpi f
  let k : CategoryTheory.Limits.kernel (q.presentation i).generators.π ≅
      CategoryTheory.Limits.kernel generators.π :=
    (CategoryTheory.Limits.kernelCompMono _ f).symm.trans
      (eqToIso (by simp [generators]))
  letI : Epi k.hom := CategoryTheory.IsIso.epi_of_iso k.hom
  exact ⟨generators, (q.presentation i).relations.ofEpi k.hom⟩

/-- Scheme restriction of a chart inherits quasi-coherence from the original
input, so the local inverse needs no additional local QCoh assumption. -/
instance chartSchemeModule_isQuasicoherent {X : AlgebraicSpace S} (M : X.Modules)
    [M.IsQuasicoherent] (U : smallEtaleSite X) :
    ((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent :=
  Modules.restrictToScheme_isQuasicoherent U.left _ inferInstance

/-- On QCoh, the actual extension/restriction adjunction unit is invertible.
This is the Zariski/small-étale comparison on quasi-coherent coefficients
(Stacks 03M3, using the scheme comparison recalled in its proof). -/
theorem extension_unit_isIso (Z : Over S) (M : Z.left.Modules)
    (hM : M.IsQuasicoherent) : IsIso ((extensionAdjunction Z).unit.app M) := by
  letI : IsIso (extensionToRepresentedModule Z M hM) :=
    (extensionRepresentedModuleIso Z M hM).isIso_hom
  exact IsIso.of_isIso_fac_right (extensionToRepresentedModule_transpose Z M hM)

/-- The explicit retraction from the represented comparison is also a right
inverse of the original unit. -/
theorem extensionUnitRetraction_unit (Z : Over S) (M : Z.left.Modules)
    (hM : M.IsQuasicoherent) :
    extensionUnitRetraction Z M hM ≫ (extensionAdjunction Z).unit.app M = 𝟙 _ := by
  letI : IsIso ((extensionAdjunction Z).unit.app M) := extension_unit_isIso Z M hM
  exact (congrArg (fun r ↦ r ≫ (extensionAdjunction Z).unit.app M)
    (IsIso.eq_inv_of_hom_inv_id (extensionUnitRetraction_id Z M hM))).trans
      (IsIso.inv_hom_id ((extensionAdjunction Z).unit.app M))

/-- Cancellation against the counit on globally generated sources. Restriction
detects these maps on the terminal chart; the unit comparison supplies
cancellation after restriction. No counit invertibility theorem is used. -/
theorem extensionCounit_hom_ext (Z : Over S) (N : (ofOver Z).Modules)
    (hRN : ((Modules.restrictToScheme Z).obj N).IsQuasicoherent) {A : (ofOver Z).Modules} (σ : A.GeneratingSections)
    {f g : A ⟶ (extension Z).obj ((Modules.restrictToScheme Z).obj N)}
    (h : f ≫ (extensionAdjunction Z).counit.app N =
      g ≫ (extensionAdjunction Z).counit.app N) : f = g := by
  let R := Modules.restrictToScheme Z
  letI : IsIso ((extensionAdjunction Z).unit.app (R.obj N)) :=
    extension_unit_isIso Z (R.obj N) hRN
  haveI : IsIso (R.map ((extensionAdjunction Z).counit.app N)) :=
    IsIso.of_isIso_fac_left ((extensionAdjunction Z).right_triangle_components N)
  apply restriction_hom_ext_of_generatingSections Z σ
  apply (cancel_mono (R.map ((extensionAdjunction Z).counit.app N))).mp
  change R.map f ≫ R.map ((extensionAdjunction Z).counit.app N) =
    R.map g ≫ R.map ((extensionAdjunction Z).counit.app N)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg R.map h

set_option maxHeartbeats 800000 in
/-- The specified lifted generators kill the actual chart relations. -/
@[reassoc (attr := simp)]
theorem chartRelationMap_extensionGeneratorLift {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    chartRelationMap M U P ≫ chartExtensionGeneratorLift M U P = 0 := by
  let σ : (SheafOfModules.free (R := structureSheaf (ofOver U.left))
      (chartPresentation M U P).relations.I).GeneratingSections :=
    { I := (chartPresentation M U P).relations.I
      s := SheafOfModules.freeSection
      epi := SheafOfModules.free_tautological_sections_epi _ }
  apply extensionCounit_hom_ext U.left _ inferInstance σ
  rw [Category.assoc, chartExtensionGeneratorLift_counit,
    chartRelationMap_comp_generators, CategoryTheory.Limits.zero_comp]

/-- The local inverse is the cokernel descent of the specified generator lift.
Neither the generator map nor its relation law is supplied by the caller. -/
def chartExtensionLocalInverse {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ⟶
      (extension U.left).obj ((Modules.restrictToScheme U.left).obj
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)) :=
  chartPresentationDesc M U P (chartExtensionGeneratorLift M U P)
    (chartRelationMap_extensionGeneratorLift M U P)

/-- Descent retains the specified lift on generators. -/
@[reassoc (attr := simp)]
theorem chartExtensionLocalInverse_generators {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    (chartPresentation M U P).generators.π ≫ chartExtensionLocalInverse M U P =
      chartExtensionGeneratorLift M U P :=
  chartPresentationDesc_fac M U P _ _

/-- The descended local map is a left inverse of the specified counit. -/
@[reassoc (attr := simp)]
theorem chartExtensionLocalInverse_counit {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    chartExtensionLocalInverse M U P ≫ (extensionAdjunction U.left).counit.app
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) = 𝟙 _ := by
  apply chartPresentation_hom_ext M U P
  rw [← Category.assoc, chartExtensionLocalInverse_generators,
    chartExtensionGeneratorLift_counit, Category.comp_id]

/-- The specified counit is also a left inverse of the local descent. -/
@[reassoc (attr := simp)]
theorem counit_chartExtensionLocalInverse {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    (extensionAdjunction U.left).counit.app
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ≫
        chartExtensionLocalInverse M U P = 𝟙 _ := by
  let N := (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M
  let R := Modules.restrictToScheme U.left
  let η := (extensionAdjunction U.left).unit.app (R.obj N)
  let ε := (extensionAdjunction U.left).counit.app N
  letI : IsIso η := extension_unit_isIso U.left (R.obj N) inferInstance
  haveI : IsIso (R.map ε) :=
    IsIso.of_isIso_fac_left ((extensionAdjunction U.left).right_triangle_components N)
  have hd : R.map (chartExtensionLocalInverse M U P) = η := by
    apply (cancel_mono (R.map ε)).mp
    rw [← R.map_comp, chartExtensionLocalInverse_counit, R.map_id]
    exact ((extensionAdjunction U.left).right_triangle_components N).symm
  apply ((extensionAdjunction U.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, (extensionAdjunction U.left).right_triangle_components N,
    Category.id_comp]
  exact hd.trans ((congrArg (fun k ↦ η ≫ k) (R.map_id _)).trans
    (Category.comp_id η)).symm

/-- Equal local linear expressions have equal lifted values. The statement is
sectionwise and therefore applies after any covering restriction as well. -/
theorem chartExtensionGeneratorLift_independent {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) (V : (smallEtaleSite (ofOver U.left))ᵒᵖ)
    (x y : (SheafOfModules.free (R := structureSheaf (ofOver U.left))
      (chartPresentation M U P).generators.I).val.obj V)
    (h : (((chartPresentation M U P).generators.π).val.app V).hom x =
      (((chartPresentation M U P).generators.π).val.app V).hom y) :
    ((chartExtensionGeneratorLift M U P).val.app V).hom x =
      ((chartExtensionGeneratorLift M U P).val.app V).hom y := by
  have hx := congrArg (fun f ↦ (f.val.app V).hom x)
    (chartExtensionLocalInverse_generators M U P)
  have hy := congrArg (fun f ↦ (f.val.app V).hom y)
    (chartExtensionLocalInverse_generators M U P)
  exact hx.symm.trans ((congrArg ((chartExtensionLocalInverse M U P).val.app V).hom h).trans hy)

/-- The actual descended map commutes with restriction of sections. -/
theorem chartExtensionLocalInverse_restrict {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (i : V ⟶ W)
    (x : ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).val.obj V) :
    ((chartExtensionLocalInverse M U P).val.app W).hom
      ((((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).val.map i).hom x) =
    (((extension U.left).obj ((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M))).val.map i).hom
        (((chartExtensionLocalInverse M U P).val.app V).hom x) :=
  PresheafOfModules.naturality_apply (chartExtensionLocalInverse M U P).val i x

/-- Local descent is independent of the chosen presentation on this chart. -/
theorem chartExtensionLocalInverse_independent {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P Q : (M.over U).Presentation) :
    chartExtensionLocalInverse M U P = chartExtensionLocalInverse M U Q := by
  apply extensionCounit_hom_ext U.left _ inferInstance
    (chartPresentation M U P).generators
  rw [chartExtensionLocalInverse_counit, chartExtensionLocalInverse_counit]

/-- A supplied local presentation gives a two-sided inverse to the actual chart
counit. The inverse is the descended generator lift constructed above. -/
theorem chartExtensionCounit_isIso {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    IsIso ((extensionAdjunction U.left).counit.app
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)) := by
  exact ⟨⟨chartExtensionLocalInverse M U P,
    counit_chartExtensionLocalInverse M U P,
    chartExtensionLocalInverse_counit M U P⟩⟩

section CounitDescent

set_option backward.defeqAttrib.useBackward true

/-- The counit commutes with scheme base change under the specified
extension comparison. This identity is a calculation with the two adjunctions;
it uses no counit invertibility statement. -/
@[reassoc]
theorem extensionCounit_pullback {T Z : Over S} (t : T ⟶ Z)
    (N : (ofOver Z).Modules) :
    (extension T).map (pullbackComparison t N) ≫
        (extensionAdjunction T).counit.app ((Modules.pullback (ofOverMap t)).obj N) =
      (extensionPullbackIso t).hom.app ((Modules.restrictToScheme Z).obj N) ≫
        (Modules.pullback (ofOverMap t)).map ((extensionAdjunction Z).counit.app N) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let B := extensionAdjunction T
  let C := extensionAdjunction Z
  let D := Modules.pullbackPushforwardAdjunction (ofOverMap t)
  have ht : B.homEquiv _ _
      ((extensionPullbackIso t).hom.app _ ≫
        (Modules.pullback (ofOverMap t)).map (C.counit.app N)) =
      pullbackComparison t N := by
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
          (pushforwardComparisonIso t).hom.app
            ((Modules.pullback (ofOverMap t)).obj N) = _
    have hn := D.unit.naturality (C.counit.app N)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hn
    rw [D.homEquiv_unit, ← hn,
      C.homEquiv_naturality_right, ← C.homEquiv_symm_id N,
      Equiv.apply_symm_apply]
    simp only [Category.id_comp]
    exact (A.homEquiv _ _).apply_symm_apply _ |>.symm
  exact (congrArg (B.homEquiv _ _).symm ht).symm.trans
    ((B.homEquiv _ _).symm_apply_apply _)

/-- Local presentations invert the pullback of the original counit, not just
an independently constructed counit on the chart. The base-change square
identifies the two actual maps. -/
theorem extensionCounit_chart_isIso (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] (U : smallEtaleSite (ofOver Z))
    [CategoryTheory.HasSheafify ((smallEtaleTopology (ofOver Z)).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    IsIso ((@Modules.restrictFunctor S (ofOver U.left) (ofOver Z) U.hom U.prop).map
      ((extensionAdjunction Z).counit.app M)) := by
  let t : U.left ⟶ Z := yonedaEquiv U.hom
  have ht : ofOverMap t = U.hom := by
    exact yonedaEquiv.symm_apply_apply U.hom
  let N := (@Modules.restrictFunctor S (ofOver U.left) (ofOver Z) U.hom U.prop).obj M
  let L := Modules.pullback (ofOverMap t)
  let e : N ≅ L.obj M :=
    (Modules.restrictIsoPullback M U.hom).trans
      ((eqToIso (congrArg Modules.pullback ht)).symm.app M)
  letI : N.IsQuasicoherent := chartModule_isQuasicoherent M U
  letI : ((Modules.restrictToScheme U.left).obj N).IsQuasicoherent :=
    Modules.restrictToScheme_isQuasicoherent U.left N inferInstance
  letI : IsIso ((extensionAdjunction U.left).counit.app N) :=
    chartExtensionCounit_isIso M U P
  haveI : IsIso ((extensionAdjunction U.left).counit.app (L.obj M)) :=
    IsIso.of_isIso_fac_left ((extensionAdjunction U.left).counit.naturality e.hom)
  haveI : IsIso (pullbackComparison t M) := (restrictPullbackIso t M).isIso_inv
  haveI : IsIso (L.map ((extensionAdjunction Z).counit.app M)) :=
    IsIso.of_isIso_fac_left (extensionCounit_pullback t M).symm
  haveI : IsIso ((Modules.pullback U.hom).map
      ((extensionAdjunction Z).counit.app M)) := by
    have h := (inferInstance : IsIso (L.map ((extensionAdjunction Z).counit.app M)))
    change IsIso ((Modules.pullback (ofOverMap t)).map
      ((extensionAdjunction Z).counit.app M)) at h
    rwa [ht] at h
  exact (NatIso.isIso_map_iff
    (@Modules.restrictFunctorIsoPullback S (ofOver U.left) (ofOver Z) U.hom U.prop)
    ((extensionAdjunction Z).counit.app M)).2 inferInstance

/-- Chart restrictions on a covering family detect isomorphisms. The proof
forgets only module structure: mathlib glues the local inverses as additive
sheaf maps and checks the two inverse identities by sheaf locality. -/
theorem isIso_of_chartRestriction_coversTop {X : AlgebraicSpace S}
    {I : Type*} {U : I → smallEtaleSite X} (hU : (smallEtaleTopology X).CoversTop U)
    {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ i, IsIso
      ((@Modules.restrictFunctor S (ofOver (U i).left) X (U i).hom (U i).prop).map f)) :
    IsIso f := by
  let a := (SheafOfModules.toSheaf (structureSheaf X)).map f
  have ha (i : I) : IsIso
      (((smallEtaleTopology X).overPullback AddCommGrpCat.{u} (U i)).map a) := by
    haveI : IsIso ((sliceModules (U i)).map (f.over (U i))) :=
      (NatIso.isIso_map_iff (sliceRestrictionIso (U i)) f).2 (hf i)
    letI : (sliceModules (U i)).IsEquivalence :=
      (sliceModulesEquivalence (U i)).isEquivalence_functor
    haveI : IsIso (f.over (U i)) :=
      isIso_of_reflects_iso (f.over (U i)) (sliceModules (U i))
    exact inferInstanceAs
      (IsIso ((SheafOfModules.toSheaf ((structureSheaf X).over (U i))).map
        (f.over (U i))))
  haveI : IsIso a := CategoryTheory.Sheaf.isIso_of_coversTop hU ha
  apply Modules.isIso_of_chart_app f
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (a.hom.app (Opposite.op V))

/-- On QCoh, the actual extension/restriction counit is invertible. Its
local inverses come from the supplied local presentations; the base-change
identity identifies their counits with restrictions of this very counit.
The covering-family sheaf theorem glues these unique inverses. No global
presentation, QCoh faithfulness, or kernel/cokernel closure is used. -/
theorem extension_counit_isIso (U : Over S) (M : (ofOver U).Modules)
    (hM : M.IsQuasicoherent) : IsIso ((extensionAdjunction U).counit.app M) := by
  letI : M.IsQuasicoherent := hM
  obtain ⟨q⟩ := hM.nonempty_quasicoherentData
  apply isIso_of_chartRestriction_coversTop q.coversTop
  intro i
  letI := smallEtaleOver_hasSheafify (ofOver U) (q.X i)
  exact extensionCounit_chart_isIso U M (q.X i) (q.presentation i)

end CounitDescent

/-- The unique inverse of the specified counit on QCoh, using its named
invertibility certificate. -/
def counitInverse (Z : Over S) (M : (ofOver Z).Modules) [M.IsQuasicoherent] :
    M ⟶ (extension Z).obj ((Modules.restrictToScheme Z).obj M) := by
  exact @inv _ _ _ _ ((extensionAdjunction Z).counit.app M)
    (extension_counit_isIso Z M inferInstance)

/-- The isomorphism associated to the actual extension/restriction counit. -/
def counitIso (Z : Over S) (M : (ofOver Z).Modules) [M.IsQuasicoherent] :
    (extension Z).obj ((Modules.restrictToScheme Z).obj M) ≅ M := by
  exact @asIso _ _ _ _ ((extensionAdjunction Z).counit.app M)
    (extension_counit_isIso Z M inferInstance)

@[simp]
theorem counitIso_hom (Z : Over S) (M : (ofOver Z).Modules) [M.IsQuasicoherent] :
    (counitIso Z M).hom = (extensionAdjunction Z).counit.app M := rfl

@[simp]
theorem counitIso_inv (Z : Over S) (M : (ofOver Z).Modules) [M.IsQuasicoherent] :
    (counitIso Z M).inv = counitInverse Z M := rfl

/-- The inverse cancels the specified counit on the extension object. -/
@[reassoc (attr := simp)]
theorem counit_counitInverse (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] :
    (extensionAdjunction Z).counit.app M ≫ counitInverse Z M = 𝟙 _ :=
  (counitIso Z M).hom_inv_id

/-- The specified counit cancels its inverse on the original QCoh module. -/
@[reassoc (attr := simp)]
theorem counitInverse_counit (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] :
    counitInverse Z M ≫ (extensionAdjunction Z).counit.app M = 𝟙 M :=
  (counitIso Z M).inv_hom_id

/-- The inverse obtained from any supplied chart presentation is the unique
inverse of the specified counit. Thus the global certificate retains the
explicit generator construction, independently of the presentation. -/
theorem chartExtensionLocalInverse_eq_counitInverse {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [CategoryTheory.HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).IsQuasicoherent]
    [((Modules.restrictToScheme U.left).obj
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)).IsQuasicoherent]
    (P : (M.over U).Presentation) :
    chartExtensionLocalInverse M U P =
      counitInverse U.left
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) := by
  let N := (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M
  letI : IsIso ((extensionAdjunction U.left).counit.app N) :=
    extension_counit_isIso U.left N inferInstance
  apply (cancel_mono ((extensionAdjunction U.left).counit.app N)).mp
  rw [chartExtensionLocalInverse_counit, counitInverse_counit]

/-- On every actual étale chart, the inverse sends a counit image back to
the original extension section. -/
@[simp]
theorem counitInverse_counit_apply (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] (V : (smallEtaleSite (ofOver Z))ᵒᵖ)
    (x : ((extension Z).obj ((Modules.restrictToScheme Z).obj M)).val.obj V) :
    ((counitInverse Z M).val.app V).hom
        ((((extensionAdjunction Z).counit.app M).val.app V).hom x) = x :=
  congrArg (fun f ↦ (f.val.app V).hom x) (counit_counitInverse Z M)

/-- Applying the specified counit to the inverse section recovers the input. -/
@[simp]
theorem counit_counitInverse_apply (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] (V : (smallEtaleSite (ofOver Z))ᵒᵖ)
    (x : M.val.obj V) :
    ((((extensionAdjunction Z).counit.app M).val.app V).hom
        (((counitInverse Z M).val.app V).hom x)) = x :=
  congrArg (fun f ↦ (f.val.app V).hom x) (counitInverse_counit Z M)

/-- The same counit inverse is natural on QCoh modules. -/
@[reassoc]
theorem counitInverse_naturality (Z : Over S) {M N : (ofOver Z).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (a : M ⟶ N) :
    counitInverse Z M ≫ (Modules.restrictToScheme Z ⋙ extension Z).map a =
      a ≫ counitInverse Z N := by
  apply (counitIso Z M).inv_comp_eq.mpr
  calc
    (Modules.restrictToScheme Z ⋙ extension Z).map a =
        ((Modules.restrictToScheme Z ⋙ extension Z).map a ≫
          (extensionAdjunction Z).counit.app N) ≫ counitInverse Z N := by
      rw [Category.assoc, counit_counitInverse, Category.comp_id]
    _ = (counitIso Z M).hom ≫ (a ≫ counitInverse Z N) := by
      rw [counitIso_hom, ← Category.assoc]
      exact congrArg (fun f ↦ f ≫ counitInverse Z N)
        ((extensionAdjunction Z).counit.naturality a)

/-- Restricting the inverse recovers the actual adjunction unit, by the right
triangle identity. This supplies its open-chart calculation using the same
free-presheaf/sheafification adjunction, without introducing another comparison. -/
theorem restrictToScheme_map_counitInverse (Z : Over S) (M : (ofOver Z).Modules)
    [M.IsQuasicoherent] :
    (Modules.restrictToScheme Z).map (counitInverse Z M) =
      (extensionAdjunction Z).unit.app ((Modules.restrictToScheme Z).obj M) := by
  letI : IsIso ((extensionAdjunction Z).counit.app M) :=
    extension_counit_isIso Z M inferInstance
  apply (cancel_mono ((Modules.restrictToScheme Z).map
    ((extensionAdjunction Z).counit.app M))).mp
  rw [← CategoryTheory.Functor.map_comp, counitInverse_counit,
    (Modules.restrictToScheme Z).map_id]
  exact ((extensionAdjunction Z).right_triangle_components M).symm

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
