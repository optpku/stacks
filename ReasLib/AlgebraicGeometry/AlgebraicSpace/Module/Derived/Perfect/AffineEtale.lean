module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictionComposition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Testing intrinsic perfectness on affine étale charts

All perfectness predicates in this file are the intrinsic predicates from `Derived.Perfect`.
The comparison with a chart uses the displayed chart–slice equivalence and ordinary exact
étale restriction, in the original coefficient universe. No scheme/Zariski comparison is used.

The chart–slice equivalence transports supplied strict models in both directions. Cover
refinement and descent are proved for the intrinsic complex predicate below. Representative
independence uses local chain-map representatives in the original coefficient universe and
composition of the existing model covers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

local instance affineEtaleRestriction_additive {Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] : (Modules.restrictFunctor f).Additive where
  map_add := by intros; rfl

/-- The actual chart–slice functor preserves retracts of finite free modules. -/
theorem finiteFreeRetract_sliceModules (U : smallEtaleSite X)
    (M : SheafOfModules.{u} ((structureSheaf X).over U))
    (hM : SheafOfModules.finiteFreeRetractModuleProperty ((structureSheaf X).over U) M) :
    SheafOfModules.finiteFreeRetractModuleProperty (structureSheaf (ofOver U.left))
      ((Modules.RestrictToScheme.sliceModules U).obj M) := by
  obtain ⟨I, hI, ⟨r⟩⟩ := (SheafOfModules.finiteFreeRetractModuleProperty_iff M).mp hM
  letI := hI
  let F := Modules.RestrictToScheme.sliceModules U
  let e := SheafOfModules.mapFreeIso F I (Modules.RestrictToScheme.sliceModulesUnitIso U)
  exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
    ((r.map F).trans (Retract.ofIso e.symm))

namespace CochainComplex

local instance sliceModules_additive (U : smallEtaleSite X) :
    (Modules.RestrictToScheme.sliceModules U).Additive where
  map_add := by intros; rfl

/-- Converting a slice model to its represented chart preserves strict perfectness. -/
theorem isStrictlyPerfect_sliceModules (U : smallEtaleSite X)
    (E : _root_.CochainComplex (SheafOfModules.{u} ((structureSheaf X).over U)) ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((Modules.RestrictToScheme.sliceModules U).mapHomologicalComplex (up ℤ)).obj E) := by
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro i
    exact finiteFreeRetract_sliceModules U (E.X i) (hE.term_retractClosure i)

local instance sliceModulesInverse_additive (U : smallEtaleSite X) :
    (Modules.RestrictToScheme.sliceModulesEquivalence U).inverse.Additive where
  map_add := by intros; rfl

/-- The displayed inverse chart conversion preserves strict perfectness. -/
theorem isStrictlyPerfect_sliceModulesInverse (U : smallEtaleSite X)
    (E : _root_.CochainComplex (ofOver U.left).Modules ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((Modules.RestrictToScheme.sliceModulesEquivalence U).inverse.mapHomologicalComplex
        (up ℤ)).obj E) := by
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro j
    obtain ⟨I, hI, ⟨r⟩⟩ :=
      (SheafOfModules.finiteFreeRetractModuleProperty_iff (E.X j)).mp
        (hE.term_retractClosure j)
    letI := hI
    let G := (Modules.RestrictToScheme.sliceModulesEquivalence U).inverse
    let e := SheafOfModules.mapFreeIso G I
      (Modules.RestrictToScheme.sliceModulesInverseUnitIso U)
    exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
      ((r.map G).trans (Retract.ofIso e.symm))

/-- Restricting a complex to the slice and converting to the chart is ordinary étale
restriction. Both directions come from the sectionwise chart–slice comparison. -/
def chartRestrictionComplexIso (U : smallEtaleSite X) :
    (SheafOfModules.Localization.restriction (structureSheaf X) U).mapHomologicalComplex
        (up ℤ) ⋙
      (Modules.RestrictToScheme.sliceModules U).mapHomologicalComplex (up ℤ) ≅
    (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).mapHomologicalComplex
      (up ℤ) :=
  by
    letI : (SheafOfModules.overFunctor (structureSheaf X) U).Additive :=
      { map_add := by intros; rfl }
    letI : (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).Additive :=
      { map_add := by intros; rfl }
    exact Functor.mapHomologicalComplexCompIso
      (Modules.RestrictToScheme.sliceRestrictionIso U) (up ℤ)

/-- A perfect complex supplies actual strictly perfect quasi-isomorphic models on a cover,
viewed on the represented charts rather than the ambient slices. -/
theorem exists_strictlyPerfect_chartModels
    (E : _root_.CochainComplex X.Modules ℤ) (hE : IsPerfect E) (U : smallEtaleSite X) :
    ∃ T : (smallEtaleTopology X).Cover U, ∀ I : T.Arrow,
      ∃ E' : _root_.CochainComplex (ofOver I.Y.left).Modules ℤ,
        SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
          ∃ α : E' ⟶
              ((@Modules.restrictFunctor S (ofOver I.Y.left) X I.Y.hom I.Y.prop).mapHomologicalComplex
                (up ℤ)).obj E,
            QuasiIso α := by
  obtain ⟨T, hT⟩ := hE U
  refine ⟨T, fun I ↦ ?_⟩
  obtain ⟨E', hE', α, hα⟩ := hT I
  let F := Modules.RestrictToScheme.sliceModules I.Y
  letI : QuasiIso α := ⟨fun j ↦
    (quasiIsoAt_iff_isIso_homologyMap α j).mpr (hα j)⟩
  letI : PreservesFiniteLimits F := by
    dsimp [F, Modules.RestrictToScheme.sliceModules]
    infer_instance
  letI : PreservesFiniteColimits F := by
    change PreservesFiniteColimits (Modules.RestrictToScheme.sliceModules I.Y)
    infer_instance
  haveI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map α) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology α F
  refine ⟨(F.mapHomologicalComplex (up ℤ)).obj E',
    isStrictlyPerfect_sliceModules I.Y E' hE',
    (F.mapHomologicalComplex (up ℤ)).map α ≫
      (chartRestrictionComplexIso I.Y).hom.app E, ?_⟩
  have hβ : QuasiIso ((chartRestrictionComplexIso I.Y).hom.app E) :=
    quasiIso_of_isIso _
  exact quasiIso_comp (hφ' := hβ) ((F.mapHomologicalComplex (up ℤ)).map α)
    ((chartRestrictionComplexIso I.Y).hom.app E)

/-- Ordinary étale restriction preserves strict perfectness term by term. -/
theorem isStrictlyPerfect_restrictFunctor {Y : AlgebraicSpace S}
    (f : Y ⟶ X) [Etale f] (E : _root_.CochainComplex X.Modules ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((Modules.restrictFunctor f).mapHomologicalComplex (up ℤ)).obj E) := by
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro j
    obtain ⟨I, hI, ⟨r⟩⟩ :=
      (SheafOfModules.finiteFreeRetractModuleProperty_iff (E.X j)).mp
        (hE.term_retractClosure j)
    letI := hI
    let e := SheafOfModules.mapFreeIso (Modules.restrictFunctor f) I (eqToIso rfl)
    exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
      ((r.map (Modules.restrictFunctor f)).trans (Retract.ofIso e.symm))

/-- Equal actual étale morphisms induce the same restriction functor on complexes.
The étaleness certificates are transported together with the morphisms. -/
theorem restrictionComplex_eq_of_hom_eq {Y : AlgebraicSpace S}
    (f g : Y ⟶ X) [Etale f] [Etale g] (h : f = g) :
    (Modules.restrictFunctor f).mapHomologicalComplex (up ℤ) =
      (Modules.restrictFunctor g).mapHomologicalComplex (up ℤ) := by
  subst g
  rfl

set_option maxHeartbeats 800000 in
/-- A strict chart model restricts along every actual arrow of the small étale site. -/
theorem exists_strictlyPerfect_chartModel_of_map
    (E : _root_.CochainComplex X.Modules ℤ) {U V : smallEtaleSite X} (f : V ⟶ U)
    (E' : _root_.CochainComplex (ofOver U.left).Modules ℤ)
    (hE' : SheafOfModules.CochainComplex.IsStrictlyPerfect E')
    (α : E' ⟶ ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).mapHomologicalComplex (up ℤ)).obj E) (hα : QuasiIso α) :
    ∃ E'' : _root_.CochainComplex (ofOver V.left).Modules ℤ,
      SheafOfModules.CochainComplex.IsStrictlyPerfect E'' ∧
        ∃ β : E'' ⟶ ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).mapHomologicalComplex (up ℤ)).obj E, QuasiIso β := by
  letI hU : Etale U.hom := U.prop
  let g := ofOverMap f.left
  letI hg : Etale g := SmallEtaleGlueing.etale_siteHom f
  let F := Modules.restrictFunctor g
  letI hF_lim : PreservesFiniteLimits F := by
    dsimp [F, Modules.restrictFunctor]
    infer_instance
  letI hF_colim : PreservesFiniteColimits F := by dsimp [F]; infer_instance
  letI hcomp : Etale (g ≫ U.hom) :=
    @AlgebraicSpace.Etale.etale_comp S _ _ g _ U.hom
      (SmallEtaleGlueing.etale_siteHom f) U.prop
  let e := (Functor.mapHomologicalComplexCompIso
    (@Modules.restrictFunctorCompIso S _ _ _ g (SmallEtaleGlueing.etale_siteHom f) U.hom U.prop) (up ℤ)).app E
  letI := hα
  haveI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map α) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology α F
  have h : ∃ E'' : _root_.CochainComplex (ofOver V.left).Modules ℤ,
      SheafOfModules.CochainComplex.IsStrictlyPerfect E'' ∧
        ∃ β : E'' ⟶ (((Modules.restrictFunctor (g ≫ U.hom)).mapHomologicalComplex (up ℤ)).obj E), QuasiIso β :=
    ⟨(F.mapHomologicalComplex (up ℤ)).obj E',
      isStrictlyPerfect_restrictFunctor g E' hE',
      (F.mapHomologicalComplex (up ℤ)).map α ≫ e.hom, by infer_instance⟩
  have hw : g ≫ U.hom = V.hom := SmallEtaleGlueing.ofOverMap_triangle f
  have heq := @restrictionComplex_eq_of_hom_eq S X (ofOver V.left)
    (g ≫ U.hom) V.hom hcomp V.prop hw
  let i := eqToIso (congrArg (fun F ↦ F.obj E) heq)
  obtain ⟨E'', hE'', β, hβ⟩ := h
  letI := hβ
  exact ⟨E'', hE'', β ≫ i.hom,
    quasiIso_comp (hφ' := quasiIso_of_isIso i.hom) β i.hom⟩

/-- The sieve of arrows whose source chart admits a strict quasi-isomorphic model of the
restricted input. Its downward closure uses actual restriction of supplied models. -/
def strictlyPerfectChartModelSieve (E : _root_.CochainComplex X.Modules ℤ)
    (U : smallEtaleSite X) : Sieve U where
  arrows V _ := ∃ E' : _root_.CochainComplex (ofOver V.left).Modules ℤ,
    SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
      ∃ α : E' ⟶ ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).mapHomologicalComplex (up ℤ)).obj E, QuasiIso α
  downward_closed := by
    intro V W f hf g
    obtain ⟨E', hE', α, hα⟩ := hf
    exact exists_strictlyPerfect_chartModel_of_map E g E' hE' α hα

/-- Pulling the chart-model sieve back changes only its target object. -/
@[simp]
theorem strictlyPerfectChartModelSieve_pullback
    (E : _root_.CochainComplex X.Modules ℤ) {U V : smallEtaleSite X} (f : V ⟶ U) :
    (strictlyPerfectChartModelSieve E U).pullback f =
      strictlyPerfectChartModelSieve E V := rfl

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- Perfectness on a represented chart gives a covering sieve of strict models on the
ambient slice, including arbitrary local models supplied on that chart. -/
theorem strictlyPerfectChartModelSieve_mem_of_restriction
    (E : _root_.CochainComplex X.Modules ℤ) (U : smallEtaleSite X)
    (hE : IsPerfect (((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).mapHomologicalComplex (up ℤ)).obj E)) :
    strictlyPerfectChartModelSieve E U ∈ smallEtaleTopology X U := by
  let G := Modules.RestrictToScheme.chartToSlice U ⋙ Over.forget U
  let V₀ := (Modules.RestrictToScheme.sliceToChart U).obj (Over.mk (𝟙 U))
  obtain ⟨T, hT⟩ := exists_strictlyPerfect_chartModels _ hE V₀
  have hG : CoverPreserving (smallEtaleTopology (ofOver U.left))
      (smallEtaleTopology X) G :=
    CategoryTheory.CoverPreserving.comp
      (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)
      (Modules.RestrictToScheme.chartToSlice_coverPreserving U)
      (GrothendieckTopology.over_forget_coverPreserving _ U)
  have hmodel (I : T.Arrow) :
      ∃ E' : _root_.CochainComplex (ofOver (G.obj I.Y).left).Modules ℤ,
        SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
          ∃ α : E' ⟶ ((@Modules.restrictFunctor S (ofOver (G.obj I.Y).left) X
            (G.obj I.Y).hom (G.obj I.Y).prop).mapHomologicalComplex (up ℤ)).obj E,
              QuasiIso α := by
    have hGI : G.obj I.Y =
        (@Modules.restrictPostcompose S (ofOver U.left) X U.hom U.prop).obj I.Y :=
      Modules.RestrictToScheme.chartToSlice_obj_left U I.Y
    rw [hGI]
    obtain ⟨E', hE', α, hα⟩ := hT I
    letI : Etale U.hom := U.prop
    letI : Etale I.Y.hom := I.Y.prop
    let e := (Functor.mapHomologicalComplexCompIso
      (@Modules.restrictFunctorCompIso S _ _ _ I.Y.hom I.Y.prop U.hom U.prop) (up ℤ)).app E
    letI := hα
    exact ⟨E', hE', α ≫ e.hom,
      quasiIso_comp (hφ' := quasiIso_of_isIso e.hom) α e.hom⟩
  have hcover : strictlyPerfectChartModelSieve E (G.obj V₀) ∈
      smallEtaleTopology X (G.obj V₀) := by
    apply (smallEtaleTopology X).superset_covering _ (hG.cover_preserve T.condition)
    rintro V f ⟨W, g, k, hg, _⟩
    obtain ⟨E', hE', α, hα⟩ := hmodel ⟨W, g, hg⟩
    exact exists_strictlyPerfect_chartModel_of_map E k E' hE' α hα
  let e : G.obj V₀ ≅ U := (Over.forget U).mapIso
    ((Modules.RestrictToScheme.chartSliceCounitIso U).app (Over.mk (𝟙 U)))
  simpa only [strictlyPerfectChartModelSieve_pullback] using
    (smallEtaleTopology X).pullback_stable e.inv hcover

set_option maxHeartbeats 800000 in
/-- A supplied strict model on the represented chart is sent back to the original slice.
The inverse is the displayed site-and-ring equivalence, rather than an object preimage. -/
theorem exists_strictlyPerfect_sliceModel_of_chartModel
    (E : _root_.CochainComplex X.Modules ℤ) (U : smallEtaleSite X)
    (E' : _root_.CochainComplex (ofOver U.left).Modules ℤ)
    (hE' : SheafOfModules.CochainComplex.IsStrictlyPerfect E')
    (α : E' ⟶ ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).mapHomologicalComplex (up ℤ)).obj E) (hα : QuasiIso α) :
    ∃ E'' : _root_.CochainComplex
        (SheafOfModules.{u} ((structureSheaf X).over U)) ℤ,
      SheafOfModules.CochainComplex.IsStrictlyPerfect E'' ∧
        ∃ β : E'' ⟶ ((SheafOfModules.Localization.restriction
          (structureSheaf X) U).mapHomologicalComplex (up ℤ)).obj E,
          ∀ j : ℤ, IsIso (HomologicalComplex.homologyMap β j) := by
  let G := (Modules.RestrictToScheme.sliceModulesEquivalence U).inverse
  let e := (Modules.RestrictToScheme.sliceModulesEquivalence U).mapHomologicalComplex (up ℤ)
  let R := ((SheafOfModules.Localization.restriction
    (structureSheaf X) U).mapHomologicalComplex (up ℤ)).obj E
  let δ := (chartRestrictionComplexIso U).app E
  letI := hα
  haveI : QuasiIso (α ≫ δ.inv) := by infer_instance
  haveI : QuasiIso ((G.mapHomologicalComplex (up ℤ)).map (α ≫ δ.inv)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (α ≫ δ.inv) G
  let β := (G.mapHomologicalComplex (up ℤ)).map (α ≫ δ.inv) ≫ e.unitIso.inv.app R
  haveI hβ : QuasiIso β := quasiIso_comp
    (hφ' := quasiIso_of_isIso (e.unitIso.inv.app R))
    ((G.mapHomologicalComplex (up ℤ)).map (α ≫ δ.inv)) (e.unitIso.inv.app R)
  refine ⟨(G.mapHomologicalComplex (up ℤ)).obj E',
    isStrictlyPerfect_sliceModulesInverse U E' hE', β, ?_⟩
  intro j
  exact (quasiIsoAt_iff_isIso_homologyMap β j).mp (inferInstance : QuasiIsoAt β j)

/-- Chart–slice comparison gives an equivalent formulation of the intrinsic local-model
condition. It includes arbitrary supplied chart models in the reverse direction. -/
theorem isPerfect_iff_chartModels (E : _root_.CochainComplex X.Modules ℤ) :
    IsPerfect E ↔ ∀ U : smallEtaleSite X,
      ∃ T : (smallEtaleTopology X).Cover U, ∀ I : T.Arrow,
        ∃ E' : _root_.CochainComplex (ofOver I.Y.left).Modules ℤ,
          SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
            ∃ α : E' ⟶ ((@Modules.restrictFunctor S (ofOver I.Y.left) X
              I.Y.hom I.Y.prop).mapHomologicalComplex (up ℤ)).obj E, QuasiIso α := by
  constructor
  · exact exists_strictlyPerfect_chartModels E
  · intro h U
    obtain ⟨T, hT⟩ := h U
    refine ⟨T, fun I ↦ ?_⟩
    obtain ⟨E', hE', α, hα⟩ := hT I
    exact exists_strictlyPerfect_sliceModel_of_chartModel E I.Y E' hE' α hα

/-- Perfectness of complexes is preserved by ordinary restriction to an étale chart.
This is the cover-base-change and iterated-slice step; it concerns the intrinsic complex
predicate and does not assume a derived affine-chart criterion. -/
theorem isPerfect_restrictFunctor (E : _root_.CochainComplex X.Modules ℤ)
    (hE : IsPerfect E) (U : Over S) (φ : ofOver U ⟶ X) [Etale φ] :
    IsPerfect (((Modules.restrictFunctor φ).mapHomologicalComplex (up ℤ)).obj E) := by
  apply (isPerfect_iff_chartModels _).mpr
  intro V
  let F := Modules.restrictPostcompose φ
  obtain ⟨T, hT⟩ := exists_strictlyPerfect_chartModels E hE (F.obj V)
  let T' : (smallEtaleTopology (ofOver U)).Cover V :=
    ⟨(T : Sieve (F.obj V)).functorPullback F,
      F.cover_lift _ _ T.condition⟩
  refine ⟨T', fun I ↦ ?_⟩
  obtain ⟨E', hE', α, hα⟩ := hT ⟨F.obj I.Y, F.map I.f, I.hf⟩
  letI : Etale I.Y.hom := I.Y.prop
  letI : (Modules.restrictFunctor φ).Additive := { map_add := by intros; rfl }
  letI : (Modules.restrictFunctor I.Y.hom).Additive := { map_add := by intros; rfl }
  letI : (Modules.restrictFunctor (I.Y.hom ≫ φ)).Additive :=
    { map_add := by intros; rfl }
  let e := (Functor.mapHomologicalComplexCompIso
    (@Modules.restrictFunctorCompIso S _ _ _ I.Y.hom I.Y.prop φ ‹Etale φ›) (up ℤ)).app E
  refine ⟨E', hE', α ≫ e.inv, ?_⟩
  letI := hα
  exact quasiIso_comp (hφ' := quasiIso_of_isIso e.inv) α e.inv

/-- Local strict models of restrictions to all affine étale charts give local strict models
of the original complex, by affine refinement of each étale object and composition of covers.
No global bound, quasi-compactness or quasi-separatedness is required. -/
theorem isPerfect_of_affineEtale_restrictFunctor
    (E : _root_.CochainComplex X.Modules ℤ)
    (hE : ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      IsPerfect (((Modules.restrictFunctor φ).mapHomologicalComplex (up ℤ)).obj E)) :
    IsPerfect E := by
  apply (isPerfect_iff_chartModels E).mpr
  intro U
  let A : Presieve U := fun V _ ↦ IsAffine V.left.left
  have hA : Sieve.generate A ∈ smallEtaleTopology X U := by
    apply smallEtaleTopology.mem_of_pointwise
    intro x
    obtain ⟨i, y, hy⟩ := U.left.left.affineCover.exists_eq x
    let V : Over S := Over.mk (U.left.left.affineCover.f i ≫ U.left.hom)
    let g : V ⟶ U.left := Over.homMk (U.left.left.affineCover.f i)
    letI hg : AlgebraicGeometry.Etale g.left := by
      change AlgebraicGeometry.Etale (U.left.left.affineCover.f i)
      infer_instance
    have hEt : Etale (ofOverMap g ≫ U.hom) :=
      @smallEtaleSite.etale_precomp S X V U.left g hg U.hom U.prop
    let W : smallEtaleSite X := @smallEtaleSite.mk S X V (ofOverMap g ≫ U.hom) hEt
    let f : W ⟶ U := MorphismProperty.CostructuredArrow.homMk g trivial rfl
    refine ⟨W, f, ?_, ?_, y, hy⟩
    · change AlgebraicGeometry.Etale (U.left.left.affineCover.f i)
      infer_instance
    · apply Sieve.le_generate
      change IsAffine (U.left.left.affineCover.X i)
      infer_instance
  have hlocal (V : smallEtaleSite X) (hV : IsAffine V.left.left) :
      strictlyPerfectChartModelSieve E V ∈ smallEtaleTopology X V := by
    letI := hV
    letI : Etale V.hom := V.prop
    exact strictlyPerfectChartModelSieve_mem_of_restriction E V (@hE V.left hV V.hom V.prop)
  have hcover : strictlyPerfectChartModelSieve E U ∈ smallEtaleTopology X U := by
    apply (smallEtaleTopology X).transitive hA
    rintro V f ⟨W, g, h, hW, rfl⟩
    simpa only [strictlyPerfectChartModelSieve_pullback] using
      (smallEtaleTopology X).pullback_stable g (hlocal W hW)
  exact ⟨⟨strictlyPerfectChartModelSieve E U, hcover⟩, fun I ↦ I.hf⟩

end CochainComplex

namespace ModuleDerived

/-- On a complex representative, the specified derived pullback is ordinary étale
restriction. The path uses the actual cell augmentation and the adjunction comparison. -/
def etalePullbackIsoRestrictionOnInput (U : Over S) (φ : ofOver U ⟶ X) [Etale φ]
    (E : _root_.CochainComplex X.Modules ℤ) :
    (pullback φ).obj (DerivedCategory.Q.obj E) ≅
      DerivedCategory.Q.obj
        (((Modules.restrictFunctor φ).mapHomologicalComplex (up ℤ)).obj E) :=
  pullbackIsoMapDerivedCategoryOnInput φ E ≪≫
    (Modules.pullback φ).mapDerivedCategoryFactors.app E ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (Modules.restrictFunctorIsoPullback φ).symm
        (up ℤ)).app E)

/-- Intrinsic perfectness supplies derived strictly perfect models over a cover of every
étale object. The comparison to actual pullback is the specified augmentation comparison. -/
theorem IsPerfect.exists_strictlyPerfect_chartModels
    {P : ModuleDerived X} (hP : IsPerfect P) (U : smallEtaleSite X) :
    ∃ T : (smallEtaleTopology X).Cover U, ∀ I : T.Arrow,
      ∃ E' : _root_.CochainComplex (ofOver I.Y.left).Modules ℤ,
        SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
          ∃ α : DerivedCategory.Q.obj E' ⟶
              (pullback I.Y.hom).obj P, IsIso α := by
  obtain ⟨E, e, hE⟩ := hP
  obtain ⟨T, hT⟩ := CochainComplex.exists_strictlyPerfect_chartModels E hE U
  refine ⟨T, fun I ↦ ?_⟩
  obtain ⟨E', hE', α, hα⟩ := hT I
  letI := hα
  letI : Etale I.Y.hom := I.Y.prop
  let eα := Localization.isoOfHom (DerivedCategory.Q (C := (ofOver I.Y.left).Modules))
    (HomologicalComplex.quasiIso (ofOver I.Y.left).Modules (up ℤ)) α hα
  refine ⟨E', hE', (eα ≪≫
    (@etalePullbackIsoRestrictionOnInput S X I.Y.left I.Y.hom I.Y.prop E).symm ≪≫
    (pullback I.Y.hom).mapIso e.symm).hom, ?_⟩
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Every complex representing an intrinsically perfect derived module is perfect.
This is representative independence in the original module universe: its proof needs local
chain-map representation and lifting of maps from strictly perfect complexes. -/
theorem IsPerfect.of_representation {P : ModuleDerived X} (hP : IsPerfect P)
    {E : _root_.CochainComplex X.Modules ℤ} (e : P ≅ DerivedCategory.Q.obj E) :
    CochainComplex.IsPerfect E := by
  apply (CochainComplex.isPerfect_iff_chartModels E).mpr
  intro U
  obtain ⟨T, hT⟩ := hP.exists_strictlyPerfect_chartModels U
  have hlocal (I : T.Arrow) :
      CochainComplex.strictlyPerfectChartModelSieve E I.Y ∈ smallEtaleTopology X I.Y := by
    obtain ⟨E', hE', α, hα⟩ := hT I
    letI := hα
    letI : Etale I.Y.hom := I.Y.prop
    let F := ((Modules.restrictFunctor I.Y.hom).mapHomologicalComplex (up ℤ)).obj E
    let δ := asIso α ≪≫ (pullback I.Y.hom).mapIso e ≪≫
      (@etalePullbackIsoRestrictionOnInput S X I.Y.left I.Y.hom I.Y.prop E)
    have hF : CochainComplex.IsPerfect F := by
      intro V
      obtain ⟨T', hT'⟩ :=
        SheafOfModules.CochainComplex.OriginalCoefficients.IsStrictlyPerfect.locally_quasiIso_of_isIso
          hE' δ.hom V
      refine ⟨T', fun J ↦ ?_⟩
      obtain ⟨hstrict, β, hβ⟩ := hT' J
      letI := hβ
      refine ⟨_, hstrict, β, fun j ↦ ?_⟩
      exact (quasiIsoAt_iff_isIso_homologyMap β j).mp inferInstance
    exact CochainComplex.strictlyPerfectChartModelSieve_mem_of_restriction E I.Y hF
  have hcover : CochainComplex.strictlyPerfectChartModelSieve E U ∈
      smallEtaleTopology X U := by
    apply (smallEtaleTopology X).transitive T.condition
    intro V f hf
    simpa only [CochainComplex.strictlyPerfectChartModelSieve_pullback] using
      hlocal ⟨V, f, hf⟩
  exact ⟨⟨CochainComplex.strictlyPerfectChartModelSieve E U, hcover⟩, fun I ↦ I.hf⟩

/-- Intrinsic perfectness is preserved by pullback to every actual étale scheme chart.
This direction uses only restriction of local models and is independent of representative
independence. -/
theorem IsPerfect.pullback_of_etaleScheme {P : ModuleDerived X} (hP : IsPerfect P)
    (U : Over S) (φ : ofOver U ⟶ X) [Etale φ] :
    IsPerfect ((pullback φ).obj P) := by
  obtain ⟨E, e, hE⟩ := hP
  exact ⟨((Modules.restrictFunctor φ).mapHomologicalComplex (up ℤ)).obj E,
    (pullback φ).mapIso e ≪≫ etalePullbackIsoRestrictionOnInput U φ E,
    CochainComplex.isPerfect_restrictFunctor E hE U φ⟩

/-- Intrinsic perfectness is detected by pullback along all actual affine étale charts.
The quantifiers range over schemes over the given base and their specified étale morphisms;
no choice of atlas, topology-change perfectness predicate or qcqs hypothesis is used. -/
theorem isPerfect_iff_affineEtale (P : ModuleDerived X) :
    IsPerfect P ↔
      ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
        IsPerfect ((pullback φ).obj P) := by
  constructor
  · intro hP U _ φ _
    exact hP.pullback_of_etaleScheme U φ
  · intro hP
    obtain ⟨E, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (DerivedCategory.Q (C := X.Modules)) P
    refine ⟨E, e.symm, CochainComplex.isPerfect_of_affineEtale_restrictFunctor E ?_⟩
    intro U _ φ _
    exact (hP U φ).of_representation
      ((pullback φ).mapIso e.symm ≪≫ etalePullbackIsoRestrictionOnInput U φ E)

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
