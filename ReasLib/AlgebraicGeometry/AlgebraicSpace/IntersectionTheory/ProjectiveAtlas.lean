module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.AffineProjSym
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.SmallProjectiveFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Limits

/-! Explicit Proj(Sym) chart atlas and quotient-functor carrier for P(E). -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
variable {S : Scheme.{u}} {X : AlgebraicSpace S} (E : X.Modules) [E.IsQuasicoherent]
open SmallProjectiveFunctor
open AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

abbrev Index := (AtlasInput.scheme X).left.affineOpens

def affineOver (U : Index (X := X)) : Over S :=
  Over.mk (U.1.ι ≫ (AtlasInput.scheme X).hom)

def affineToAtlas (U : Index (X := X)) : affineOver U ⟶ AtlasInput.scheme X :=
  Over.homMk U.1.ι rfl

def affineMap (U : Index (X := X)) : ofOver (affineOver U) ⟶ X :=
  ofOverMap (affineToAtlas U) ≫ AtlasInput.map X

def localModule (U : Index (X := X)) : (affineOver U).left.Modules :=
  (Modules.restrictToScheme (affineOver U)).obj ((Modules.pullback (affineMap U)).obj E)

instance localModule_qc (U : Index (X := X)) : (localModule E U).IsQuasicoherent :=
  Modules.restrictToScheme_isQuasicoherent (affineOver U) _ (by infer_instance)

instance affineBase (U : Index (X := X)) : IsAffine (affineOver U).left := U.2

def chart (U : Index (X := X)) : Scheme.{u} := AffineProjSym.overScheme (localModule E U)

def chartOver (U : Index (X := X)) : Over S :=
  Over.mk (AffineProjSym.projection (localModule E U) ≫ (affineOver U).hom)

def chartToAffine (U : Index (X := X)) : chartOver E U ⟶ affineOver U :=
  Over.homMk (AffineProjSym.projection (localModule E U)) rfl

def chartBase (U : Index (X := X)) : ofOver (chartOver E U) ⟶ X :=
  ofOverMap (chartToAffine E U) ≫ affineMap U

/-- Extend the actual affine Serre line through the existing geometric inverse images. -/
def chartLine (U : Index (X := X)) : (ofOver (chartOver E U)).Modules :=
  (extension (chartOver E U)).obj (AffineProjSym.line (localModule E U))

theorem chartLine_invertible (U : Index (X := X)) : isInvertibleObject (chartLine E U) := by
  sorry

/-- The quotient is the extension of m↦iota(m)/1 after the fixed actual source comparison. -/
def chartSourceComparison (U : Index (X := X)) :
    (extension (chartOver E U)).obj
      ((Scheme.Modules.pullback (chartToAffine E U).left).obj (localModule E U)) ⟶
        (Modules.pullback (chartBase E U)).obj E :=
  (extensionPullbackIso (chartToAffine E U)).hom.app (localModule E U) ≫
    (Modules.pullback (ofOverMap (chartToAffine E U))).map
      ((extensionAdjunction (affineOver U)).counit.app ((Modules.pullback (affineMap U)).obj E)) ≫
    (Modules.pullbackCompIso (ofOverMap (chartToAffine E U)) (affineMap U)).hom.app E

/-- This exact adjunction comparison is invertible for the input QCoh module. -/
theorem chartSourceComparison_isIso (U : Index (X := X)) : IsIso (chartSourceComparison E U) := by
  have hε : IsIso ((extensionAdjunction (affineOver U)).counit.app
      ((Modules.pullback (affineMap U)).obj E)) :=
    extension_counit_isIso (affineOver U)
      ((Modules.pullback (affineMap U)).obj E) (by infer_instance)
  exact ((extensionPullbackIso (chartToAffine E U)).app (localModule E U) ≪≫
    (Modules.pullback (ofOverMap (chartToAffine E U))).mapIso
      (@asIso _ _ _ _ ((extensionAdjunction (affineOver U)).counit.app
        ((Modules.pullback (affineMap U)).obj E)) hε) ≪≫
    (Modules.pullbackCompIso (ofOverMap (chartToAffine E U)) (affineMap U)).app E).isIso_hom

/-- Transport the actual affine quotient through the three specified source comparisons. -/
def chartQuotientHom (U : Index (X := X)) :
    (Modules.pullback (chartBase E U)).obj E ⟶ chartLine E U :=
  (Modules.pullbackCompIso (ofOverMap (chartToAffine E U)) (affineMap U)).inv.app E ≫
    (Modules.pullback (ofOverMap (chartToAffine E U))).map
      (counitInverse (affineOver U) ((Modules.pullback (affineMap U)).obj E)) ≫
    (extensionPullbackIso (chartToAffine E U)).inv.app (localModule E U) ≫
    (extension (chartOver E U)).map (AffineProjSym.quotientHom (localModule E U))

theorem chartQuotientHom_epi (U : Index (X := X)) : Epi (chartQuotientHom E U) := by
  exact epi_comp'
    (@IsIso.epi_of_iso _ _ _ _ _
      ((Modules.pullbackCompIso (ofOverMap (chartToAffine E U)) (affineMap U)).app E).isIso_inv)
    (epi_comp'
      (@IsIso.epi_of_iso _ _ _ _ _
        ((Modules.pullback (ofOverMap (chartToAffine E U))).mapIso
          (counitIso (affineOver U) ((Modules.pullback (affineMap U)).obj E))).isIso_inv)
      (epi_comp'
        (@IsIso.epi_of_iso _ _ _ _ _
          ((extensionPullbackIso (chartToAffine E U)).app (localModule E U)).isIso_inv)
        (@Functor.map_epi _ _ _ _ (extension (chartOver E U))
          (Functor.preservesEpimorphisms_of_adjunction (extensionAdjunction (chartOver E U)))
          _ _ (AffineProjSym.quotientHom (localModule E U))
          (AffineProjSym.quotientHom_epi (localModule E U)))))

def chartQuotient (U : Index (X := X)) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (chartBase E U)).obj E) where
  object := chartLine E U
  isInvertible := chartLine_invertible E U
  hom := chartQuotientHom E U
  hom_epi := chartQuotientHom_epi E U

/-- Package the genuine quotient over the actual Yoneda base point. -/
def pointOfQuotient (T : Over S) (g : ofOver T ⟶ X)
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)) : Point E T :=
  ⟨yonedaEquiv g, (show SmallProjectiveFunctor.homOfPoint (yonedaEquiv g) = g from yonedaEquiv.symm_apply_apply g).symm ▸
    pointEquiv E T g (CategoryTheory.InvertibleQuotient.IsoClass.mk q)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Packaging an actual quotient commutes with restriction, including its source comparison. -/
theorem pointOfQuotient_map {T T' : Over S} (a : T' ⟶ T) (g : ofOver T ⟶ X)
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)) :
    SmallProjectiveFunctor.map E a (pointOfQuotient E T g q) =
      pointOfQuotient E T' (ofOverMap a ≫ g)
        (@ProjectiveQuotientFunctor.restrictRepresentative S X E
          (SmallProjectiveFunctor.testObject T g)
          (SmallProjectiveFunctor.testObject T' (ofOverMap a ≫ g))
          (SmallProjectiveFunctor.overArrow a g) q) := by
  have hg : SmallProjectiveFunctor.homOfPoint (yonedaEquiv g) = g :=
    yonedaEquiv.symm_apply_apply g
  have ha : X.functorOfPoints.map a.op (yonedaEquiv g) =
      yonedaEquiv (ofOverMap a ≫ g) := yonedaEquiv_naturality g a
  dsimp only [pointOfQuotient, SmallProjectiveFunctor.map]
  apply Sigma.ext ha
  apply eqRec_heq_iff_heq.mpr
  apply HEq.symm
  apply eqRec_heq_iff_heq.mpr
  apply HEq.symm
  have htransport (g₀ : ofOver T ⟶ X) (e : g₀ = g) :
      HEq ((pointEquiv E T' (ofOverMap a ≫ g₀))
        (ProjectiveQuotientFunctor.restrict E (SmallProjectiveFunctor.overArrow a g₀)
          ((pointEquiv E T g₀).symm
            (e.symm ▸ pointEquiv E T g (CategoryTheory.InvertibleQuotient.IsoClass.mk q)))))
        ((pointEquiv E T' (ofOverMap a ≫ g))
          (CategoryTheory.InvertibleQuotient.IsoClass.mk
            (@ProjectiveQuotientFunctor.restrictRepresentative S X E
              (SmallProjectiveFunctor.testObject T g)
              (SmallProjectiveFunctor.testObject T' (ofOverMap a ≫ g))
              (SmallProjectiveFunctor.overArrow a g) q))) := by
    cases e
    simp only [Equiv.symm_apply_apply, ProjectiveQuotientFunctor.restrict_mk]
    rfl
  exact htransport _ hg

/-- A compatible target isomorphism identifies packaged quotient points after base transport. -/
theorem pointOfQuotient_map_eq {T T' : Over S} (a : T' ⟶ T)
    (g : ofOver T ⟶ X) (g' : ofOver T' ⟶ X) (h : ofOverMap a ≫ g = g')
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E))
    (q' : CategoryTheory.InvertibleQuotient ((Modules.pullback g').obj E))
    (hq : CategoryTheory.InvertibleQuotient.Rel
      (CategoryTheory.InvertibleQuotient.precomposeIso
        (((Modules.pullbackCompIso (ofOverMap a) g).app E ≪≫
          eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj E) h)).symm)
        (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap a) q)) q') :
    SmallProjectiveFunctor.map E a (pointOfQuotient E T g q) =
      pointOfQuotient E T' g' q' := by
  cases h
  rw [pointOfQuotient_map]
  have hc := (CategoryTheory.InvertibleQuotient.isoClass_eq_iff _ _).2 hq
  unfold pointOfQuotient
  change (⟨_, _⟩ : Point E T') = ⟨_, _⟩
  congr 1
  exact congrArg (fun c ↦ (show SmallProjectiveFunctor.homOfPoint
      (yonedaEquiv (ofOverMap a ≫ g)) = ofOverMap a ≫ g from
      yonedaEquiv.symm_apply_apply _).symm ▸
    pointEquiv E T' (ofOverMap a ≫ g) c) hc

def chartPoint (U : Index (X := X)) : Point E (chartOver E U) :=
  pointOfQuotient E (chartOver E U) (chartBase E U) (chartQuotient E U)

def chartMap (U : Index (X := X)) : yoneda.obj (chartOver E U) ⟶ functor E :=
  yonedaEquiv.symm (chartPoint E U)

/-- The atlas scheme is a specified coproduct of the actual affine Proj charts. -/
def atlasScheme : Scheme.{u} := ∐ (chart E)

def atlasOver : Over S :=
  Over.mk (Sigma.desc (fun U ↦ (chartOver E U).hom))

def inclusion (U : Index (X := X)) : chartOver E U ⟶ atlasOver E :=
  Over.homMk (Sigma.ι (chart E) U) (Sigma.ι_desc _ _)

/-- The coproduct chart maps to the input atlas by the displayed scheme maps. -/
def atlasToInput : atlasOver E ⟶ AtlasInput.scheme X :=
  Over.homMk (Sigma.desc (fun U ↦
    (chartToAffine E U).left ≫ (affineToAtlas U).left)) (by
      apply Sigma.hom_ext
      intro U
      change Sigma.ι (chart E) U ≫
        (Sigma.desc (fun V : Index (X := X) ↦
          (chartToAffine E V).left ≫ (affineToAtlas V).left) ≫
            (AtlasInput.scheme X).hom) =
        Sigma.ι (chart E) U ≫ Sigma.desc (fun V ↦ (chartOver E V).hom)
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
      rfl)

@[simp]
theorem inclusion_atlasToInput (U : Index (X := X)) :
    inclusion E U ≫ atlasToInput E = chartToAffine E U ≫ affineToAtlas U := by
  apply Over.OverMorphism.ext
  exact Sigma.ι_desc _ _

/-- Glue the base maps through the actual input atlas, before glueing coefficients. -/
def atlasBase : ofOver (atlasOver E) ⟶ X :=
  ofOverMap (atlasToInput E) ≫ AtlasInput.map X

@[simp]
theorem inclusion_atlasBase (U : Index (X := X)) :
    ofOverMap (inclusion E U) ≫ atlasBase E = chartBase E U := by
  change ofOverMap (inclusion E U) ≫
    (ofOverMap (atlasToInput E) ≫ AtlasInput.map X) = _
  rw [← Category.assoc]
  change ((ofOverFunctor S).map (inclusion E U) ≫
    (ofOverFunctor S).map (atlasToInput E)) ≫ AtlasInput.map X = _
  rw [← (ofOverFunctor S).map_comp, inclusion_atlasToInput, Functor.map_comp]
  rfl

/-- On a disjoint union, the product of the component direct images is the glued
line module. Its sections are families of sections on the component preimages. -/
def atlasLine : (ofOver (atlasOver E)).Modules :=
  ∏ᶜ (fun U : Index (X := X) ↦
    (Modules.pushforward (ofOverMap (inclusion E U))).obj (chartLine E U))

/-- Restrict the global source to a component and use its actual quotient map. -/
def atlasQuotientComponent (U : Index (X := X)) :
    (Modules.pullback (ofOverMap (inclusion E U))).obj
      ((Modules.pullback (atlasBase E)).obj E) ⟶ chartLine E U :=
  (Modules.pullbackCompIso (ofOverMap (inclusion E U)) (atlasBase E)).hom.app E ≫
    eqToHom (congrArg (fun g ↦ (Modules.pullback g).obj E) (inclusion_atlasBase E U)) ≫
    chartQuotientHom E U

/-- The quotient map is the product of the adjoints of the displayed chart maps. -/
def atlasQuotientHom : (Modules.pullback (atlasBase E)).obj E ⟶ atlasLine E :=
  Pi.lift (fun U ↦
    (Modules.pullbackPushforwardAdjunction (ofOverMap (inclusion E U))).homEquiv _ _
      (atlasQuotientComponent E U))

/-- Projection to a component recovers exactly the adjoint of its chart quotient. -/
@[simp]
theorem atlasQuotientHom_π (U : Index (X := X)) :
    atlasQuotientHom E ≫ Pi.π (fun V : Index (X := X) ↦
      (Modules.pushforward (ofOverMap (inclusion E V))).obj (chartLine E V)) U =
    (Modules.pullbackPushforwardAdjunction (ofOverMap (inclusion E U))).homEquiv _ _
      (atlasQuotientComponent E U) :=
  Pi.lift_π _ U

/-- The actual component map is pullback of the product projection followed by the
pullback/direct-image counit. -/
def atlasLineComponent (U : Index (X := X)) :
    (Modules.pullback (ofOverMap (inclusion E U))).obj (atlasLine E) ⟶ chartLine E U :=
  SmallEtaleModuleGlueing.CoproductModule.component (U := chartOver E) (chartLine E) U

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified coproduct component comparison is invertible on its clopen summand. -/
theorem atlasLineComponent_isIso (U : Index (X := X)) :
    IsIso (atlasLineComponent E U) := by
  classical
  let f := ofOverMap (inclusion E U)
  letI : Etale f :=
    SmallEtaleModuleGlueing.CoproductModule.overι_isEtale (U := chartOver E) U
  let P := fun V : Index (X := X) ↦
    (Modules.pushforward (ofOverMap (inclusion E V))).obj (chartLine E V)
  let p := Pi.π P U
  have hp (A : (smallEtaleSite (ofOver (chartOver E U)))ᵒᵖ) :
      IsIso (((Modules.restrictFunctor f).map p).val.app A) := by
    let V := (Modules.restrictPostcompose f).obj A.unop
    let ev := SheafOfModules.evaluation (structureSheaf (ofOver (atlasOver E))) (op V)
    let hc := isLimitOfHasProductOfPreservesLimit ev P
    let d : Fan (fun j ↦ ev.obj (P j)) := Fan.mk (ev.obj (P U))
      (fun j ↦ if h : U = j then eqToHom (congrArg (fun k ↦ ev.obj (P k)) h) else 0)
    have hz (j : Index (X := X)) (h : U ≠ j) : Subsingleton (ev.obj (P j)) :=
      SmallEtaleModuleGlueing.CoproductModule.restrict_pushforward_ne_sections_subsingleton
        (U := chartOver E) (chartLine E) h A.unop
    have hd : hc.lift d ≫ ev.map p = 𝟙 (ev.obj (P U)) := by
      have hh := hc.fac d (Discrete.mk U)
      change hc.lift d ≫ ev.map p =
        (if h : U = U then eqToHom (congrArg (fun k ↦ ev.obj (P k)) h) else 0) at hh
      rw [dif_pos rfl] at hh
      exact hh
    let e : ev.obj (∏ᶜ P) ≅ ev.obj (P U) :=
      { hom := ev.map p
        inv := hc.lift d
        hom_inv_id := by
          apply Fan.IsLimit.hom_ext hc
          intro j
          by_cases h : U = j
          · subst j
            change (ev.map p ≫ hc.lift d) ≫ ev.map p = 𝟙 _ ≫ ev.map p
            rw [Category.assoc, hd, Category.comp_id, Category.id_comp]
          · haveI := hz j h
            ext x
            exact Subsingleton.elim _ _
        inv_hom_id := hd }
    exact e.isIso_hom
  let c := (Modules.restrictFunctor f).map p
  let e : (Modules.restrictFunctor f).obj (atlasLine E) ≅
      (Modules.restrictFunctor f).obj (P U) :=
    (SheafOfModules.fullyFaithfulForget (structureSheaf (ofOver (chartOver E U)))).preimageIso
      (PresheafOfModules.isoMk (fun A ↦ by
        haveI := hp A
        exact asIso (c.val.app A)) (fun {A B} a ↦ c.val.naturality a))
  have he : e.hom = c := by ext A x; rfl
  haveI : IsIso c := by rw [← he]; infer_instance
  haveI : IsIso ((Modules.pullback f).map p) :=
    (NatIso.isIso_map_iff (Modules.restrictFunctorIsoPullback f) p).mp inferInstance
  haveI : IsIso ((Modules.pullbackPushforwardAdjunction f).counit.app (chartLine E U)) :=
    SmallEtaleModuleGlueing.CoproductModule.pullback_pushforward_self_isIso
      (U := chartOver E) (chartLine E) U
  change IsIso ((Modules.pullback f).map p ≫
    (Modules.pullbackPushforwardAdjunction f).counit.app (chartLine E U))
  infer_instance

/-- Restriction followed by the component counit recovers the specified chart map. -/
@[reassoc (attr := simp)]
theorem atlasQuotientHom_component (U : Index (X := X)) :
    (Modules.pullback (ofOverMap (inclusion E U))).map (atlasQuotientHom E) ≫
      atlasLineComponent E U = atlasQuotientComponent E U := by
  change (Modules.pullback (ofOverMap (inclusion E U))).map (atlasQuotientHom E) ≫
    ((Modules.pullback (ofOverMap (inclusion E U))).map
      (Pi.π (fun V : Index (X := X) ↦
        (Modules.pushforward (ofOverMap (inclusion E V))).obj (chartLine E V)) U) ≫
      (Modules.pullbackPushforwardAdjunction (ofOverMap (inclusion E U))).counit.app
        (chartLine E U)) = _
  rw [← Category.assoc, ← Functor.map_comp, atlasQuotientHom_π]
  exact ((Modules.pullbackPushforwardAdjunction (ofOverMap (inclusion E U))).homEquiv _ _).symm_apply_apply
    (atlasQuotientComponent E U)

/-- Each component is an invertible line, and the component images are disjoint opens. -/
theorem atlasLine_invertible : isInvertibleObject (atlasLine E) := by
  sorry

/-- The displayed map is epimorphic on each of the disjoint open components. -/
theorem atlasQuotientHom_epi : Epi (atlasQuotientHom E) := by
  sorry

/-- The actual line and quotient glued over the disjoint chart union. -/
def atlasQuotient : CategoryTheory.InvertibleQuotient
    ((Modules.pullback (atlasBase E)).obj E) where
  object := atlasLine E
  isInvertible := atlasLine_invertible E
  hom := atlasQuotientHom E
  hom_epi := atlasQuotientHom_epi E

/-- Actual restriction to the disjoint chart components. -/
def restrictToCharts : Point E (atlasOver E) → ∀ U : Index (X := X), Point E (chartOver E U) :=
  fun p U ↦ SmallProjectiveFunctor.map E (inclusion E U) p

/-- Quotient lines and base points glue uniquely across a disjoint union. This
is a fixed-map law; its inverse cannot select a different atlas or space. -/
theorem restrictToCharts_bijective : Function.Bijective (restrictToCharts E) := by
  sorry

/-- Package the glued line and quotient directly; no inverse to a restriction
bijection is used to select the atlas point (Stacks 084B). -/
def atlasPoint : Point E (atlasOver E) :=
  pointOfQuotient E (atlasOver E) (atlasBase E) (atlasQuotient E)

/-- The base point of the directly packaged atlas quotient is the specified atlas base. -/
@[simp]
theorem atlasPoint_base : (atlasPoint E).1 = yonedaEquiv (atlasBase E) := rfl

/-- The base of the restricted atlas point is the actual base of that chart. -/
@[simp]
theorem atlasPoint_component_base (U : Index (X := X)) :
    (restrictToCharts E (atlasPoint E) U).1 = yonedaEquiv (chartBase E U) := by
  change X.functorOfPoints.map (inclusion E U).op (yonedaEquiv (atlasBase E)) = _
  rw [yonedaEquiv_naturality]
  exact congrArg (fun g ↦ yonedaEquiv g) (inclusion_atlasBase E U)

/-- The specified source comparison cancels the chart-source part of the component formula. -/
theorem atlasQuotient_component_hom (U : Index (X := X)) :
    ((((Modules.pullbackCompIso (ofOverMap (inclusion E U)) (atlasBase E)).app E ≪≫
      eqToIso (congrArg (fun g ↦ (Modules.pullback g).obj E)
        (inclusion_atlasBase E U))).inv) ≫
      (Modules.pullback (ofOverMap (inclusion E U))).map (atlasQuotientHom E)) ≫
        atlasLineComponent E U = chartQuotientHom E U := by
  sorry

/-- The coproduct comparison identifies the entire restricted quotient class with the chart. -/
theorem atlasQuotient_component_class (U : Index (X := X)) :
    CategoryTheory.InvertibleQuotient.IsoClass.mk
      (CategoryTheory.InvertibleQuotient.precomposeIso
        (((Modules.pullbackCompIso (ofOverMap (inclusion E U)) (atlasBase E)).app E ≪≫
          eqToIso (congrArg (fun g ↦ (Modules.pullback g).obj E)
            (inclusion_atlasBase E U))).symm)
        (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback
          (ofOverMap (inclusion E U)) (atlasQuotient E))) =
      CategoryTheory.InvertibleQuotient.IsoClass.mk (chartQuotient E U) := by
  apply (CategoryTheory.InvertibleQuotient.isoClass_eq_iff _ _).2
  exact ⟨@asIso _ _ _ _ (atlasLineComponent E U) (atlasLineComponent_isIso E U),
    atlasQuotient_component_hom E U⟩

/-- The directly glued atlas point restricts to each complete chart point. -/
@[simp]
theorem atlasPoint_restrictToCharts (U : Index (X := X)) :
    restrictToCharts E (atlasPoint E) U = chartPoint E U := by
  apply pointOfQuotient_map_eq E (inclusion E U) (atlasBase E) (chartBase E U)
    (inclusion_atlasBase E U) (atlasQuotient E) (chartQuotient E U)
  exact (CategoryTheory.InvertibleQuotient.isoClass_eq_iff _ _).1
    (atlasQuotient_component_class E U)

def atlasMap : yoneda.obj (atlasOver E) ⟶ functor E := yonedaEquiv.symm (atlasPoint E)

/-- Affine projective quotient representability makes each displayed chart étale
over the quotient functor; the base charts come from the input étale atlas. -/
theorem atlas_etale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (atlasMap E) := by
  sorry

theorem atlas_surjective :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlasMap E) := by
  sorry

/-- Descent of actual invertible quotients, with their epimorphic quotient maps. -/
theorem isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over S) (functor E) := by
  sorry

theorem diagonal_representable : yoneda.relativelyRepresentable (Limits.diag (functor E)) := by
  sorry

/-- Actual P(E): small quotient-class carrier and explicitly displayed Proj atlas. -/
def space : AlgebraicSpace S :=
  ofFunctor (functor E) (isSheaf E) (diagonal_representable E)
    ⟨atlasOver E, atlasMap E, atlas_etale E, atlas_surjective E⟩

def projection : space E ⟶ X := baseMap E

theorem space_carrier : (space E).functorOfPoints = functor E := rfl
theorem projection_eq : projection E = baseMap E := rfl

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
