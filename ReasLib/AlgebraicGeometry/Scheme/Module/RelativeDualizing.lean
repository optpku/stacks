module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.Algebra.Module.RelativeDualizing.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Factorization
public import Mathlib.RingTheory.LocalProperties.Submodule
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Local

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [LocallyOfFiniteType f] [LocallyQuasiFinite f]

/-- The section-ring map on a compatible pair of affine opens is finite-type
quasi-finite. -/
theorem affineQuasiFinite (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    RingHom.FiniteType.QuasiFinite (f.appLE U V hVU).hom := by
  exact ⟨f.finiteType_appLE U.property V.property hVU,
    LocallyQuasiFinite.quasiFinite_appLE U.property V.property hVU⟩

/-- Pulling back a principal affine open along a compatible affine section map gives the
corresponding principal affine open in the source. -/
theorem affineBasicOpen_le_preimage (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U) (a : Γ(X, U)) :
    Y.affineBasicOpen ((f.appLE U V hVU).hom a) ≤
      f ⁻¹ᵁ X.affineBasicOpen a := by
  change Y.basicOpen (f.appLE U V hVU a) ≤ f ⁻¹ᵁ X.basicOpen a
  rw [Scheme.basicOpen_appLE]
  exact inf_le_right

/-- A target principal open remains inside the inverse image of the same affine base open. -/
theorem affineBasicOpen_target_le (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U) (b : Γ(Y, V)) :
    Y.affineBasicOpen b ≤ f ⁻¹ᵁ U := by
  exact (show (Y.affineBasicOpen b : Y.Opens) ≤ V.1 from Y.affineBasicOpen_le b).trans hVU

/-- The semilinear restriction map on module sections between nested affine opens. -/
noncomputable def restrictSections (M : Y.Modules) (V V' : Y.affineOpens)
    (hV : V' ≤ V) :
    Γ(M, V) →ₛₗ[
      (Y.presheaf.map
        (homOfLE (X := Y.Opens) hV).op).hom] Γ(M, V') :=
  M.val.restrictₛₗ (homOfLE (X := Y.Opens) hV).op

/-- The linear-map view of restriction after restricting scalars to the larger affine
section ring. -/
def restrictSectionsLinear (M : Y.Modules) (V V' : Y.affineOpens)
    (hV : V' ≤ V) :
    Γ(M, V) →ₗ[Γ(Y, V)]
      (ModuleCat.restrictScalars
        (Y.presheaf.map
          (homOfLE (X := Y.Opens) hV).op).hom).obj
        ((RingedSpace.moduleSectionsEvaluationFunctor
          Y.toRingedSpace V').obj M) :=
  (M.val.map (homOfLE (X := Y.Opens) hV).op).hom

/-- The section module on an affine principal open, regarded as a module over the ring of
sections on the ambient affine open. -/
abbrev principalSections (M : Y.Modules) (V : Y.affineOpens) (b : Γ(Y, V)) :
    ModuleCat Γ(Y, V) :=
  (ModuleCat.restrictScalars
    (Y.presheaf.map
      (homOfLE (X := Y.Opens) (Y.affineBasicOpen_le b)).op).hom).obj
    ((RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace
      (Y.affineBasicOpen b)).obj M)

/-- The module of a localized presentation, regarded over the original target ring. -/
abbrev _root_.Algebra.RelativeDualizingModule.Presentation.awayModuleRestricted
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) : ModuleCat B :=
  (ModuleCat.restrictScalars
    (algebraMap B (Localization.Away (phi.hom a)))).obj
    ((P.away hA a).module inferInstance inferInstance
      (P.away_quasiFinite hA h a))

/-- The module of a target-localized presentation, regarded over the original target ring. -/
abbrev _root_.Algebra.RelativeDualizingModule.Presentation.awayTargetModuleRestricted
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) : ModuleCat B :=
  (ModuleCat.restrictScalars (algebraMap B (Localization.Away b))).obj
    (P.awayTargetModule hA hB h b)

/-- The canonical principal-localization map of a presentation, viewed as a linear map over
the original target ring. -/
noncomputable def _root_.Algebra.RelativeDualizingModule.Presentation.awayRestrictionLinear
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    P.module hA hB h ⟶ P.awayModuleRestricted hA hB h a :=
  ModuleCat.ofHom
    (X := P.module hA hB h) (Y := P.awayModuleRestricted hA hB h a)
    { toFun := P.awayRestriction hA hB h a
      map_add' := (P.awayRestriction hA hB h a).map_add
      map_smul' := fun r x ↦
        (P.awayRestriction hA hB h a).map_smulₛₗ r x }

/-- The canonical target-principal localization map, viewed as a linear map over the
original target ring. -/
noncomputable def _root_.Algebra.RelativeDualizingModule.Presentation.awayTargetRestrictionLinear
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    P.module hA hB h ⟶ P.awayTargetModuleRestricted hA hB h b :=
  ModuleCat.ofHom
    (X := P.module hA hB h) (Y := P.awayTargetModuleRestricted hA hB h b)
    { toFun := P.awayTargetRestriction hA hB h b
      map_add' := (P.awayTargetRestriction hA hB h b).map_add
      map_smul' := fun r x ↦
        (P.awayTargetRestriction hA hB h b).map_smulₛₗ r x }

/-- The linear principal-localization map is identified by `awayModuleIso` with the usual
map into the localized module. -/
theorem _root_.Algebra.RelativeDualizingModule.Presentation.awayRestrictionLinear_awayModuleIso
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    (P.awayModuleIso hA hB h a).hom
        (P.awayRestrictionLinear hA hB h a x) =
      LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
        (P.module hA hB h) x := by
  exact P.awayRestriction_awayModuleIso hA hB h a x

/-- A module over the smaller affine section ring, restricted to the larger affine section
ring along the actual scheme restriction map. -/
abbrev restrictedAffineModule (V V' : Y.affineOpens) (hV : V' ≤ V)
    (M : ModuleCat Γ(Y, V')) : ModuleCat Γ(Y, V) :=
  (ModuleCat.restrictScalars
    (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom).obj M

/-- Restriction of affine section rings is the ring map of an open immersion. -/
theorem affineRestriction_isOpenImmersion {Z : Scheme.{u}}
    (U U' : Z.affineOpens) (hU : U' ≤ U) :
    IsOpenImmersion (Spec.map (Z.presheaf.map
      (homOfLE (X := Z.Opens) hU).op)) := by
  let g := Spec.map (Z.presheaf.map (homOfLE (X := Z.Opens) hU).op)
  haveI : IsOpenImmersion (g ≫ U.property.fromSpec) := by
    dsimp [g]
    rw [U.property.map_fromSpec U'.property]
    infer_instance
  exact IsOpenImmersion.of_comp g U.property.fromSpec

/-- Restriction of section-ring maps commutes on nested compatible affine pairs. -/
theorem affineRestriction_comm
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U') :
    f.appLE U V hVU ≫ Y.presheaf.map (homOfLE (X := Y.Opens) hV).op =
      X.presheaf.map (homOfLE (X := X.Opens) hU).op ≫ f.appLE U' V' hVU' := by
  rw [Hom.appLE_map, Hom.map_appLE]

/-- The fixed algebraic transition on an affine open square. It depends only on the
morphism, the opens and the two finite/open presentations, never on a sheaf or its charts. -/
def affineTransition
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU')) :
    P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) →ₛₗ[
        (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom]
      Q.module (IsLocallyNoetherian.component_noetherian U')
        (IsLocallyNoetherian.component_noetherian V') (affineQuasiFinite f U' V' hVU') :=
  P.restriction (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
    (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
    (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
    (affineRestriction_isOpenImmersion U U' hU)
    (affineRestriction_isOpenImmersion V V' hV)
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    (IsLocallyNoetherian.component_noetherian U')
    (IsLocallyNoetherian.component_noetherian V')
    (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')

/-- Prescribed affine transitions compose along nested affine pairs. -/
theorem affineTransition_comp
    (U₀ U₁ U₂ : X.affineOpens) (hU₀₁ : U₁ ≤ U₀) (hU₁₂ : U₂ ≤ U₁)
    (V₀ V₁ V₂ : Y.affineOpens) (hV₀₁ : V₁ ≤ V₀) (hV₁₂ : V₂ ≤ V₁)
    (hover₀ : V₀ ≤ f ⁻¹ᵁ U₀) (hover₁ : V₁ ≤ f ⁻¹ᵁ U₁)
    (hover₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U₀ V₀ hover₀))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U₁ V₁ hover₁))
    (T : Algebra.RelativeDualizingModule.Presentation (f.appLE U₂ V₂ hover₂))
    (x : P.module (IsLocallyNoetherian.component_noetherian U₀)
      (IsLocallyNoetherian.component_noetherian V₀) (affineQuasiFinite f U₀ V₀ hover₀)) :
    affineTransition f U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hover₁ hover₂ Q T
        (affineTransition f U₀ U₁ hU₀₁ V₀ V₁ hV₀₁ hover₀ hover₁ P Q x) =
      affineTransition f U₀ U₂ (hU₁₂.trans hU₀₁) V₀ V₂ (hV₁₂.trans hV₀₁)
        hover₀ hover₂ P T x := by
  let a₀₁ := X.presheaf.map (homOfLE (X := X.Opens) hU₀₁).op
  let a₁₂ := X.presheaf.map (homOfLE (X := X.Opens) hU₁₂).op
  let b₀₁ := Y.presheaf.map (homOfLE (X := Y.Opens) hV₀₁).op
  let b₁₂ := Y.presheaf.map (homOfLE (X := Y.Opens) hV₁₂).op
  have ha : a₀₁ ≫ a₁₂ =
      X.presheaf.map (homOfLE (X := X.Opens) (hU₁₂.trans hU₀₁)).op := by
    rw [← X.presheaf.map_comp]
    rfl
  have hb : b₀₁ ≫ b₁₂ =
      Y.presheaf.map (homOfLE (X := Y.Opens) (hV₁₂.trans hV₀₁)).op := by
    rw [← Y.presheaf.map_comp]
    rfl
  have hcomm : f.appLE U₀ V₀ hover₀ ≫ (b₀₁ ≫ b₁₂) =
      (a₀₁ ≫ a₁₂) ≫ f.appLE U₂ V₂ hover₂ := by
    rw [ha, hb]
    exact affineRestriction_comm f U₀ U₂ (hU₁₂.trans hU₀₁) V₀ V₂
      (hV₁₂.trans hV₀₁) hover₀ hover₂
  have haopen : IsOpenImmersion (Spec.map (a₀₁ ≫ a₁₂)) := by
    rw [ha]
    exact affineRestriction_isOpenImmersion U₀ U₂ (hU₁₂.trans hU₀₁)
  have hbopen : IsOpenImmersion (Spec.map (b₀₁ ≫ b₁₂)) := by
    rw [hb]
    exact affineRestriction_isOpenImmersion V₀ V₂ (hV₁₂.trans hV₀₁)
  have h := P.restriction_comp a₀₁ b₀₁ a₁₂ b₁₂
    (affineRestriction_comm f U₀ U₁ hU₀₁ V₀ V₁ hV₀₁ hover₀ hover₁)
    (affineRestriction_comm f U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hover₁ hover₂) hcomm
    (affineRestriction_isOpenImmersion U₀ U₁ hU₀₁)
    (affineRestriction_isOpenImmersion V₀ V₁ hV₀₁)
    (affineRestriction_isOpenImmersion U₁ U₂ hU₁₂)
    (affineRestriction_isOpenImmersion V₁ V₂ hV₁₂) haopen hbopen Q T
    (IsLocallyNoetherian.component_noetherian U₀)
    (IsLocallyNoetherian.component_noetherian V₀)
    (IsLocallyNoetherian.component_noetherian U₁)
    (IsLocallyNoetherian.component_noetherian V₁)
    (IsLocallyNoetherian.component_noetherian U₂)
    (IsLocallyNoetherian.component_noetherian V₂)
    (affineQuasiFinite f U₀ V₀ hover₀) (affineQuasiFinite f U₁ V₁ hover₁)
    (affineQuasiFinite f U₂ V₂ hover₂) x
  apply h.trans
  exact P.restriction_congr T _ _ _ _ ha hb hcomm
    (affineRestriction_comm f U₀ U₂ (hU₁₂.trans hU₀₁) V₀ V₂
      (hV₁₂.trans hV₀₁) hover₀ hover₂) haopen hbopen
    (affineRestriction_isOpenImmersion U₀ U₂ (hU₁₂.trans hU₀₁))
    (affineRestriction_isOpenImmersion V₀ V₂ (hV₁₂.trans hV₀₁))
    (IsLocallyNoetherian.component_noetherian U₀)
    (IsLocallyNoetherian.component_noetherian V₀)
    (IsLocallyNoetherian.component_noetherian U₂)
    (IsLocallyNoetherian.component_noetherian V₂)
    (affineQuasiFinite f U₀ V₀ hover₀) (affineQuasiFinite f U₂ V₂ hover₂) x

/-- On an unchanged affine pair, transition is the canonical presentation comparison. -/
theorem affineTransition_same (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (x : P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) :
    affineTransition f U U le_rfl V V le_rfl hVU hVU P Q x =
      (P.canonicalIso Q (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom x := by
  dsimp only [affineTransition]
  have ha : IsOpenImmersion (Spec.map (𝟙 Γ(X, U))) := by
    simpa only [show (homOfLE (X := X.Opens) (le_refl U.1)).op = 𝟙 _ from rfl,
      X.presheaf.map_id] using affineRestriction_isOpenImmersion U U le_rfl
  have hb : IsOpenImmersion (Spec.map (𝟙 Γ(Y, V))) := by
    simpa only [show (homOfLE (X := Y.Opens) (le_refl V.1)).op = 𝟙 _ from rfl,
      Y.presheaf.map_id] using affineRestriction_isOpenImmersion V V le_rfl
  have h := P.restriction_canonicalIso_target (𝟙 _) (𝟙 _) (by simp) P Q ha hb
    (IsLocallyNoetherian.component_noetherian U) (IsLocallyNoetherian.component_noetherian V)
    (IsLocallyNoetherian.component_noetherian U) (IsLocallyNoetherian.component_noetherian V)
    (affineQuasiFinite f U V hVU) (affineQuasiFinite f U V hVU) x
  rw [P.restriction_id] at h
  apply Eq.trans ?_ h.symm
  exact P.restriction_congr Q _ (𝟙 _) _ (𝟙 _)
    (X.presheaf.map_id _) (Y.presheaf.map_id _)
    (affineRestriction_comm f U U le_rfl V V le_rfl hVU hVU) (by simp)
    (affineRestriction_isOpenImmersion U U le_rfl)
    (affineRestriction_isOpenImmersion V V le_rfl) ha hb
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    (affineQuasiFinite f U V hVU) (affineQuasiFinite f U V hVU) x

/-- Powers of a principal element act invertibly on sections of that principal open. -/
theorem principalSections_map_units (M : Y.Modules) (V : Y.affineOpens) (b : Γ(Y, V)) :
    ∀ x : Submonoid.powers b,
      IsUnit (algebraMap Γ(Y, V) (Module.End Γ(Y, V) (principalSections M V b)) x) := by
  letI : Algebra Γ(Y, V) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    V.property.isLocalization_basicOpen b
  letI : IsScalarTower Γ(Y, V) Γ(Y, Y.affineBasicOpen b) (principalSections M V b) :=
    IsScalarTower.of_compHom _ _ _
  intro x
  have hu := (IsLocalization.map_units Γ(Y, Y.affineBasicOpen b) x).map
    (Algebra.lsmul Γ(Y, V) Γ(Y, V) (A := Γ(Y, Y.affineBasicOpen b)) (principalSections M V b)).toRingHom
  change IsUnit ((Algebra.lsmul Γ(Y, V) Γ(Y, V) (A := Γ(Y, Y.affineBasicOpen b))
    (principalSections M V b)) (algebraMap Γ(Y, V) Γ(Y, Y.affineBasicOpen b) x)) at hu
  simpa only [AlgHom.commutes] using hu

/-- The specified extension of actual restriction to the module localization. -/
def principalLocalizationMap (M : Y.Modules) (V : Y.affineOpens) (b : Γ(Y, V)) :
    ModuleCat.of Γ(Y, V) (LocalizedModule.Away b Γ(M, V)) ⟶ principalSections M V b :=
  ModuleCat.ofHom (X := ModuleCat.of Γ(Y, V) (LocalizedModule.Away b Γ(M, V)))
    (Y := principalSections M V b)
    (LocalizedModule.lift (M'' := principalSections M V b) (Submonoid.powers b)
    (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b))
    (principalSections_map_units M V b))

/-- The localization comparison extends the actual principal-open restriction. -/
@[simp] theorem principalLocalizationMap_mk (M : Y.Modules) (V : Y.affineOpens)
    (b : Γ(Y, V)) (s : Γ(M, V)) :
    principalLocalizationMap M V b
        (LocalizedModule.mkLinearMap (Submonoid.powers b) Γ(M, V) s) =
      restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b) s := by
  exact LinearMap.congr_fun
    (LocalizedModule.lift_comp (Submonoid.powers b)
      (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b))
      (principalSections_map_units M V b)) s


set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a quasi-coherent module from an affine open to a principal open
is module localization. The comparison uses the actual restriction of sections. -/
theorem principalRestriction_isLocalizedModule {Y : Scheme.{u}} (M : Y.Modules)
    (V : Y.affineOpens) (b : Γ(Y, V)) [M.IsQuasicoherent] :
    IsLocalizedModule (.powers b)
      (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b)) := by
  let g := V.property.fromSpec
  let N := modulesSpecToSheaf.obj (M.restrict g)
  let W : (Spec Γ(Y, V)).Opens := PrimeSpectrum.basicOpen b
  let himage : g ''ᵁ W = (Y.affineBasicOpen b).1 := V.property.fromSpec_image_basicOpen b
  let eIn := Scheme.Modules.affineOpenSectionsIso M V
  let eAdd := M.restrictAppIso g W ≪≫ M.presheaf.mapIso (eqToIso himage).symm.op
  let eOut : N.obj.obj (Opposite.op W) ≅ principalSections M V b := ModuleCat.isoMk eAdd (by
    intro r
    ext x
    let xN : Γ(M.restrict g, W) := x
    letI targetModule : Module Γ(Y, (Y.affineBasicOpen b).1)
        Γ(M, (Y.affineBasicOpen b).1) := inferInstance
    letI sourceModule : Module Γ(Spec Γ(Y, V), W) Γ(M.restrict g, W) := inferInstance
    change targetModule.smul ((Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op).hom r)
        (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN)) =
      M.presheaf.map (eqToHom himage.symm).op
        ((M.restrictAppIso g W).hom
          (sourceModule.smul (((Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
            ((Scheme.ΓSpecIso Γ(Y, V)).inv.hom r)) xN))
    have ht := congrArg Iso.hom (Scheme.Modules.fromSpecGammaIsoTop V)
    change (g.appIso ⊤).inv ≫ Y.presheaf.map
      (eqToHom (Scheme.Modules.Affine.chart_image_top V).symm).op =
        (Scheme.ΓSpecIso Γ(Y, V)).hom at ht
    have hr : (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
        (Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫
        (g.appIso W).inv ≫ Y.presheaf.map (eqToHom himage.symm).op =
          Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op := by
      rw [g.appIso_inv_naturality_assoc]
      calc
        _ = (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
            ((g.appIso ⊤).inv ≫ Y.presheaf.map
              (eqToHom (Scheme.Modules.Affine.chart_image_top V).symm).op) ≫
            Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op := by
          simp only [Category.assoc, ← Y.presheaf.map_comp]
          rfl
        _ = _ := by rw [ht]; simp
    let r' : Γ(Spec Γ(Y, V), W) :=
      ((Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
        ((Scheme.ΓSpecIso Γ(Y, V)).inv.hom r)
    have hs := Scheme.Modules.smul_restrictAppIso_hom_apply g M W r' xN
    have hm := M.val.map_smul (eqToHom himage.symm).op
      ((g.appIso W).inv r') ((M.restrictAppIso g W).hom xN)
    calc
      _ = targetModule.smul
          ((Y.presheaf.map (eqToHom himage.symm).op).hom ((g.appIso W).inv r'))
          (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN)) :=
        congrArg (fun k : Γ(Y, V) ⟶ Γ(Y, (Y.affineBasicOpen b).1) =>
          targetModule.smul (k.hom r)
            (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN))) hr.symm
      _ = _ := ((congrArg (M.presheaf.map (eqToHom himage.symm).op) hs).trans hm).symm)

  have heq : eIn.inv ≫ N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫ eOut.hom =
      ModuleCat.ofHom (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b)) := by
    ext s
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Scheme.Modules.affineOpenSectionsIso_inv_apply]
    change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ s)) = _
    rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
    rfl
  letI : (M.restrict g).IsQuasicoherent := inferInstance
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing (M.restrict g)).mp inferInstance b
  letI : IsLocalizedModule (.powers b)
      (N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom := hloc
  letI := IsLocalizedModule.of_linearEquiv_right (.powers b)
    (N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom eIn.symm.toLinearEquiv
  have hcomp : IsLocalizedModule (.powers b)
      (eIn.inv ≫ N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫ eOut.hom).hom :=
    by
      change IsLocalizedModule (.powers b)
        (eOut.toLinearEquiv.toLinearMap.comp
          ((N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom.comp
            eIn.symm.toLinearEquiv.toLinearMap))
      exact IsLocalizedModule.of_linearEquiv (.powers b) _ eOut.toLinearEquiv
  rw [heq] at hcomp
  change IsLocalizedModule (.powers b)
    (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b)) at hcomp
  exact hcomp

set_option backward.isDefEq.respectTransparency false in
/-- Coherence gives the usual principal-localization theorem on affine sections. -/
theorem principalLocalizationMap_isIso (M : Y.Modules) (hM : M.IsCoherent)
    (V : Y.affineOpens) (b : Γ(Y, V)) : IsIso (principalLocalizationMap M V b) := by
  letI : M.IsCoherent := hM
  letI := principalRestriction_isLocalizedModule M V b
  refine ModuleCat.isIso_of_isLocalizedModule_comp (S := .powers b)
    (f₁ := ModuleCat.ofHom (LocalizedModule.mkLinearMap (.powers b) Γ(M, V)))
    (by
      change IsLocalizedModule (.powers b) (LocalizedModule.mkLinearMap (.powers b) Γ(M, V))
      infer_instance) ?_
  change IsLocalizedModule (.powers b)
    ((LocalizedModule.lift (.powers b)
      (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b))
      (principalSections_map_units M V b)).comp
        (LocalizedModule.mkLinearMap (.powers b) Γ(M, V)))
  rw [LocalizedModule.lift_comp]
  infer_instance

/-- Localization of a module isomorphism, with scalars restricted to the original ring. -/
def localizedSectionsIso {R : Type u} [CommRing R] (b : R) {M N : ModuleCat R}
    (e : M ≅ N) :
    ModuleCat.of R (LocalizedModule.Away b M) ≅
      ModuleCat.of R (LocalizedModule.Away b N) :=
  (IsLocalizedModule.mapEquiv (Submonoid.powers b)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) N)
    (Localization.Away b) e.toLinearEquiv).restrictScalars R |>.toModuleIso

/-- Localizing a fixed section isomorphism sends a section over denominator one
to its prescribed image over denominator one. -/
@[simp] theorem localizedSectionsIso_mk {R : Type u} [CommRing R] (b : R)
    {M N : ModuleCat R} (e : M ≅ N) (s : M) :
    (localizedSectionsIso b e).hom
        (LocalizedModule.mkLinearMap (Submonoid.powers b) M s) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) N (e.hom s) := by
  change IsLocalizedModule.map (Submonoid.powers b)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) N)
    e.toLinearEquiv.toLinearMap
    (LocalizedModule.mkLinearMap (Submonoid.powers b) M s) = _
  exact IsLocalizedModule.map_apply _ _ _ _ _


/-- The standard original-ring action on a localized module equals restriction of
its localized-ring action. Both directions of this scalar comparison are the identity. -/
def localizedScalarIso {R : Type u} [CommRing R] (b : R) (M : ModuleCat R) :
    ModuleCat.of R (LocalizedModule.Away b M) ≅
      (ModuleCat.restrictScalars (algebraMap R (Localization.Away b))).obj
        (ModuleCat.of (Localization.Away b) (LocalizedModule.Away b M)) where
  hom := ModuleCat.ofHom
    (X := ModuleCat.of R (LocalizedModule.Away b M))
    (Y := (ModuleCat.restrictScalars (algebraMap R (Localization.Away b))).obj
      (ModuleCat.of (Localization.Away b) (LocalizedModule.Away b M)))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul (Localization.Away b) r x).symm }
  inv := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (algebraMap R (Localization.Away b))).obj
      (ModuleCat.of (Localization.Away b) (LocalizedModule.Away b M)))
    (Y := ModuleCat.of R (LocalizedModule.Away b M))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ IsScalarTower.algebraMap_smul
        (R := R) (M := LocalizedModule.Away b M) (Localization.Away b) r x }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

/-- The fixed simultaneous principal restriction is a module localization over the
original target ring. This statement uses only the explicit algebraic comparison. -/
theorem _root_.Algebra.RelativeDualizingModule.Presentation.awayRestrictionLinear_isLocalizedModule
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    IsLocalizedModule (Submonoid.powers (phi.hom a))
      (P.awayRestrictionLinear hA hB h a).hom := by
  let e := localizedScalarIso (phi.hom a) (P.module hA hB h) ≪≫
    (ModuleCat.restrictScalars (algebraMap B (Localization.Away (phi.hom a)))).mapIso
      (P.awayModuleIso hA hB h a).symm
  have he : (P.awayRestrictionLinear hA hB h a).hom =
      e.toLinearEquiv.toLinearMap.comp
        (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
          (P.module hA hB h)) := by
    ext x
    rfl
  rw [he]
  exact IsLocalizedModule.of_linearEquiv _ _ e.toLinearEquiv

/-- The fixed target principal restriction is a module localization over the original
ring, independently of the existence of a relative dualizing sheaf. -/
theorem _root_.Algebra.RelativeDualizingModule.Presentation.awayTargetRestrictionLinear_isLocalizedModule
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    IsLocalizedModule (Submonoid.powers b)
      (P.awayTargetRestrictionLinear hA hB h b).hom := by
  let e := localizedScalarIso b (P.module hA hB h) ≪≫
    (ModuleCat.restrictScalars (algebraMap B (Localization.Away b))).mapIso
      (P.awayTargetModuleIso hA hB h b)
  have he : (P.awayTargetRestrictionLinear hA hB h b).hom =
      e.toLinearEquiv.toLinearMap.comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) (P.module hA hB h)) := by
    ext x
    rfl
  rw [he]
  exact IsLocalizedModule.of_linearEquiv _ _ e.toLinearEquiv

omit [IsLocallyNoetherian Y] in
/-- Restricting inside a principal open makes its defining section a unit. -/
theorem affineRestriction_isUnit_of_le_basicOpen
    (V V' : Y.affineOpens) (hV : V' ≤ V) (b : Γ(Y, V))
    (hb : V' ≤ Y.affineBasicOpen b) :
    IsUnit ((Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom b) := by
  letI : Algebra Γ(Y, V) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    V.property.isLocalization_basicOpen b
  have hu := (IsLocalization.Away.algebraMap_isUnit
    (S := Γ(Y, Y.affineBasicOpen b)) b).map
      (Y.presheaf.map (homOfLE (X := Y.Opens) hb).op).hom
  change IsUnit (((Y.presheaf.map (homOfLE (X := Y.Opens) (Y.affineBasicOpen_le b)).op) ≫
    Y.presheaf.map (homOfLE (X := Y.Opens) hb).op).hom b) at hu
  rw [← Y.presheaf.map_comp] at hu
  exact hu

/-- A unit on the smaller chart acts invertibly on every module over that chart,
including the fixed presentation module. -/
theorem restrictedAffineModule_map_units
    (V V' : Y.affineOpens) (hV : V' ≤ V) (N : ModuleCat Γ(Y, V'))
    (b : Γ(Y, V))
    (hb : IsUnit ((Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom b)) :
    ∀ x : Submonoid.powers b,
      IsUnit (algebraMap Γ(Y, V)
        (Module.End Γ(Y, V) (restrictedAffineModule V V' hV N)) x) := by
  letI : Algebra Γ(Y, V) Γ(Y, V') :=
    (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom.toAlgebra
  letI : IsScalarTower Γ(Y, V) Γ(Y, V') (restrictedAffineModule V V' hV N) :=
    IsScalarTower.of_compHom _ _ _
  intro x
  have hu : IsUnit (algebraMap Γ(Y, V) Γ(Y, V') (x : Γ(Y, V))) := by
    obtain ⟨n, hn⟩ := x.property
    rw [← hn, map_pow]
    exact hb.pow n
  have hmap := hu.map (Algebra.lsmul Γ(Y, V) Γ(Y, V) (A := Γ(Y, V'))
    (restrictedAffineModule V V' hV N)).toRingHom
  change IsUnit ((Algebra.lsmul Γ(Y, V) Γ(Y, V) (A := Γ(Y, V'))
    (restrictedAffineModule V V' hV N)) (algebraMap Γ(Y, V) Γ(Y, V') x)) at hmap
  simpa only [AlgHom.commutes] using hmap

/-- The fixed transition viewed over the ring of the larger source chart. -/
def affineTransitionLinear
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU')) :
    P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) →ₗ[Γ(Y, V)]
    restrictedAffineModule V V' hV
      (Q.module (IsLocallyNoetherian.component_noetherian U')
        (IsLocallyNoetherian.component_noetherian V') (affineQuasiFinite f U' V' hVU')) where
  toFun := affineTransition f U U' hU V V' hV hVU hVU' P Q
  map_add' := (affineTransition f U U' hU V V' hV hVU hVU' P Q).map_add
  map_smul' := (affineTransition f U U' hU V V' hV hVU hVU' P Q).map_smulₛₗ

/-- If powers of `b` act invertibly on the destination chart, the fixed affine
transition factors uniquely through target principal restriction. This universal
property does not require an input relative dualizing sheaf. The factor is not
identified here with the fixed transition on the localized chart. -/
theorem affineTransition_factors_awayTargetRestriction
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
    (b : Γ(Y, V))
    (hprincipal : V' ≤ Y.affineBasicOpen b) :
    ∃! g : P.awayTargetModuleRestricted
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b →ₗ[Γ(Y, V)]
        restrictedAffineModule V V' hV
          (Q.module (IsLocallyNoetherian.component_noetherian U')
            (IsLocallyNoetherian.component_noetherian V') (affineQuasiFinite f U' V' hVU')),
      g.comp (P.awayTargetRestrictionLinear
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b).hom =
        affineTransitionLinear f U U' hU V V' hV hVU hVU' P Q := by
  letI := P.awayTargetRestrictionLinear_isLocalizedModule
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b
  exact IsLocalizedModule.is_universal (Submonoid.powers b) _ _
    (restrictedAffineModule_map_units V V' hV _ b
      (affineRestriction_isUnit_of_le_basicOpen V V' hV b hprincipal))

/-- The corresponding unique factorization through simultaneous principal
restriction. It applies also when the destination base chart changes. The factor
is not identified here with the fixed transition on the localized chart. -/
theorem affineTransition_factors_awayRestriction
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
    (a : Γ(X, U))
    (hprincipal : V' ≤ Y.affineBasicOpen ((f.appLE U V hVU).hom a)) :
    ∃! g : P.awayModuleRestricted
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) a →ₗ[Γ(Y, V)]
        restrictedAffineModule V V' hV
          (Q.module (IsLocallyNoetherian.component_noetherian U')
            (IsLocallyNoetherian.component_noetherian V') (affineQuasiFinite f U' V' hVU')),
      g.comp (P.awayRestrictionLinear
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) a).hom =
        affineTransitionLinear f U U' hU V V' hV hVU hVU' P Q := by
  letI := P.awayRestrictionLinear_isLocalizedModule
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) a
  exact IsLocalizedModule.is_universal (Submonoid.powers ((f.appLE U V hVU).hom a)) _ _
    (restrictedAffineModule_map_units V V' hV _ ((f.appLE U V hVU).hom a)
      (affineRestriction_isUnit_of_le_basicOpen V V' hV _ hprincipal))

/-- A specified semilinear equivalence restricts to the common scalar ring when
its scalar isomorphism commutes with the two prescribed scalar maps. -/
noncomputable def restrictScalarsRingEquiv
    {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : R ⟶ T) (s : S ≃+* T)
    (comm : ∀ r, s (a.hom r) = b.hom r) (M : ModuleCat S) (N : ModuleCat T)
    (e :
      letI : RingHomInvPair (RingHomClass.toRingHom s)
          (RingHomClass.toRingHom s.symm) := RingHomInvPair.of_ringEquiv s
      letI : RingHomInvPair (RingHomClass.toRingHom s.symm)
          (RingHomClass.toRingHom s) := RingHomInvPair.of_ringEquiv_symm s
      LinearEquiv (RingHomClass.toRingHom s)
        (σ' := RingHomClass.toRingHom s.symm) M N) :
    (ModuleCat.restrictScalars a.hom).obj M ≃ₗ[R]
      (ModuleCat.restrictScalars b.hom).obj N := by
  letI : RingHomInvPair (RingHomClass.toRingHom s)
      (RingHomClass.toRingHom s.symm) := RingHomInvPair.of_ringEquiv s
  letI : RingHomInvPair (RingHomClass.toRingHom s.symm)
      (RingHomClass.toRingHom s) := RingHomInvPair.of_ringEquiv_symm s
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := ?_ }
  intro r x
  change e (a.hom r • (x : M)) = b.hom r • e x
  exact (e.map_smulₛₗ (a.hom r) (x : M)).trans
    (congrArg (fun t : T ↦ t • e x) (comm r))

/-- Changing both rings by specified ring isomorphisms transports the original restriction.
Its inverse is restriction along the inverse ring maps. -/
noncomputable def _root_.Algebra.RelativeDualizingModule.Presentation.restrictionRingEquiv
    {A B C D : CommRingCat.{u}} {phi : A ⟶ B} {psi : C ⟶ D}
    (P : Algebra.RelativeDualizingModule.Presentation phi)
    (Q : Algebra.RelativeDualizingModule.Presentation psi)
    (eA : A ≃+* C) (eB : B ≃+* D)
    (comm : phi ≫ eB.toCommRingCatIso.hom = eA.toCommRingCatIso.hom ≫ psi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hC : IsNoetherianRing C) (hD : IsNoetherianRing D)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    letI : RingHomInvPair (RingHomClass.toRingHom eB)
        (RingHomClass.toRingHom eB.symm) := RingHomInvPair.of_ringEquiv eB
    letI : RingHomInvPair (RingHomClass.toRingHom eB.symm)
        (RingHomClass.toRingHom eB) := RingHomInvPair.of_ringEquiv_symm eB
    LinearEquiv (RingHomClass.toRingHom eB) (σ' := RingHomClass.toRingHom eB.symm)
      (P.module hA hB h) (Q.module hC hD h') := by
  letI : RingHomInvPair (RingHomClass.toRingHom eB)
      (RingHomClass.toRingHom eB.symm) := RingHomInvPair.of_ringEquiv eB
  letI : RingHomInvPair (RingHomClass.toRingHom eB.symm)
      (RingHomClass.toRingHom eB) := RingHomInvPair.of_ringEquiv_symm eB
  have comm' : psi ≫ eB.toCommRingCatIso.inv = eA.toCommRingCatIso.inv ≫ phi := by
    calc
      psi ≫ eB.toCommRingCatIso.inv =
          eA.toCommRingCatIso.inv ≫ (eA.toCommRingCatIso.hom ≫ psi) ≫
            eB.toCommRingCatIso.inv := by
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eA.toCommRingCatIso.inv ≫ (phi ≫ eB.toCommRingCatIso.hom) ≫
          eB.toCommRingCatIso.inv := by rw [comm]
      _ = eA.toCommRingCatIso.inv ≫ phi := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha₁ : eA.toCommRingCatIso.hom ≫ eA.toCommRingCatIso.inv = 𝟙 A :=
    eA.toCommRingCatIso.hom_inv_id
  have hb₁ : eB.toCommRingCatIso.hom ≫ eB.toCommRingCatIso.inv = 𝟙 B :=
    eB.toCommRingCatIso.hom_inv_id
  have ha₂ : eA.toCommRingCatIso.inv ≫ eA.toCommRingCatIso.hom = 𝟙 C :=
    eA.toCommRingCatIso.inv_hom_id
  have hb₂ : eB.toCommRingCatIso.inv ≫ eB.toCommRingCatIso.hom = 𝟙 D :=
    eB.toCommRingCatIso.inv_hom_id
  refine
    { toFun := P.restriction eA.toCommRingCatIso.hom eB.toCommRingCatIso.hom
        comm Q inferInstance inferInstance hA hB hC hD h h'
      invFun := Q.restriction eA.toCommRingCatIso.inv eB.toCommRingCatIso.inv
        comm' P inferInstance inferInstance hC hD hA hB h' h
      map_add' := map_add _
      map_smul' := fun r x ↦ map_smulₛₗ _ r x
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have comm₁ : phi ≫ (eB.toCommRingCatIso.hom ≫ eB.toCommRingCatIso.inv) =
        (eA.toCommRingCatIso.hom ≫ eA.toCommRingCatIso.inv) ≫ phi := by
      calc
        phi ≫ (eB.toCommRingCatIso.hom ≫ eB.toCommRingCatIso.inv) = phi ≫ 𝟙 B :=
          congrArg (fun k ↦ phi ≫ k) hb₁
        _ = phi := Category.comp_id phi
        _ = 𝟙 A ≫ phi := (Category.id_comp phi).symm
        _ = (eA.toCommRingCatIso.hom ≫ eA.toCommRingCatIso.inv) ≫ phi :=
          congrArg (fun k ↦ k ≫ phi) ha₁.symm
    have hc := P.restriction_comp eA.toCommRingCatIso.hom eB.toCommRingCatIso.hom
      eA.toCommRingCatIso.inv eB.toCommRingCatIso.inv comm comm' comm₁
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      Q P hA hB hC hD hA hB h h' h x
    apply hc.trans
    apply (P.restriction_congr P _ (𝟙 A) _ (𝟙 B) ha₁ hb₁ comm₁ (by simp)
      inferInstance inferInstance inferInstance inferInstance hA hB hA hB h h x).trans
    exact P.restriction_id inferInstance inferInstance hA hB h x
  · intro x
    have comm₂ : psi ≫ (eB.toCommRingCatIso.inv ≫ eB.toCommRingCatIso.hom) =
        (eA.toCommRingCatIso.inv ≫ eA.toCommRingCatIso.hom) ≫ psi := by
      calc
        psi ≫ (eB.toCommRingCatIso.inv ≫ eB.toCommRingCatIso.hom) = psi ≫ 𝟙 D :=
          congrArg (fun k ↦ psi ≫ k) hb₂
        _ = psi := Category.comp_id psi
        _ = 𝟙 C ≫ psi := (Category.id_comp psi).symm
        _ = (eA.toCommRingCatIso.inv ≫ eA.toCommRingCatIso.hom) ≫ psi :=
          congrArg (fun k ↦ k ≫ psi) ha₂.symm
    have hc := Q.restriction_comp eA.toCommRingCatIso.inv eB.toCommRingCatIso.inv
      eA.toCommRingCatIso.hom eB.toCommRingCatIso.hom comm' comm comm₂
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      P Q hC hD hA hB hC hD h' h h' x
    apply hc.trans
    apply (Q.restriction_congr Q _ (𝟙 C) _ (𝟙 D) ha₂ hb₂ comm₂ (by simp)
      inferInstance inferInstance inferInstance inferInstance hC hD hC hD h' h' x).trans
    exact Q.restriction_id inferInstance inferInstance hC hD h' x

/-- The canonical localization ring isomorphism for an actual affine principal open. -/
noncomputable def affineBasicOpenRingEquiv {Z : Scheme.{u}} (U : Z.affineOpens)
    (a : Γ(Z, U)) : Localization.Away a ≃+* Γ(Z, Z.affineBasicOpen a) := by
  letI : Algebra Γ(Z, U) Γ(Z, Z.affineBasicOpen a) :=
    Scheme.algebra_section_section_basicOpen a
  letI : IsLocalization.Away a Γ(Z, Z.affineBasicOpen a) :=
    U.property.isLocalization_basicOpen a
  exact (IsLocalization.algEquiv (.powers a) (Localization.Away a)
    Γ(Z, Z.affineBasicOpen a)).toRingEquiv

/-- The ring isomorphism identifies localization of a numerator with actual restriction. -/
@[simp] theorem affineBasicOpenRingEquiv_algebraMap {Z : Scheme.{u}} (U : Z.affineOpens)
    (a r : Γ(Z, U)) :
    affineBasicOpenRingEquiv U a (algebraMap Γ(Z, U) (Localization.Away a) r) =
      (Z.presheaf.map (homOfLE (X := Z.Opens) (Z.basicOpen_le a)).op).hom r := by
  letI : Algebra Γ(Z, U) Γ(Z, Z.affineBasicOpen a) :=
    Scheme.algebra_section_section_basicOpen a
  letI : IsLocalization.Away a Γ(Z, Z.affineBasicOpen a) :=
    U.property.isLocalization_basicOpen a
  exact (IsLocalization.algEquiv (.powers a) (Localization.Away a)
    Γ(Z, Z.affineBasicOpen a)).commutes r

/-- Simultaneous localization is the section-ring map on the actual principal opens. -/
theorem affineBasicOpenRingEquiv_square
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U) (a : Γ(X, U)) :
    CommRingCat.ofHom (Localization.awayMap (f.appLE U V hVU).hom a) ≫
        (affineBasicOpenRingEquiv V ((f.appLE U V hVU).hom a)).toCommRingCatIso.hom =
      (affineBasicOpenRingEquiv U a).toCommRingCatIso.hom ≫
        f.appLE (X.affineBasicOpen a)
          (Y.affineBasicOpen ((f.appLE U V hVU).hom a))
          (affineBasicOpen_le_preimage f U V hVU a) := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (.powers a)
  ext r
  change affineBasicOpenRingEquiv V ((f.appLE U V hVU).hom a)
      (Localization.awayMap (f.appLE U V hVU).hom a
        (algebraMap Γ(X, U) (Localization.Away a) r)) =
    (f.appLE (X.affineBasicOpen a)
      (Y.affineBasicOpen ((f.appLE U V hVU).hom a))
      (affineBasicOpen_le_preimage f U V hVU a)).hom
        (affineBasicOpenRingEquiv U a (algebraMap Γ(X, U) (Localization.Away a) r))
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    affineBasicOpenRingEquiv_algebraMap]
  exact congrArg (fun g : Γ(X, U) ⟶
      Γ(Y, Y.affineBasicOpen ((f.appLE U V hVU).hom a)) ↦ g.hom r)
    (affineRestriction_comm f U (X.affineBasicOpen a) (X.basicOpen_le a)
      V (Y.affineBasicOpen ((f.appLE U V hVU).hom a))
      (Y.basicOpen_le ((f.appLE U V hVU).hom a)) hVU
      (affineBasicOpen_le_preimage f U V hVU a))

/-- A relative dualizing sheaf for `f` is a coherent module with explicit finite/open models
whose charts commute with the fixed algebraic transitions on every nested affine pair. -/
structure RelativeDualizingSheaf where
  /-- The coherent module sheaf on the source. -/
  module : RingedSpace.Coh Y.toRingedSpace
  /-- The canonical affine identification with a chosen finite/open ring presentation. -/
  sectionIso : ∀ (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)),
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj module.obj ≅
      P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)
  /-- Affine charts commute with the fixed, sheaf-independent algebraic transition. -/
  restriction_naturality : ∀ (U U' : X.affineOpens) (hU : U' ≤ U)
      (V V' : Y.affineOpens) (hV : V' ≤ V)
      (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
      (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
      (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
      (s : (RingedSpace.moduleSectionsEvaluationFunctor
        Y.toRingedSpace V).obj module.obj),
    affineTransition f U U' hU V V' hV hVU hVU'
        P Q
        ((sectionIso U V hVU P).hom s) =
      (sectionIso U' V' hVU' Q).hom (restrictSections module.obj V V' hV s)

namespace RelativeDualizingSheaf

/-- Construct a relative dualizing sheaf from its coherent module, affine models, prescribed
restriction compatibility with the fixed algebraic transitions. -/
def of := @RelativeDualizingSheaf.mk

/-- The canonical affine identification attached to the chosen presentation of a relative
dualizing sheaf. -/
def chosenSectionIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj W.module.obj ≅
      P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) :=
  W.sectionIso U V hVU P

/-- The affine principal-section identification obtained by localizing the ambient chart
and the actual sheaf restriction map. No freely chosen comparison is used. -/
noncomputable def principalSectionIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (a : Γ(X, U)) :
    principalSections W.module.obj V ((f.appLE U V hVU).hom a) ≅
      P.awayModuleRestricted
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) a :=
  letI := principalLocalizationMap_isIso W.module.obj W.module.property V
    ((f.appLE U V hVU).hom a)
  (asIso (principalLocalizationMap W.module.obj V ((f.appLE U V hVU).hom a))).symm ≪≫
    localizedSectionsIso ((f.appLE U V hVU).hom a) (W.sectionIso U V hVU P) ≪≫
    localizedScalarIso ((f.appLE U V hVU).hom a)
      (P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) ≪≫
    (ModuleCat.restrictScalars (algebraMap Γ(Y, V)
      (Localization.Away ((f.appLE U V hVU).hom a)))).mapIso
      (P.awayModuleIso
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) a).symm

/-- The target-principal identification obtained by localizing the ambient chart and
actual sheaf restriction, then applying the fixed target-localization isomorphism. -/
noncomputable def targetPrincipalSectionIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (b : Γ(Y, V)) :
    principalSections W.module.obj V b ≅
      P.awayTargetModuleRestricted
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) b :=
  letI := principalLocalizationMap_isIso W.module.obj W.module.property V b
  (asIso (principalLocalizationMap W.module.obj V b)).symm ≪≫
    localizedSectionsIso b (W.sectionIso U V hVU P) ≪≫
    localizedScalarIso b (P.module
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) ≪≫
    (ModuleCat.restrictScalars (algebraMap Γ(Y, V) (Localization.Away b))).mapIso
      (P.awayTargetModuleIso
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) b)

/-- The prescribed canonical transition between chosen affine models. -/
noncomputable def transition (W : RelativeDualizingSheaf f)
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU')) :
    P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) →ₛₗ[
          (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom]
      Q.module
        (IsLocallyNoetherian.component_noetherian U')
        (IsLocallyNoetherian.component_noetherian V')
        (affineQuasiFinite f U' V' hVU') :=
  affineTransition f U U' hU V V' hV hVU hVU'
    P Q

/-- Chosen-model transition is natural with respect to restriction of sheaf sections. -/
theorem transition_naturality (W : RelativeDualizingSheaf f)
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
    (s : Γ(W.module.obj, V)) :
    transition f W U U' hU V V' hV hVU hVU' P Q
        ((W.sectionIso U V hVU P).hom s) =
      (W.sectionIso U' V' hVU' Q).hom
        (restrictSections W.module.obj V V' hV s) :=
  W.restriction_naturality U U' hU V V' hV hVU hVU' P Q s

/-- The prescribed transition for an identity inclusion is the identity map. -/
theorem transition_id (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (x : P.module
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (affineQuasiFinite f U V hVU)) :
    transition f W U U le_rfl V V le_rfl hVU hVU P P x = x := by
  obtain ⟨s, rfl⟩ := (W.sectionIso U V hVU P).toLinearEquiv.surjective x
  change transition f W U U le_rfl V V le_rfl hVU hVU P P
    ((W.sectionIso U V hVU P).hom s) = (W.sectionIso U V hVU P).hom s
  apply (transition_naturality f W U U le_rfl V V le_rfl hVU hVU P P s).trans
  apply congrArg (fun t ↦ (W.sectionIso U V hVU P).hom t)
  change W.module.obj.val.map (𝟙 (Opposite.op V.1)) s = s
  rw [W.module.obj.val.map_id]
  rfl

/-- Chosen-model transitions along two successive affine restrictions satisfy the cocycle
law. -/
theorem transition_comp (W : RelativeDualizingSheaf f)
    (U₀ U₁ U₂ : X.affineOpens) (hU₀₁ : U₁ ≤ U₀) (hU₁₂ : U₂ ≤ U₁)
    (hU₀₂ : U₂ ≤ U₀) (V₀ V₁ V₂ : Y.affineOpens)
    (hV₀₁ : V₁ ≤ V₀) (hV₁₂ : V₂ ≤ V₁) (hV₀₂ : V₂ ≤ V₀)
    (hV₀U₀ : V₀ ≤ f ⁻¹ᵁ U₀) (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁)
    (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (P₀ : Algebra.RelativeDualizingModule.Presentation (f.appLE U₀ V₀ hV₀U₀))
    (P₁ : Algebra.RelativeDualizingModule.Presentation (f.appLE U₁ V₁ hV₁U₁))
    (P₂ : Algebra.RelativeDualizingModule.Presentation (f.appLE U₂ V₂ hV₂U₂))
    (x : P₀.module
      (IsLocallyNoetherian.component_noetherian U₀)
      (IsLocallyNoetherian.component_noetherian V₀)
      (affineQuasiFinite f U₀ V₀ hV₀U₀)) :
    transition f W U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hV₁U₁ hV₂U₂ P₁ P₂
        (transition f W U₀ U₁ hU₀₁ V₀ V₁ hV₀₁ hV₀U₀ hV₁U₁ P₀ P₁ x) =
      transition f W U₀ U₂ hU₀₂ V₀ V₂ hV₀₂ hV₀U₀ hV₂U₂ P₀ P₂ x := by
  obtain ⟨s, rfl⟩ := (W.sectionIso U₀ V₀ hV₀U₀ P₀).toLinearEquiv.surjective x
  change transition f W U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hV₁U₁ hV₂U₂ P₁ P₂
    (transition f W U₀ U₁ hU₀₁ V₀ V₁ hV₀₁ hV₀U₀ hV₁U₁ P₀ P₁
      ((W.sectionIso U₀ V₀ hV₀U₀ P₀).hom s)) =
    transition f W U₀ U₂ hU₀₂ V₀ V₂ hV₀₂ hV₀U₀ hV₂U₂ P₀ P₂
      ((W.sectionIso U₀ V₀ hV₀U₀ P₀).hom s)
  calc
    _ = transition f W U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hV₁U₁ hV₂U₂ P₁ P₂
        ((W.sectionIso U₁ V₁ hV₁U₁ P₁).hom (restrictSections W.module.obj V₀ V₁ hV₀₁ s)) :=
      congrArg (transition f W U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hV₁U₁ hV₂U₂ P₁ P₂)
        (transition_naturality f W U₀ U₁ hU₀₁ V₀ V₁ hV₀₁ hV₀U₀ hV₁U₁ P₀ P₁ s)
    _ = (W.sectionIso U₂ V₂ hV₂U₂ P₂).hom
        (restrictSections W.module.obj V₁ V₂ hV₁₂
          (restrictSections W.module.obj V₀ V₁ hV₀₁ s)) :=
      transition_naturality f W U₁ U₂ hU₁₂ V₁ V₂ hV₁₂ hV₁U₁ hV₂U₂ P₁ P₂ _
    _ = (W.sectionIso U₂ V₂ hV₂U₂ P₂).hom
        (restrictSections W.module.obj V₀ V₂ hV₀₂ s) :=
      congrArg (fun t ↦ (W.sectionIso U₂ V₂ hV₂U₂ P₂).hom t)
        (W.module.obj.val.map_comp_apply (homOfLE (X := Y.Opens) hV₀₁).op
          (homOfLE (X := Y.Opens) hV₁₂).op s).symm
    _ = _ := (transition_naturality f W U₀ U₂ hU₀₂ V₀ V₂ hV₀₂ hV₀U₀ hV₂U₂ P₀ P₂ s).symm

/-- An affine identification with another explicit model is obtained from the chosen one by
the canonical presentation comparison. -/
def sectionComparison (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (i : @AlgHom Γ(X, U) P.finiteModel
      Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (htriangle : Q.toTarget.hom.comp
      (Algebra.RelativeDualizingModule.Presentation.refinementRingHom P
        Q i) = P.toTarget.hom) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj W.module.obj ⟶
      P.module (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) :=
  (W.sectionIso U V hVU Q).hom ≫
    Algebra.RelativeDualizingModule.Presentation.comparison P
      Q
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (affineQuasiFinite f U V hVU) i htriangle

/-- Affine identifications are independent of a chain of refinements: direct comparison
agrees with successive canonical presentation comparisons. -/
theorem sectionComparison_comp (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P₀ P₁ Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (i₀₁ : @AlgHom Γ(X, U) P₀.finiteModel P₁.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra)
    (i₁ : @AlgHom Γ(X, U) P₁.finiteModel
      Q.finiteModel _ _ _
      P₁.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (htriangle₀₁ : P₁.toTarget.hom.comp
      (Algebra.RelativeDualizingModule.Presentation.refinementRingHom P₀ P₁ i₀₁) =
        P₀.toTarget.hom)
    (htriangle₁ : Q.toTarget.hom.comp
      (Algebra.RelativeDualizingModule.Presentation.refinementRingHom P₁
        Q i₁) = P₁.toTarget.hom)
    (htriangle₀ : Q.toTarget.hom.comp
      (Algebra.RelativeDualizingModule.Presentation.refinementRingHom P₀
        Q
        (Algebra.RelativeDualizingModule.Presentation.refinementComp P₀ P₁
          Q i₀₁ i₁)) = P₀.toTarget.hom) :
    sectionComparison f W U V hVU P₀ Q
        (Algebra.RelativeDualizingModule.Presentation.refinementComp P₀ P₁
          Q i₀₁ i₁) htriangle₀ =
      sectionComparison f W U V hVU P₁ Q i₁ htriangle₁ ≫
        Algebra.RelativeDualizingModule.Presentation.comparison P₀ P₁
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V)
          (affineQuasiFinite f U V hVU) i₀₁ htriangle₀₁ := by
  dsimp only [sectionComparison]
  rw [Algebra.RelativeDualizingModule.Presentation.comparison_comp P₀ P₁ Q
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    (affineQuasiFinite f U V hVU) i₀₁ i₁ htriangle₀₁ htriangle₁ htriangle₀]
  exact (Category.assoc _ _ _).symm

/-- Actual principal-open restriction is carried by the chosen affine identification to the
canonical map whose localization comparison is `Presentation.awayModuleIso`. -/
theorem principalRestriction_awayModuleIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (a : Γ(X, U)) (s : Γ(W.module.obj, V)) :
    (principalSectionIso f W U V hVU P a).hom
        (restrictSectionsLinear W.module.obj V
          (Y.affineBasicOpen ((f.appLE U V hVU).hom a))
          (Y.affineBasicOpen_le ((f.appLE U V hVU).hom a)) s) =
      P.awayRestrictionLinear
        (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V)
          (affineQuasiFinite f U V hVU) a
        ((W.sectionIso U V hVU P).hom s) := by
  let b := (f.appLE U V hVU).hom a
  letI := principalLocalizationMap_isIso W.module.obj W.module.property V b
  rw [← principalLocalizationMap_mk W.module.obj V b s]
  change (P.awayModuleIso
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) a).inv
    ((localizedSectionsIso b (W.sectionIso U V hVU P)).hom
      ((asIso (principalLocalizationMap W.module.obj V b)).inv
        ((asIso (principalLocalizationMap W.module.obj V b)).hom
          (LocalizedModule.mkLinearMap (Submonoid.powers b) Γ(W.module.obj, V) s)))) = _
  rw [Iso.hom_inv_id_apply]
  exact congrArg (fun z ↦ (P.awayModuleIso
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) a).inv z)
    (localizedSectionsIso_mk b (W.sectionIso U V hVU P) s)

/-- Actual restriction to a target principal open is carried by the smaller affine-pair
identification to the canonical map defined by `RelativeDualizingModule.awayTargetIso`. -/
theorem targetPrincipalRestriction_awayTargetIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (b : Γ(Y, V)) (s : Γ(W.module.obj, V)) :
    (targetPrincipalSectionIso f W U V hVU P b).hom
        (restrictSectionsLinear W.module.obj V (Y.affineBasicOpen b)
          (Y.affineBasicOpen_le b) s) =
      P.awayTargetRestrictionLinear
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) b
        ((W.sectionIso U V hVU P).hom s) := by
  letI := principalLocalizationMap_isIso W.module.obj W.module.property V b
  rw [← principalLocalizationMap_mk W.module.obj V b s]
  change (P.awayTargetModuleIso
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b).hom
    ((localizedSectionsIso b (W.sectionIso U V hVU P)).hom
      ((asIso (principalLocalizationMap W.module.obj V b)).inv
        ((asIso (principalLocalizationMap W.module.obj V b)).hom
          (LocalizedModule.mkLinearMap (Submonoid.powers b) Γ(W.module.obj, V) s)))) = _
  rw [Iso.hom_inv_id_apply]
  exact congrArg (fun z ↦ (P.awayTargetModuleIso
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b).hom z)
    (localizedSectionsIso_mk b (W.sectionIso U V hVU P) s)

/-- A module-sheaf isomorphism induces an isomorphism on sections of an affine open. -/
def sectionsIso {M N : Y.Modules} (i : M ≅ N) (V : Y.affineOpens) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj M ≅
      (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj N :=
  (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).mapIso i

/-- The isomorphism between chosen affine models induced by a sheaf isomorphism and the two
stored affine identifications. -/
def modelIso (W W' : RelativeDualizingSheaf f)
    (i : W.module.obj ≅ W'.module.obj) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) ≅
      P.module
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU) :=
  (W.sectionIso U V hVU P).symm ≪≫ sectionsIso i V ≪≫
    W'.sectionIso U V hVU P

/-- A sheaf isomorphism preserves the chart at every finite/open presentation. -/
def PreservesAffineIdentifications (W W' : RelativeDualizingSheaf f)
    (i : W.module.obj ≅ W'.module.obj) : Prop :=
  ∀ (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)),
    (sectionsIso i V).hom ≫ (W'.sectionIso U V hVU P).hom =
      (W.sectionIso U V hVU P).hom

/-- A sheaf isomorphism intertwines the prescribed canonical transitions on all nested
compatible affine pairs. -/
def PreservesTransitions (W W' : RelativeDualizingSheaf f)
    (i : W.module.obj ≅ W'.module.obj) : Prop :=
  ∀ (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
    (x : P.module
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (affineQuasiFinite f U V hVU)),
    transition f W' U U' hU V V' hV hVU hVU' P Q
        ((modelIso f W W' i U V hVU P).hom x) =
      (modelIso f W W' i U' V' hVU' Q).hom
        (transition f W U U' hU V V' hV hVU hVU' P Q x)

/-- A sheaf isomorphism is compatible when it preserves both the canonical affine
identifications and their prescribed restriction-transition system. -/
def Compatible (W W' : RelativeDualizingSheaf f)
    (i : W.module.obj ≅ W'.module.obj) : Prop :=
  PreservesAffineIdentifications f W W' i ∧ PreservesTransitions f W W' i

/-- Compatibility of a sheaf isomorphism is exactly preservation of affine identifications
and of every prescribed canonical transition. -/
theorem compatible_iff (W W' : RelativeDualizingSheaf f)
    (i : W.module.obj ≅ W'.module.obj) :
    Compatible f W W' i ↔
      PreservesAffineIdentifications f W W' i ∧
        PreservesTransitions f W W' i := Iff.rfl

/-- The defining specification exposes coherence and compatibility of every affine
identification with the prescribed canonical restriction maps. -/
theorem spec (W : RelativeDualizingSheaf f) :
    W.module.obj.IsCoherent ∧
      ∀ (U U' : X.affineOpens) (hU : U' ≤ U)
        (V V' : Y.affineOpens) (hV : V' ≤ V)
        (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
        (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
        (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
        (s : Γ(W.module.obj, V)),
        transition f W U U' hU V V' hV hVU hVU' P Q
            ((W.sectionIso U V hVU P).hom s) =
          (W.sectionIso U' V' hVU' Q).hom
            (restrictSections W.module.obj V V' hV s) :=
  ⟨W.module.property, W.restriction_naturality⟩

/-- Explicit finite/open presentations on the compatible affine pairs of `f`.
This is input data, not a witness selected from Zariski's main theorem. -/
abbrev AffinePresentations :=
  ∀ (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U),
    Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)

/-- Zariski's main theorem supplies a finite/open presentation on every compatible
pair of affine opens. This is an existence statement, not a choice of presentation. -/
theorem nonempty_affinePresentation
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U) :
    Nonempty (Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) := by
  let phi := f.appLE U V hVU
  let g := Spec.map phi
  haveI : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (Spec.map phi)
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := phi)).mpr
      (affineQuasiFinite f U V hVU).1
  haveI : LocallyQuasiFinite g := by
    change LocallyQuasiFinite (Spec.map phi)
    exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite) (φ := phi)).mpr
      (affineQuasiFinite f U V hVU).2
  obtain ⟨Z, j, pi, hZ, hj, hpi, hfac⟩ :=
    exists_affine_openImmersion_finiteFactorization g
  letI := hZ
  letI := hj
  letI := hpi
  obtain ⟨a, ha⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ pi)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ Z.isoSpec.hom)
  haveI : IsFinite (Spec.map a) := by
    rw [ha]
    infer_instance
  haveI : IsOpenImmersion (Spec.map b) := by
    rw [hb]
    infer_instance
  refine ⟨{ finiteModel := Γ(Z, ⊤)
            toFinite := a
            toTarget := b
            fac := ?_
            finite := (IsFinite.SpecMap_iff a).mp inferInstance
            openImmersion := inferInstance }⟩
  apply Spec.map_injective
  rw [Spec.map_comp, ha, hb]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hfac

/-- The ring trace on a specified affine finite/open presentation. -/
def affineTraceElement [Flat f]
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) :=
  @Algebra.RelativeDualizingModule.TraceElement.traceFromComparison
    Γ(X, U) P.finiteModel Γ(Y, V) _ _ _
    (IsLocallyNoetherian.component_noetherian U)
    P.toFinite.hom.toAlgebra (f.appLE U V hVU).hom.toAlgebra
    P.toTarget.hom.toAlgebra P.isScalarTower P.finite
    (Flat.flat_appLE f U.2 V.2 hVU)

/-- Refinement of finite/open presentations preserves the specified affine trace. -/
theorem affineTraceElement_comparison [Flat f]
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (i : @AlgHom Γ(X, U) P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp
      (Algebra.RelativeDualizingModule.Presentation.refinementRingHom P Q i) =
        P.toTarget.hom) :
    P.comparison Q (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) i hi
      (affineTraceElement f U V hVU Q) = affineTraceElement f U V hVU P := by
  exact Algebra.RelativeDualizingModule.Presentation.traceElement_comparison P Q
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)
    (Flat.flat_appLE f U.2 V.2 hVU) i hi

/-- The fixed common-refinement isomorphism carries the affine trace to the affine trace. -/
theorem affineTraceElement_canonicalIso [Flat f]
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (P.canonicalIso Q (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
      (affineTraceElement f U V hVU P) = affineTraceElement f U V hVU Q := by
  let R := P.tensor Q
  let a := P.comparison R (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)
    (P.tensorLeft Q) (P.tensorLeft_triangle Q)
  let b := Q.comparison R (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)
    (P.tensorRight Q) (P.tensorRight_triangle Q)
  have ha : a (affineTraceElement f U V hVU R) = affineTraceElement f U V hVU P :=
    affineTraceElement_comparison f U V hVU P R _ _
  have hb : b (affineTraceElement f U V hVU R) = affineTraceElement f U V hVU Q :=
    affineTraceElement_comparison f U V hVU Q R _ _
  have triangle : a ≫ (P.canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom = b :=
    Algebra.RelativeDualizingModule.Presentation.comparison_canonicalIso P Q R
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)
      (P.tensorLeft Q) (P.tensorRight Q)
      (P.tensorLeft_triangle Q) (P.tensorRight_triangle Q)
  rw [← ha]
  exact (congrArg (fun g ↦ g (affineTraceElement f U V hVU R)) triangle).trans hb

/-- Localization and change of finite/open presentation preserve the explicit ring trace
under the fixed transition. This obligation includes simultaneous changes of base open. -/
theorem affineTraceElement_transition [Flat f]
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU')) :
    affineTransition f U U' hU V V' hV hVU hVU' P Q
      (affineTraceElement f U V hVU P) =
        affineTraceElement f U' V' hVU' Q := by
  exact P.restriction_trace
    (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
    (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
    (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
    (affineRestriction_isOpenImmersion U U' hU)
    (affineRestriction_isOpenImmersion V V' hV)
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    (IsLocallyNoetherian.component_noetherian U')
    (IsLocallyNoetherian.component_noetherian V')
    (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')
    (Flat.flat_appLE f U.2 V.2 hVU) (Flat.flat_appLE f U'.2 V'.2 hVU')

namespace StandardGluing

set_option backward.isDefEq.respectTransparency false



/-- A compatible affine pair contained in an open of the source. -/
structure Chart (O : Y.Opens) where
  base : X.affineOpens
  source : Y.affineOpens
  over : source ≤ f ⁻¹ᵁ base
  within : source.1 ≤ O
  finiteModel : Algebra.RelativeDualizingModule.Presentation.SmallModel (f.appLE base source over)

/-- The source opens of all finite/open charts form a basis of the source scheme. -/
theorem isBasis_chartSources : TopologicalSpace.Opens.IsBasis
    (Set.range (fun c : Chart f ⊤ ↦ c.source.1)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro O y hy
  obtain ⟨U, hU, hyU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, hVO⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ O ⊓ f ⁻¹ᵁ U from ⟨hy, hyU⟩)
  have hover : V ≤ f ⁻¹ᵁ U := fun _ hx ↦ (hVO hx).2
  obtain ⟨P⟩ := nonempty_affinePresentation f ⟨U, hU⟩ ⟨V, hV⟩ hover
  exact ⟨V, ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hover, le_top, P.smallModel⟩, rfl⟩,
    hyV, fun _ hx ↦ (hVO hx).1⟩

/-- The prescribed algebraic module on an affine chart. -/
abbrev Chart.model {O : Y.Opens} (c : Chart f O) : ModuleCat Γ(Y, c.source) :=
  c.finiteModel.presentation.module
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (affineQuasiFinite f c.base c.source c.over)

/-- Regard a chart of a smaller open as a chart of a larger open. -/
def Chart.enlarge {O O' : Y.Opens} (c : Chart f O') (h : O' ≤ O) : Chart f O :=
  { c with within := c.within.trans h }

/-- All chart values on an open, before imposing compatibility. -/
abbrev Families (O : Y.Opens) := ∀ c : Chart f O, c.model f

/-- The ambient ring acts on each component through actual restriction to its chart.
Only the family action is registered, leaving the chart's original scalar action intact. -/
local instance familiesModule (O : Y.Opens) : Module Γ(Y, O) (Families f O) :=
  @Pi.module (Chart f O) (fun c ↦ c.model f) Γ(Y, O) inferInstance
    (fun _ ↦ inferInstance)
    (fun c ↦ Module.compHom (c.model f)
      (Y.presheaf.map (homOfLE c.within).op).hom)

/-- A family is compatible precisely when it commutes with the fixed algebraic transitions,
including changes of the affine base open. -/
def IsCompatible {O : Y.Opens} (s : Families f O) : Prop :=
  ∀ (c d : Chart f O) (hU : d.base ≤ c.base) (hV : d.source ≤ c.source),
    affineTransition f c.base d.base hU c.source d.source hV c.over d.over
      c.finiteModel.presentation d.finiteModel.presentation (s c) = s d

/-- Ambient scalar multiplication preserves the transition equations, by functoriality of
restriction of the structure sheaf. -/
theorem compatible_smul (O : Y.Opens) (r : Γ(Y, O)) (s : Families f O)
    (hs : IsCompatible f s) : IsCompatible f (r • s) := by
  intro c d hU hV
  change affineTransition f c.base d.base hU c.source d.source hV c.over d.over
    c.finiteModel.presentation d.finiteModel.presentation
    ((Y.presheaf.map (homOfLE c.within).op).hom r • s c) =
      (Y.presheaf.map (homOfLE d.within).op).hom r • s d
  rw [map_smulₛₗ, hs c d hU hV]
  have hr : (Y.presheaf.map (homOfLE hV).op).hom
      ((Y.presheaf.map (homOfLE c.within).op).hom r) =
      (Y.presheaf.map (homOfLE d.within).op).hom r :=
    congrArg (fun g : Γ(Y, O) ⟶ Γ(Y, d.source) ↦ g.hom r)
      (Y.presheaf.map_comp (homOfLE c.within).op (homOfLE hV).op).symm
  exact congrArg (fun a : Γ(Y, d.source) ↦ a • s d) hr

/-- The module of compatible chart values. No charts or sections are selected. -/
def compatibleFamilies (O : Y.Opens) : Submodule Γ(Y, O) (Families f O) where
  carrier := {s | IsCompatible f s}
  zero_mem' := by
    intro c d hU hV
    exact map_zero _
  add_mem' := by
    intro s t hs ht c d hU hV
    change affineTransition f c.base d.base hU c.source d.source hV c.over d.over
      c.finiteModel.presentation d.finiteModel.presentation (s c + t c) = s d + t d
    rw [map_add, hs c d hU hV, ht c d hU hV]
  smul_mem' := fun r s hs ↦ compatible_smul f O r s hs

set_option maxHeartbeats 800000 in
/-- Restriction just forgets the values on charts outside the smaller open. -/
def restrict {O O' : Y.Opens} (h : O' ≤ O) :
    compatibleFamilies f O →+ compatibleFamilies f O' where
  toFun s := ⟨fun c ↦ s.1 (c.enlarge f h), by
    intro c d hU hV
    exact (show IsCompatible f s.1 from s.2)
      (c.enlarge f h) (d.enlarge f h) hU hV⟩
  map_zero' := by
    apply Subtype.ext
    funext c
    rfl
  map_add' := by
    intro s t
    apply Subtype.ext
    funext c
    rfl

/-- Restriction evaluates the same family on the included chart. -/
@[simp] theorem restrict_apply {O O' : Y.Opens} (h : O' ≤ O)
    (s : compatibleFamilies f O) (c : Chart f O') :
    (restrict f h s).1 c = s.1 (c.enlarge f h) := rfl

/-- Successive restrictions retain exactly the coordinates of the composite inclusion. -/
@[simp] theorem restrict_restrict {O₀ O₁ O₂ : Y.Opens}
    (h₀₁ : O₁ ≤ O₀) (h₁₂ : O₂ ≤ O₁) (s : compatibleFamilies f O₀) :
    restrict f h₁₂ (restrict f h₀₁ s) = restrict f (h₁₂.trans h₀₁) s := by
  apply Subtype.ext
  rfl

/-- Forgetting chart values is semilinear for actual restriction of the ambient ring. -/
theorem restrict_smul {O O' : Y.Opens} (h : O' ≤ O)
    (r : Γ(Y, O)) (s : compatibleFamilies f O) :
    restrict f h (r • s) =
      (Y.presheaf.map (homOfLE h).op).hom r • restrict f h s := by
  apply Subtype.ext
  funext c
  change (Y.presheaf.map (homOfLE (c.within.trans h)).op).hom r •
      (s.1 (c.enlarge f h) : c.model f) =
    (Y.presheaf.map (homOfLE c.within).op).hom
      ((Y.presheaf.map (homOfLE h).op).hom r) • (s.1 (c.enlarge f h) : c.model f)
  have hr : (Y.presheaf.map (homOfLE (c.within.trans h)).op).hom r =
      (Y.presheaf.map (homOfLE c.within).op).hom
        ((Y.presheaf.map (homOfLE h).op).hom r) :=
    congrArg (fun g : Γ(Y, O) ⟶ Γ(Y, c.source) ↦ g.hom r)
      (Y.presheaf.map_comp (homOfLE h).op (homOfLE c.within).op)
  exact congrArg (fun a : Γ(Y, c.source) ↦ a • (s.1 (c.enlarge f h) : c.model f)) hr

/-- Evaluate a family in any specified presentation, before imposing a sheaf condition. -/
def chartValue {O : Y.Opens} (s : compatibleFamilies f O)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U) (hVO : V.1 ≤ O)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) :=
  (P.smallModel.presentation.canonicalIso P
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
      (s.1 ⟨U, V, hVU, hVO, P.smallModel⟩)

/-- Normalization to the presentation already stored in a chart recovers its raw value. -/
@[simp] theorem chartValue_atChart {O : Y.Opens} (s : compatibleFamilies f O)
    (c : Chart f O) :
    chartValue f s c.base c.source c.over c.within c.finiteModel.presentation = s.1 c := by
  have h := s.2
    (⟨c.base, c.source, c.over, c.within, c.finiteModel.presentation.smallModel⟩ : Chart f O)
    c le_rfl le_rfl
  rw [affineTransition_same] at h
  exact h

/-- Coordinate evaluation commutes with the prescribed affine restriction maps.
This is an assertion about the original presheaf and uses no sheaf existence theorem. -/
theorem chartValue_naturality {O : Y.Opens} (s : compatibleFamilies f O)
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (hVO : V.1 ≤ O) (hVO' : V'.1 ≤ O)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU')) :
    affineTransition f U U' hU V V' hV hVU hVU' P Q
        (chartValue f s U V hVU hVO P) =
      chartValue f s U' V' hVU' hVO' Q := by
  let c : Chart f O := ⟨U, V, hVU, hVO, P.smallModel⟩
  let d : Chart f O := ⟨U', V', hVU', hVO', Q.smallModel⟩
  have hcompat := s.2 c d hU hV
  change P.restriction
      (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
      (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
      (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
      (affineRestriction_isOpenImmersion U U' hU)
      (affineRestriction_isOpenImmersion V V' hV)
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')
      ((P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)).hom (s.1 c)) =
    (Q.smallModel.presentation.canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U' V' hVU')).hom
      (s.1 d)
  change P.restriction
      (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
      (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
      (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
      (affineRestriction_isOpenImmersion U U' hU)
      (affineRestriction_isOpenImmersion V V' hV)
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')
      ((P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)).hom (s.1 c)) = _
  rw [Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_source]
  rw [← Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_target]
  exact congrArg (fun z ↦
    (Q.smallModel.presentation.canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U' V' hVU')).hom z) hcompat


/-- Enlarging the ambient open does not change any retained coordinate. -/
@[simp] theorem chartValue_restrict {O O' : Y.Opens} (h : O' ≤ O)
    (s : compatibleFamilies f O) (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVO : V.1 ≤ O')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    chartValue f (restrict f h s) U V hVU hVO P =
      chartValue f s U V hVU (hVO.trans h) P := rfl

/-- The fixed-base section-ring square for a principal subopen. -/
theorem Chart.principalSquare {O : Y.Opens} (c : Chart f O) (b : Γ(Y, c.source)) :
    f.appLE c.base c.source c.over ≫
        Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op =
      f.appLE c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over) := by
  simpa only [show (homOfLE (X := X.Opens) (le_refl c.base.1)).op = 𝟙 _ from rfl,
    X.presheaf.map_id, Category.id_comp] using
    affineRestriction_comm f c.base c.base le_rfl c.source (Y.affineBasicOpen b)
      (Y.basicOpen_le b) c.over ((Y.basicOpen_le b).trans c.over)

/-- A fixed-base presentation on a principal subopen keeps the original finite model. -/
def Chart.principalPresentation {O : Y.Opens} (c : Chart f O) (b : Γ(Y, c.source)) :
    Algebra.RelativeDualizingModule.Presentation
      (f.appLE c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over)) :=
  c.finiteModel.presentation.targetRestrict
    (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op)
    (c.principalSquare f b)
    (affineRestriction_isOpenImmersion c.source (Y.affineBasicOpen b) (Y.basicOpen_le b))

/-- The actual localization map on a chart coordinate. -/
def Chart.principalRestriction {O : Y.Opens} (c : Chart f O) (b : Γ(Y, c.source)) :
    c.model f →ₛₗ[(Y.presheaf.map
      (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom]
      (c.principalPresentation f b).module
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
        (affineQuasiFinite f c.base (Y.affineBasicOpen b)
          ((Y.basicOpen_le b).trans c.over)) :=
  c.finiteModel.presentation.targetRestriction
    (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op)
    (c.principalSquare f b)
    (affineRestriction_isOpenImmersion c.source (Y.affineBasicOpen b) (Y.basicOpen_le b))
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over))

/-- The smaller presentation module with scalars restricted to the chart ring. -/
abbrev Chart.principalModuleRestricted {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) : ModuleCat.{u} Γ(Y, c.source) :=
  restrictedAffineModule c.source (Y.affineBasicOpen b) (Y.basicOpen_le b)
    ((c.principalPresentation f b).module
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
      (affineQuasiFinite f c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over)))

/-- The linear view of restriction on a chart coordinate. -/
def Chart.principalRestrictionLinear {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) : c.model f →ₗ[Γ(Y, c.source)] c.principalModuleRestricted f b where
  toFun := c.principalRestriction f b
  map_add' := (c.principalRestriction f b).map_add
  map_smul' := (c.principalRestriction f b).map_smulₛₗ

/-- A principal coordinate restriction is localization over the actual affine section ring. -/
theorem Chart.principalRestriction_isLocalized {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    IsLocalizedModule.Away b (c.principalRestrictionLinear f b) := by
  letI : Algebra Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    c.source.property.isLocalization_basicOpen b
  exact @Algebra.RelativeDualizingModule.Presentation.targetRestriction_isLocalized
    _ _ _ _ _ c.finiteModel.presentation
    (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op)
    (c.principalSquare f b)
    (affineRestriction_isOpenImmersion c.source (Y.affineBasicOpen b) (Y.basicOpen_le b))
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over)) (.powers b)
    (c.source.property.isLocalization_basicOpen b)

/-- Fixed-base affine transition is the specified principal localization map. -/
theorem Chart.principalRestriction_eq_transition {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) (x : c.model f) :
    c.principalRestriction f b x =
      affineTransition f c.base c.base le_rfl c.source (Y.affineBasicOpen b)
        (Y.basicOpen_le b) c.over ((Y.basicOpen_le b).trans c.over)
        c.finiteModel.presentation (c.principalPresentation f b) x := by
  dsimp only [Chart.principalRestriction, Chart.principalPresentation, affineTransition]
  simp only [show (homOfLE (X := X.Opens) (le_refl c.base.1)).op = 𝟙 _ from rfl,
    X.presheaf.map_id]
  exact (c.finiteModel.presentation.restriction_targetRestrict
    (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op)
    (c.principalSquare f b)
    (affineRestriction_isOpenImmersion c.source (Y.affineBasicOpen b) (Y.basicOpen_le b))
    (by simpa only [show (homOfLE (X := X.Opens) (le_refl c.base.1)).op = 𝟙 _ from rfl,
      X.presheaf.map_id] using affineRestriction_isOpenImmersion c.base c.base le_rfl)
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over)) x).symm

/-- The canonical ring localization comparison uses the actual restriction of sections. -/
noncomputable def Chart.principalRingEquiv {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    Localization.Away b ≃+* Γ(Y, Y.affineBasicOpen b) := by
  letI : Algebra Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    c.source.property.isLocalization_basicOpen b
  exact (IsLocalization.algEquiv (.powers b) (Localization.Away b)
    Γ(Y, Y.affineBasicOpen b)).toRingEquiv

/-- On numerators the ring comparison is precisely the scheme restriction map. -/
@[simp] theorem Chart.principalRingEquiv_algebraMap {O : Y.Opens} (c : Chart f O)
    (b r : Γ(Y, c.source)) :
    c.principalRingEquiv f b (algebraMap Γ(Y, c.source) (Localization.Away b) r) =
      (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom r := by
  letI : Algebra Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    c.source.property.isLocalization_basicOpen b
  exact (IsLocalization.algEquiv (.powers b) (Localization.Away b)
    Γ(Y, Y.affineBasicOpen b)).commutes r

/-- The localization of a chart module identified with its actual principal-open module.
The inverse is the unique inverse supplied by the proved localization universal property. -/
noncomputable def Chart.principalLocalizationEquiv {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    LocalizedModule.Away b (c.model f) ≃ₗ[Γ(Y, c.source)]
      c.principalModuleRestricted f b := by
  letI := c.principalRestriction_isLocalized f b
  exact IsLocalizedModule.iso (.powers b) (c.principalRestrictionLinear f b)

@[simp] theorem Chart.principalLocalizationEquiv_mk {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) (x : c.model f) :
    c.principalLocalizationEquiv f b (LocalizedModule.mk x 1) =
      c.principalRestriction f b x := by
  letI := c.principalRestriction_isLocalized f b
  exact IsLocalizedModule.iso_mk_one (.powers b) (c.principalRestrictionLinear f b) x

/-- Comparison with target localization, with codomain the module over the actual
section ring of the principal open, rather than a standard localization ring. -/
noncomputable def Chart.principalAwayTargetEquiv {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    c.finiteModel.presentation.awayTargetModuleRestricted
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b ≃ₗ[Γ(Y, c.source)]
        c.principalModuleRestricted f b :=
  by
  let e := (c.finiteModel.presentation.awayTargetModuleIso
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (affineQuasiFinite f c.base c.source c.over) b).toLinearEquiv
  let eB : c.finiteModel.presentation.awayTargetModuleRestricted
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b ≃ₗ[Γ(Y, c.source)]
        LocalizedModule.Away b (c.model f) :=
    { toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := e.symm.map_add
      map_smul' := fun r x ↦ by
        change e.symm (algebraMap Γ(Y, c.source) (Localization.Away b) r • x) =
          r • e.symm x
        rw [map_smul, IsScalarTower.algebraMap_smul] }
  exact eB.trans (c.principalLocalizationEquiv f b)

/-- The entire localized module comparison commutes with `awayTargetModuleIso`,
not only its values on numerators. -/
@[simp] theorem Chart.principalAwayTargetEquiv_moduleIso {O : Y.Opens}
    (c : Chart f O) (b : Γ(Y, c.source)) (z : LocalizedModule.Away b (c.model f)) :
    c.principalAwayTargetEquiv f b
      ((c.finiteModel.presentation.awayTargetModuleIso
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) b).hom z) =
      c.principalLocalizationEquiv f b z := by
  change c.principalLocalizationEquiv f b
    ((c.finiteModel.presentation.awayTargetModuleIso
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b).toLinearEquiv.symm
        ((c.finiteModel.presentation.awayTargetModuleIso
          (IsLocallyNoetherian.component_noetherian c.base)
          (IsLocallyNoetherian.component_noetherian c.source)
          (affineQuasiFinite f c.base c.source c.over) b).toLinearEquiv z)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The comparison is semilinear for the canonical localization isomorphism of
actual section rings, including arbitrary localized scalars. -/
theorem Chart.principalAwayTargetEquiv_smul {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) (r : Localization.Away b)
    (x : c.finiteModel.presentation.awayTargetModule
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b) :
    c.principalAwayTargetEquiv f b (r • x) =
      c.principalRingEquiv f b r •
        (c.principalAwayTargetEquiv f b x :
          (c.principalPresentation f b).module
            (IsLocallyNoetherian.component_noetherian c.base)
            (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
            (affineQuasiFinite f c.base (Y.affineBasicOpen b)
              ((Y.basicOpen_le b).trans c.over))) := by
  let N := (c.principalPresentation f b).module
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over))
  letI : Module Γ(Y, Y.affineBasicOpen b) (c.principalModuleRestricted f b) :=
    inferInstanceAs (Module Γ(Y, Y.affineBasicOpen b) N)
  letI : Module (Localization.Away b) (c.principalModuleRestricted f b) :=
    Module.compHom (c.principalModuleRestricted f b) (c.principalRingEquiv f b).toRingHom
  letI : IsScalarTower Γ(Y, c.source) (Localization.Away b)
      (c.principalModuleRestricted f b) :=
    IsScalarTower.of_algebraMap_smul fun a y ↦ by
      change c.principalRingEquiv f b
        (algebraMap Γ(Y, c.source) (Localization.Away b) a) • (y : N) = _
      rw [Chart.principalRingEquiv_algebraMap]
      rfl
  exact ((c.principalAwayTargetEquiv f b).toLinearMap.extendScalarsOfIsLocalization
    (.powers b) (Localization.Away b)).map_smul r x

/-- The target-localization comparison commutes with the actual restriction map. -/
@[simp] theorem Chart.principalAwayTargetEquiv_restriction {O : Y.Opens}
    (c : Chart f O) (b : Γ(Y, c.source)) (x : c.model f) :
    c.principalAwayTargetEquiv f b
      (c.finiteModel.presentation.awayTargetRestriction
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) b x) =
      c.principalRestriction f b x := by
  change c.principalAwayTargetEquiv f b
    ((c.finiteModel.presentation.awayTargetModuleIso
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b).hom (LocalizedModule.mk x 1)) = _
  rw [Chart.principalAwayTargetEquiv_moduleIso, Chart.principalLocalizationEquiv_mk]

/-- The fixed-base affine transition commutes with the prescribed target-localization
isomorphism and localization of the original chart coordinate. -/
theorem Chart.principalAwayTargetEquiv_transition {O : Y.Opens}
    (c : Chart f O) (b : Γ(Y, c.source)) (x : c.model f) :
    c.principalAwayTargetEquiv f b
      ((c.finiteModel.presentation.awayTargetModuleIso
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) b).hom
          (LocalizedModule.mk x 1)) =
      affineTransition f c.base c.base le_rfl c.source (Y.affineBasicOpen b)
        (Y.basicOpen_le b) c.over ((Y.basicOpen_le b).trans c.over)
        c.finiteModel.presentation (c.principalPresentation f b) x := by
  exact (c.principalAwayTargetEquiv_restriction f b x).trans
    (c.principalRestriction_eq_transition f b x)

/-- For a further affine restriction inside a principal open, the factor through target
localization is the original fixed transition from the principal presentation. In particular,
the factor is specified independently of any relative dualizing sheaf. -/
theorem Chart.principalAwayTargetEquiv_transition_comp {O : Y.Opens}
    (c : Chart f O) (b : Γ(Y, c.source))
    (U' : X.affineOpens) (hU : U' ≤ c.base)
    (V' : Y.affineOpens) (hb : V' ≤ Y.affineBasicOpen b)
    (hover : V' ≤ f ⁻¹ᵁ U')
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hover))
    (x : c.model f) :
    affineTransition f c.base U' hU (Y.affineBasicOpen b) V' hb
      ((Y.basicOpen_le b).trans c.over) hover (c.principalPresentation f b) Q
      (c.principalAwayTargetEquiv f b
        (c.finiteModel.presentation.awayTargetRestriction
          (IsLocallyNoetherian.component_noetherian c.base)
          (IsLocallyNoetherian.component_noetherian c.source)
          (affineQuasiFinite f c.base c.source c.over) b x)) =
      affineTransition f c.base U' hU c.source V'
        (hb.trans (Y.basicOpen_le b)) c.over hover c.finiteModel.presentation Q x := by
  rw [Chart.principalAwayTargetEquiv_restriction,
    Chart.principalRestriction_eq_transition]
  exact affineTransition_comp f c.base c.base U' le_rfl hU
    c.source (Y.affineBasicOpen b) V' (Y.basicOpen_le b) hb
    c.over ((Y.basicOpen_le b).trans c.over) hover
    c.finiteModel.presentation (c.principalPresentation f b) Q x

/-- The same square for an arbitrary finite presentation and an arbitrary presentation
on the principal open, with the specified `smallModel` comparison on the source. -/
theorem principalAwayTargetEquiv_smallModel_transition
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (b : Γ(Y, V))
    (Q : Algebra.RelativeDualizingModule.Presentation
      (f.appLE U (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans hVU)))
    (x : P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) :
    let c : Chart f V.1 := ⟨U, V, hVU, le_rfl, P.smallModel⟩
    ((c.principalPresentation f b).canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
      (affineQuasiFinite f U (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans hVU))).hom
      (c.principalAwayTargetEquiv f b
        (P.smallModel.presentation.awayTargetRestriction
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) b
          ((P.canonicalIso P.smallModel.presentation
            (IsLocallyNoetherian.component_noetherian U)
            (IsLocallyNoetherian.component_noetherian V)
            (affineQuasiFinite f U V hVU)).hom x))) =
      affineTransition f U U le_rfl V (Y.affineBasicOpen b) (Y.basicOpen_le b)
        hVU ((Y.basicOpen_le b).trans hVU) P Q x := by
  dsimp only
  rw [Chart.principalAwayTargetEquiv_restriction, Chart.principalRestriction_eq_transition]
  dsimp only [affineTransition]
  rw [Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_source,
    Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_target]

/-- The target localization ring map is the actual principal section-ring map under
the canonical ring isomorphism. -/
theorem Chart.principalLocalizationSquare {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    CommRingCat.ofHom ((algebraMap Γ(Y, c.source) (Localization.Away b)).comp
        (f.appLE c.base c.source c.over).hom) ≫
        (c.principalRingEquiv f b).toCommRingCatIso.hom =
      (𝟙 Γ(X, c.base)) ≫
        f.appLE c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over) := by
  have hb : CommRingCat.ofHom (algebraMap Γ(Y, c.source) (Localization.Away b)) ≫
      (c.principalRingEquiv f b).toCommRingCatIso.hom =
      Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op := by
    ext r
    exact c.principalRingEquiv_algebraMap f b r
  change (f.appLE c.base c.source c.over ≫
    CommRingCat.ofHom (algebraMap Γ(Y, c.source) (Localization.Away b))) ≫ _ = _
  rw [Category.assoc, hb, Category.id_comp]
  exact c.principalSquare f b

/-- The original restriction along the canonical target localization isomorphism,
including the specified equality transport of the standard target module. -/
noncomputable def Chart.principalAwayTargetRestrictionLinear {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    c.finiteModel.presentation.awayTargetModuleRestricted
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b →ₗ[Γ(Y, c.source)]
        c.principalModuleRestricted f b := by
  letI := IsLocallyNoetherian.component_noetherian c.source
  have ha : IsOpenImmersion (Spec.map (𝟙 Γ(X, c.base))) := by
    rw [Spec.map_id]
    infer_instance
  let F := (c.finiteModel.presentation.awayTarget b).restriction
    (𝟙 Γ(X, c.base)) (c.principalRingEquiv f b).toCommRingCatIso.hom
    (c.principalLocalizationSquare f b) (c.principalPresentation f b)
    ha inferInstance
    (IsLocallyNoetherian.component_noetherian c.base) inferInstance
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (c.finiteModel.presentation.awayTarget_quasiFinite
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over))
  let t := (eqToHom (c.finiteModel.presentation.awayTargetModule_eq
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (affineQuasiFinite f c.base c.source c.over) b).symm).hom
  refine
    { toFun := fun z ↦ F (t z)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := ?_ }
  intro r z
  change F (t (algebraMap Γ(Y, c.source) (Localization.Away b) r • z)) =
    (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom r • F (t z)
  rw [map_smul, F.map_smulₛₗ]
  change c.principalRingEquiv f b
    (algebraMap Γ(Y, c.source) (Localization.Away b) r) • F (t z) = _
  rw [Chart.principalRingEquiv_algebraMap]

/-- On numerators the original restriction through the localization ring is exactly
the restriction on the actual chart; this uses the algebraic target identification. -/
theorem Chart.principalAwayTargetRestrictionLinear_restriction {O : Y.Opens}
    (c : Chart f O) (b : Γ(Y, c.source)) (x : c.model f) :
    c.principalAwayTargetRestrictionLinear f b
      (c.finiteModel.presentation.awayTargetRestriction
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) b x) =
      c.principalRestriction f b x := by
  letI := IsLocallyNoetherian.component_noetherian c.source
  let P := c.finiteModel.presentation
  let j := CommRingCat.ofHom (algebraMap Γ(Y, c.source) (Localization.Away b))
  let e := (c.principalRingEquiv f b).toCommRingCatIso.hom
  have ha : IsOpenImmersion (Spec.map (𝟙 Γ(X, c.base))) := by
    rw [Spec.map_id]
    infer_instance
  have he : j ≫ e =
      Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op := by
    ext r
    exact c.principalRingEquiv_algebraMap f b r
  have cancel {M N : ModuleCat (Localization.Away b)} (h : M = N) (z : M) :
      (eqToHom h.symm).hom ((eqToHom h).hom z) = z := by
    subst N
    rfl
  change (P.awayTarget b).restriction (𝟙 _) e (c.principalLocalizationSquare f b)
    (c.principalPresentation f b) _ _ _ _ _ _ _ _
    ((eqToHom (P.awayTargetModule_eq _ _ _ b).symm).hom
      (P.awayTargetRestriction _ _ _ b x)) = _
  rw [← P.restriction_awayTarget ha, cancel]
  have comm : f.appLE c.base c.source c.over ≫ (j ≫ e) =
      ((𝟙 Γ(X, c.base)) ≫ 𝟙 _) ≫
        f.appLE c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over) := by
    rw [he]
    simpa only [Category.id_comp] using c.principalSquare f b
  have hc := P.restriction_comp (𝟙 _) j (𝟙 _) e (by ext r; rfl)
    (c.principalLocalizationSquare f b) comm ha inferInstance ha inferInstance
    (by simpa only [Category.id_comp] using ha)
    (by
      rw [he]
      exact affineRestriction_isOpenImmersion c.source
        (Y.affineBasicOpen b) (Y.basicOpen_le b))
    (P.awayTarget b) (c.principalPresentation f b)
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian c.base) inferInstance
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (P.awayTarget_quasiFinite (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over)) x
  apply hc.trans
  have hcongr := P.restriction_congr (c.principalPresentation f b) _ (𝟙 _) _ _
    (Category.id_comp _) he comm (by simpa using c.principalSquare f b)
    (by simpa only [Category.id_comp] using ha)
    (by
      rw [he]
      exact affineRestriction_isOpenImmersion c.source
        (Y.affineBasicOpen b) (Y.basicOpen_le b))
    ha (affineRestriction_isOpenImmersion c.source
      (Y.affineBasicOpen b) (Y.basicOpen_le b))
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over)) x
  apply hcongr.trans
  exact P.restriction_targetRestrict _ (c.principalSquare f b)
    (affineRestriction_isOpenImmersion c.source (Y.affineBasicOpen b) (Y.basicOpen_le b))
    ha (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over)) x

/-- The previously constructed localization comparison on the entire module is the
original restriction along the canonical principal section-ring isomorphism. -/
theorem Chart.principalAwayTargetRestrictionLinear_eq {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    c.principalAwayTargetRestrictionLinear f b =
      (c.principalAwayTargetEquiv f b).toLinearMap := by
  letI := c.finiteModel.presentation.awayTargetRestrictionLinear_isLocalizedModule
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (affineQuasiFinite f c.base c.source c.over) b
  apply IsLocalizedModule.ext (.powers b)
    (c.finiteModel.presentation.awayTargetRestrictionLinear
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) b).hom
    (restrictedAffineModule_map_units c.source (Y.affineBasicOpen b)
      (Y.basicOpen_le b) _ b
      (affineRestriction_isUnit_of_le_basicOpen c.source (Y.affineBasicOpen b)
        (Y.basicOpen_le b) b le_rfl))
  ext x
  exact (c.principalAwayTargetRestrictionLinear_restriction f b x).trans
    (c.principalAwayTargetEquiv_restriction f b x).symm

/-- The prescribed presentation on the simultaneous principal opens of base and source. -/
def Chart.basePrincipalPresentation {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    Algebra.RelativeDualizingModule.Presentation
      (f.appLE (X.affineBasicOpen a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (affineBasicOpen_le_preimage f c.base c.source c.over a)) :=
  c.finiteModel.presentation.restrict
    (X.presheaf.map (homOfLE (X := X.Opens) (X.basicOpen_le a)).op)
    (Y.presheaf.map (homOfLE (X := Y.Opens)
      (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a))).op)
    (affineRestriction_comm f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
      c.source (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
      (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)) c.over
      (affineBasicOpen_le_preimage f c.base c.source c.over a))
    (affineRestriction_isOpenImmersion c.base (X.affineBasicOpen a) (X.basicOpen_le a))
    (affineRestriction_isOpenImmersion c.source
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
      (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)))

/-- The module on the actual simultaneous principal-open pair. -/
abbrev Chart.basePrincipalModel {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    ModuleCat Γ(Y, Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) :=
  (c.basePrincipalPresentation f a).module
    (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
    (IsLocallyNoetherian.component_noetherian
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
    (affineQuasiFinite f (X.affineBasicOpen a)
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
      (affineBasicOpen_le_preimage f c.base c.source c.over a))

/-- The simultaneous principal-open module viewed over the original source ring. -/
abbrev Chart.basePrincipalModelRestricted {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) : ModuleCat Γ(Y, c.source) :=
  restrictedAffineModule c.source
    (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
    (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a))
    (c.basePrincipalModel f a)

/-- Transport simultaneous localization by the canonical isomorphisms of the actual
principal-open section rings. Both directions are the original restriction maps. -/
noncomputable def Chart.basePrincipalAwayEquiv {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    c.finiteModel.presentation.awayModuleRestricted
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) a ≃ₗ[Γ(Y, c.source)]
        c.basePrincipalModelRestricted f a := by
  letI := IsLocallyNoetherian.component_noetherian c.base
  letI := IsLocallyNoetherian.component_noetherian c.source
  let e := (c.finiteModel.presentation.away
    (IsLocallyNoetherian.component_noetherian c.base) a).restrictionRingEquiv
    (c.basePrincipalPresentation f a)
    (affineBasicOpenRingEquiv c.base a)
    (affineBasicOpenRingEquiv c.source ((f.appLE c.base c.source c.over).hom a))
    (affineBasicOpenRingEquiv_square f c.base c.source c.over a)
    inferInstance inferInstance
    (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
    (IsLocallyNoetherian.component_noetherian
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
    (c.finiteModel.presentation.away_quasiFinite
      (IsLocallyNoetherian.component_noetherian c.base)
      (affineQuasiFinite f c.base c.source c.over) a)
    (affineQuasiFinite f (X.affineBasicOpen a)
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
      (affineBasicOpen_le_preimage f c.base c.source c.over a))
  exact restrictScalarsRingEquiv
    (CommRingCat.ofHom (algebraMap Γ(Y, c.source)
      (Localization.Away ((f.appLE c.base c.source c.over).hom a))))
    (Y.presheaf.map (homOfLE (X := Y.Opens)
      (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a))).op)
    (affineBasicOpenRingEquiv c.source ((f.appLE c.base c.source c.over).hom a))
    (affineBasicOpenRingEquiv_algebraMap c.source
      ((f.appLE c.base c.source c.over).hom a)) _ _ e

/-- The specified simultaneous principal-open transition is localization followed by
restriction along the canonical isomorphisms of section rings. -/
theorem Chart.basePrincipalAwayEquiv_transition {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) (x : c.model f) :
    c.basePrincipalAwayEquiv f a
      (c.finiteModel.presentation.awayRestriction
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) a x) =
      affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
        c.source (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)) c.over
        (affineBasicOpen_le_preimage f c.base c.source c.over a)
        c.finiteModel.presentation (c.basePrincipalPresentation f a) x := by
  letI := IsLocallyNoetherian.component_noetherian c.base
  letI := IsLocallyNoetherian.component_noetherian c.source
  let P := c.finiteModel.presentation
  let phi := f.appLE c.base c.source c.over
  let ja := CommRingCat.ofHom (algebraMap Γ(X, c.base) (Localization.Away a))
  let jb := CommRingCat.ofHom
    (algebraMap Γ(Y, c.source) (Localization.Away (phi.hom a)))
  let ea := (affineBasicOpenRingEquiv c.base a).toCommRingCatIso.hom
  let eb := (affineBasicOpenRingEquiv c.source (phi.hom a)).toCommRingCatIso.hom
  let psi := f.appLE (X.affineBasicOpen a) (Y.affineBasicOpen (phi.hom a))
    (affineBasicOpen_le_preimage f c.base c.source c.over a)
  have comm : phi ≫ (jb ≫ eb) = (ja ≫ ea) ≫ psi := by
    rw [← Category.assoc, Algebra.RelativeDualizingModule.Presentation.away_square,
      Category.assoc, affineBasicOpenRingEquiv_square, ← Category.assoc]
  have hea : ja ≫ ea =
      X.presheaf.map (homOfLE (X := X.Opens) (X.basicOpen_le a)).op := by
    ext r
    exact affineBasicOpenRingEquiv_algebraMap c.base a r
  have heb : jb ≫ eb = Y.presheaf.map
      (homOfLE (X := Y.Opens) (Y.basicOpen_le (phi.hom a))).op := by
    ext r
    exact affineBasicOpenRingEquiv_algebraMap c.source (phi.hom a) r
  change (P.away (IsLocallyNoetherian.component_noetherian c.base) a).restriction ea eb
    (affineBasicOpenRingEquiv_square f c.base c.source c.over a)
    (c.basePrincipalPresentation f a) inferInstance inferInstance inferInstance inferInstance
    (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen (phi.hom a)))
    (P.away_quasiFinite (IsLocallyNoetherian.component_noetherian c.base)
      (affineQuasiFinite f c.base c.source c.over) a)
    (affineQuasiFinite f (X.affineBasicOpen a) (Y.affineBasicOpen (phi.hom a))
      (affineBasicOpen_le_preimage f c.base c.source c.over a))
    (P.awayRestriction (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian c.source)
      (affineQuasiFinite f c.base c.source c.over) a x) = _
  rw [← P.restriction_away]
  have hc := P.restriction_comp ja jb ea eb
    (Algebra.RelativeDualizingModule.Presentation.away_square phi a)
    (affineBasicOpenRingEquiv_square f c.base c.source c.over a) comm
    inferInstance inferInstance inferInstance inferInstance
    (by
      rw [hea]
      exact affineRestriction_isOpenImmersion c.base (X.affineBasicOpen a) (X.basicOpen_le a))
    (by
      rw [heb]
      exact affineRestriction_isOpenImmersion c.source
        (Y.affineBasicOpen (phi.hom a)) (Y.basicOpen_le (phi.hom a)))
    (P.away (IsLocallyNoetherian.component_noetherian c.base) a)
    (c.basePrincipalPresentation f a)
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    inferInstance inferInstance
    (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen (phi.hom a)))
    (affineQuasiFinite f c.base c.source c.over)
    (P.away_quasiFinite (IsLocallyNoetherian.component_noetherian c.base)
      (affineQuasiFinite f c.base c.source c.over) a)
    (affineQuasiFinite f (X.affineBasicOpen a) (Y.affineBasicOpen (phi.hom a))
      (affineBasicOpen_le_preimage f c.base c.source c.over a)) x
  apply hc.trans
  exact P.restriction_congr (c.basePrincipalPresentation f a) _ _ _ _ hea heb comm
    (affineRestriction_comm f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
      c.source (Y.affineBasicOpen (phi.hom a)) (Y.basicOpen_le (phi.hom a)) c.over
      (affineBasicOpen_le_preimage f c.base c.source c.over a))
    (by
      rw [hea]
      exact affineRestriction_isOpenImmersion c.base (X.affineBasicOpen a) (X.basicOpen_le a))
    (by
      rw [heb]
      exact affineRestriction_isOpenImmersion c.source
        (Y.affineBasicOpen (phi.hom a)) (Y.basicOpen_le (phi.hom a)))
    (affineRestriction_isOpenImmersion c.base (X.affineBasicOpen a) (X.basicOpen_le a))
    (affineRestriction_isOpenImmersion c.source
      (Y.affineBasicOpen (phi.hom a)) (Y.basicOpen_le (phi.hom a)))
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen (phi.hom a)))
    (affineQuasiFinite f c.base c.source c.over)
    (affineQuasiFinite f (X.affineBasicOpen a) (Y.affineBasicOpen (phi.hom a))
      (affineBasicOpen_le_preimage f c.base c.source c.over a)) x

/-- A further affine restriction factors through the original transition on the actual
simultaneous principal-open chart, under the prescribed localization identification. -/
theorem Chart.basePrincipalAwayEquiv_transition_comp {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base))
    (U' : X.affineOpens) (ha : U' ≤ X.affineBasicOpen a)
    (V' : Y.affineOpens)
    (hb : V' ≤ Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
    (hover : V' ≤ f ⁻¹ᵁ U')
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hover))
    (x : c.model f) :
    affineTransition f (X.affineBasicOpen a) U' ha
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) V' hb
      (affineBasicOpen_le_preimage f c.base c.source c.over a) hover
      (c.basePrincipalPresentation f a) Q
      (c.basePrincipalAwayEquiv f a
        (c.finiteModel.presentation.awayRestriction
          (IsLocallyNoetherian.component_noetherian c.base)
          (IsLocallyNoetherian.component_noetherian c.source)
          (affineQuasiFinite f c.base c.source c.over) a x)) =
      affineTransition f c.base U' (ha.trans (X.basicOpen_le a)) c.source V'
        (hb.trans (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)))
        c.over hover c.finiteModel.presentation Q x := by
  rw [Chart.basePrincipalAwayEquiv_transition]
  exact affineTransition_comp f c.base (X.affineBasicOpen a) U'
    (X.basicOpen_le a) ha c.source
    (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) V'
    (Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)) hb
    c.over (affineBasicOpen_le_preimage f c.base c.source c.over a) hover
    c.finiteModel.presentation (c.basePrincipalPresentation f a) Q x

set_option backward.isDefEq.respectTransparency false in
/-- The fixed transition which changes the base principal open and keeps the actual
source principal open fixed, as a linear map over its section ring. -/
def Chart.principalBaseTransition {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    (c.principalPresentation f ((f.appLE c.base c.source c.over).hom a)).module
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
        (affineQuasiFinite f c.base
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
          ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)) ⟶
      c.basePrincipalModel f a := by
  let b := (f.appLE c.base c.source c.over).hom a
  let R : ModuleCat Γ(Y, Y.affineBasicOpen b) := (c.principalPresentation f b).module
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over))
  let N := c.basePrincipalModel f a
  let F := affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
    (Y.affineBasicOpen b) (Y.affineBasicOpen b) le_rfl
    ((Y.basicOpen_le b).trans c.over)
    (affineBasicOpen_le_preimage f c.base c.source c.over a)
    (c.principalPresentation f b) (c.basePrincipalPresentation f a)
  exact @ModuleCat.ofHom Γ(Y, Y.affineBasicOpen b) _ R N
    R.isAddCommGroup R.isModule N.isAddCommGroup N.isModule
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun r x ↦ by
        simpa only [show (homOfLE (X := Y.Opens)
          (le_refl (Y.affineBasicOpen b).1)).op = 𝟙 _ from rfl,
          Y.presheaf.map_id, CommRingCat.hom_id, RingHom.id_apply]
          using F.map_smulₛₗ r x }

/-- The linear view evaluates to the original fixed affine transition. -/
@[simp] theorem Chart.principalBaseTransition_apply {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base))
    (x : c.principalModuleRestricted f ((f.appLE c.base c.source c.over).hom a)) :
    c.principalBaseTransition f a x =
      affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) le_rfl
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)
        (affineBasicOpen_le_preimage f c.base c.source c.over a)
        (c.principalPresentation f ((f.appLE c.base c.source c.over).hom a))
        (c.basePrincipalPresentation f a) x := rfl

/-- The algebraic principal base-change isomorphism transported to the actual
principal-open models, viewed over the original source ring. -/
noncomputable def Chart.principalBaseChangeEquiv {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    c.principalModuleRestricted f ((f.appLE c.base c.source c.over).hom a) ≃ₗ[Γ(Y, c.source)]
      c.basePrincipalModelRestricted f a :=
  ((c.principalAwayTargetEquiv f ((f.appLE c.base c.source c.over).hom a)).symm.trans
    ((ModuleCat.restrictScalars (algebraMap Γ(Y, c.source)
      (Localization.Away ((f.appLE c.base c.source c.over).hom a)))).mapIso
      (c.finiteModel.presentation.awayBaseChangeIso
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian c.source)
        (affineQuasiFinite f c.base c.source c.over) a)).toLinearEquiv).trans
    (c.basePrincipalAwayEquiv f a)

/-- The transported comparison is linear over the actual principal-open section ring.
The inverse is the composite of the specified inverse localization comparisons. -/
noncomputable def Chart.principalBaseChangeIso {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    (c.principalPresentation f ((f.appLE c.base c.source c.over).hom a)).module
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
        (affineQuasiFinite f c.base
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
          ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)) ≅
      c.basePrincipalModel f a := by
  let b := (f.appLE c.base c.source c.over).hom a
  letI : Algebra Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  letI : IsLocalization.Away b Γ(Y, Y.affineBasicOpen b) :=
    c.source.property.isLocalization_basicOpen b
  let M := c.principalModuleRestricted f b
  let N := c.basePrincipalModelRestricted f a
  letI : Module Γ(Y, Y.affineBasicOpen b) M := inferInstanceAs
    (Module Γ(Y, Y.affineBasicOpen b)
      ((c.principalPresentation f b).module
        (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
        (affineQuasiFinite f c.base (Y.affineBasicOpen b)
          ((Y.basicOpen_le b).trans c.over))))
  letI : Module Γ(Y, Y.affineBasicOpen b) N :=
    inferInstanceAs (Module Γ(Y, Y.affineBasicOpen b) (c.basePrincipalModel f a))
  letI : IsScalarTower Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) M :=
    IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) N :=
    IsScalarTower.of_compHom _ _ _
  let e := c.principalBaseChangeEquiv f a
  exact (show M ≃ₗ[Γ(Y, Y.affineBasicOpen b)] N from
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' :=
        (e.toLinearMap.extendScalarsOfIsLocalization (.powers b)
          Γ(Y, Y.affineBasicOpen b)).map_smul }).toModuleIso

/-- The original fixed-base-principal transition is the hom of the transported
algebraic base-change isomorphism. No sheaf or assumed commutative square is an input. -/
theorem Chart.principalBaseTransition_eq {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) :
    c.principalBaseTransition f a = (c.principalBaseChangeIso f a).hom := by
  let b := (f.appLE c.base c.source c.over).hom a
  letI : Algebra Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) :=
    Scheme.algebra_section_section_basicOpen b
  let M : ModuleCat Γ(Y, Y.affineBasicOpen b) := (c.principalPresentation f b).module
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian (Y.affineBasicOpen b))
    (affineQuasiFinite f c.base (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans c.over))
  letI : Module Γ(Y, c.source) M :=
    Module.compHom M
      (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom
  letI : Module Γ(Y, c.source) (c.basePrincipalModel f a) :=
    Module.compHom (c.basePrincipalModel f a)
      (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom
  letI : IsScalarTower Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b) M :=
    IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower Γ(Y, c.source) Γ(Y, Y.affineBasicOpen b)
      (c.basePrincipalModel f a) := IsScalarTower.of_compHom _ _ _
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective Γ(Y, c.source)
  letI := c.principalRestriction_isLocalized f b
  apply IsLocalizedModule.ext (.powers b) (c.principalRestrictionLinear f b)
    (restrictedAffineModule_map_units c.source (Y.affineBasicOpen b)
      (Y.basicOpen_le b) (c.basePrincipalModel f a) b
      (affineRestriction_isUnit_of_le_basicOpen c.source (Y.affineBasicOpen b)
        (Y.basicOpen_le b) b le_rfl))
  ext x
  change c.principalBaseTransition f a (c.principalRestriction f b x) =
    c.principalBaseChangeEquiv f a (c.principalRestriction f b x)
  rw [← c.principalAwayTargetEquiv_restriction f b x]
  change c.principalBaseTransition f a
      (c.principalAwayTargetEquiv f b
        (c.finiteModel.presentation.awayTargetRestriction _ _ _ b x)) =
    c.basePrincipalAwayEquiv f a
      ((c.finiteModel.presentation.awayBaseChangeIso _ _ _ a).hom
        ((c.principalAwayTargetEquiv f b).symm
          (c.principalAwayTargetEquiv f b
            (c.finiteModel.presentation.awayTargetRestriction _ _ _ b x))))
  rw [LinearEquiv.symm_apply_apply,
    ← Algebra.RelativeDualizingModule.Presentation.awayBaseRestriction_eq,
    Algebra.RelativeDualizingModule.Presentation.awayBaseRestriction_numerator,
    Chart.basePrincipalAwayEquiv_transition,
    Chart.principalAwayTargetEquiv_restriction, Chart.principalRestriction_eq_transition]
  exact affineTransition_comp f c.base c.base (X.affineBasicOpen a) le_rfl
    (X.basicOpen_le a) c.source (Y.affineBasicOpen b) (Y.affineBasicOpen b)
    (Y.basicOpen_le b) le_rfl c.over ((Y.basicOpen_le b).trans c.over)
    (affineBasicOpen_le_preimage f c.base c.source c.over a)
    c.finiteModel.presentation (c.principalPresentation f b) (c.basePrincipalPresentation f a) x

/-- The fixed transition on the actual base principal open is invertible. -/
theorem Chart.principalBaseTransition_isIso {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base)) : IsIso (c.principalBaseTransition f a) := by
  rw [Chart.principalBaseTransition_eq]
  infer_instance

/-- The same isomorphism for arbitrary presentations of the two actual principal-open
pairs, using canonical presentation comparisons at its ends. -/
noncomputable def Chart.principalBaseChangeIsoWith {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base))
    (R : Algebra.RelativeDualizingModule.Presentation
      (f.appLE c.base (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)))
    (Q : Algebra.RelativeDualizingModule.Presentation
      (f.appLE (X.affineBasicOpen a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (affineBasicOpen_le_preimage f c.base c.source c.over a))) :
    R.module (IsLocallyNoetherian.component_noetherian c.base)
        (IsLocallyNoetherian.component_noetherian
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
        (affineQuasiFinite f c.base
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
          ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)) ≅
      Q.module (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
        (IsLocallyNoetherian.component_noetherian
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
        (affineQuasiFinite f (X.affineBasicOpen a)
          (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
          (affineBasicOpen_le_preimage f c.base c.source c.over a)) :=
  R.canonicalIso (c.principalPresentation f ((f.appLE c.base c.source c.over).hom a))
      (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
      (affineQuasiFinite f c.base
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)) ≪≫
    c.principalBaseChangeIso f a ≪≫
    (c.basePrincipalPresentation f a).canonicalIso Q
      (IsLocallyNoetherian.component_noetherian (X.affineBasicOpen a))
      (IsLocallyNoetherian.component_noetherian
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
      (affineQuasiFinite f (X.affineBasicOpen a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (affineBasicOpen_le_preimage f c.base c.source c.over a))

/-- Canonical comparison naturality identifies the fixed transition for any two
presentations with the hom of the specified principal base-change isomorphism. -/
theorem Chart.principalBaseChangeIsoWith_transition {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base))
    (R : Algebra.RelativeDualizingModule.Presentation
      (f.appLE c.base (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)))
    (Q : Algebra.RelativeDualizingModule.Presentation
      (f.appLE (X.affineBasicOpen a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (affineBasicOpen_le_preimage f c.base c.source c.over a)))
    (x : R.module (IsLocallyNoetherian.component_noetherian c.base)
      (IsLocallyNoetherian.component_noetherian
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)))
      (affineQuasiFinite f c.base
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over))) :
    (c.principalBaseChangeIsoWith f a R Q).hom x =
      affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) le_rfl
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)
        (affineBasicOpen_le_preimage f c.base c.source c.over a) R Q x := by
  simp only [Chart.principalBaseChangeIsoWith, Iso.trans_hom, ModuleCat.comp_apply]
  rw [← Chart.principalBaseTransition_eq, Chart.principalBaseTransition_apply]
  dsimp only [affineTransition]
  rw [Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_source,
    Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_target]

/-- In particular the fixed base-principal transition is bijective for arbitrary
finite/open presentations on the two actual affine pairs. -/
theorem Chart.principalBaseTransition_bijective {O : Y.Opens} (c : Chart f O)
    (a : Γ(X, c.base))
    (R : Algebra.RelativeDualizingModule.Presentation
      (f.appLE c.base (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)))
    (Q : Algebra.RelativeDualizingModule.Presentation
      (f.appLE (X.affineBasicOpen a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (affineBasicOpen_le_preimage f c.base c.source c.over a))) :
    Function.Bijective
      (affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
        (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) le_rfl
        ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)
        (affineBasicOpen_le_preimage f c.base c.source c.over a) R Q) := by
  have he : (affineTransition f c.base (X.affineBasicOpen a) (X.basicOpen_le a)
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
      (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) le_rfl
      ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)
      (affineBasicOpen_le_preimage f c.base c.source c.over a) R Q : _ → _) =
      (c.principalBaseChangeIsoWith f a R Q).hom := by
    funext x
    exact (c.principalBaseChangeIsoWith_transition f a R Q x).symm
  change Function.Bijective (affineTransition f c.base (X.affineBasicOpen a)
    (X.basicOpen_le a)
    (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a))
    (Y.affineBasicOpen ((f.appLE c.base c.source c.over).hom a)) le_rfl
    ((Y.basicOpen_le ((f.appLE c.base c.source c.over).hom a)).trans c.over)
    (affineBasicOpen_le_preimage f c.base c.source c.over a) R Q : _ → _)
  rw [he]
  exact (c.principalBaseChangeIsoWith f a R Q).toLinearEquiv.bijective

/-- Principal coordinate restriction agrees with evaluation of the same compatible family. -/
theorem principalRestriction_chartValue {O : Y.Opens} (s : compatibleFamilies f O)
    (c : Chart f O) (b : Γ(Y, c.source)) :
    c.principalRestriction f b (s.1 c) =
      chartValue f s c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over)
        ((Y.basicOpen_le b).trans c.within) (c.principalPresentation f b) := by
  rw [Chart.principalRestriction_eq_transition, ← chartValue_atChart f s c]
  exact chartValue_naturality f s c.base c.base le_rfl c.source (Y.affineBasicOpen b)
    (Y.basicOpen_le b) c.over ((Y.basicOpen_le b).trans c.over)
    c.within ((Y.basicOpen_le b).trans c.within)
    c.finiteModel.presentation (c.principalPresentation f b)

/-- A chart value is determined on any family of principal opens covering its source. -/
theorem Chart.model_ext_of_principal {O : Y.Opens} (c : Chart f O)
    (S : Set Γ(Y, c.source)) (hS : Ideal.span S = ⊤) (x y : c.model f)
    (h : ∀ b : S, c.principalRestriction f b.1 x = c.principalRestriction f b.1 y) :
    x = y := by
  letI (b : S) : IsLocalizedModule.Away b.1 (c.principalRestrictionLinear f b.1) :=
    c.principalRestriction_isLocalized f b.1
  exact Module.eq_of_isLocalized_span S hS
    (fun b ↦ c.principalModuleRestricted f b.1)
    (fun b ↦ c.principalRestrictionLinear f b.1) x y h

/-- Transition between principal coordinates, linear over the original chart ring. -/
def Chart.principalTransition {O : Y.Opens} (c : Chart f O)
    (a b : Γ(Y, c.source)) (h : Y.basicOpen b ≤ Y.basicOpen a) :
    c.principalModuleRestricted f a →ₗ[Γ(Y, c.source)] c.principalModuleRestricted f b where
  toFun := affineTransition f c.base c.base le_rfl (Y.affineBasicOpen a)
    (Y.affineBasicOpen b) h ((Y.basicOpen_le a).trans c.over)
    ((Y.basicOpen_le b).trans c.over)
    (c.principalPresentation f a) (c.principalPresentation f b)
  map_add' := map_add _
  map_smul' := by
    intro r x
    change affineTransition f c.base c.base le_rfl (Y.affineBasicOpen a)
      (Y.affineBasicOpen b) h _ _ _ _
      ((Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le a)).op).hom r • x) =
        (Y.presheaf.map (homOfLE (X := Y.Opens) (Y.basicOpen_le b)).op).hom r • _
    rw [map_smulₛₗ]
    have hr := congrArg
      (fun q : Γ(Y, c.source) ⟶ Γ(Y, Y.affineBasicOpen b) ↦ q.hom r)
      (Y.presheaf.map_comp (homOfLE (X := Y.Opens) (Y.basicOpen_le a)).op
        (homOfLE (X := Y.Opens) h).op).symm
    exact congrArg (fun z ↦ z • affineTransition f c.base c.base le_rfl
      (Y.affineBasicOpen a) (Y.affineBasicOpen b) h _ _ _ _ x) hr

/-- Every principal transition extends the original coordinate localization map. -/
theorem Chart.principalTransition_restriction {O : Y.Opens} (c : Chart f O)
    (a b : Γ(Y, c.source)) (h : Y.basicOpen b ≤ Y.basicOpen a) :
    (c.principalTransition f a b h).comp (c.principalRestrictionLinear f a) =
      c.principalRestrictionLinear f b := by
  ext x
  change affineTransition f c.base c.base le_rfl (Y.affineBasicOpen a)
    (Y.affineBasicOpen b) h _ _ _ _ (c.principalRestriction f a x) =
      c.principalRestriction f b x
  rw [Chart.principalRestriction_eq_transition, Chart.principalRestriction_eq_transition]
  exact affineTransition_comp f c.base c.base c.base le_rfl le_rfl
    c.source (Y.affineBasicOpen a) (Y.affineBasicOpen b) (Y.basicOpen_le a) h
    c.over ((Y.basicOpen_le a).trans c.over) ((Y.basicOpen_le b).trans c.over)
    c.finiteModel.presentation (c.principalPresentation f a) (c.principalPresentation f b) x

/-- Compatible values on principal refinements glue uniquely in the original chart module. -/
theorem Chart.existsUnique_principalGluing {O : Y.Opens} (c : Chart f O)
    {ι : Type u} (a : ι → Γ(Y, c.source)) (ha : Ideal.span (Set.range a) = ⊤)
    (s : ∀ i, c.principalModuleRestricted f (a i))
    (hs : ∀ i j,
      c.principalTransition f (a i) (a i * a j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_left) (s i) =
        c.principalTransition f (a j) (a i * a j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_right) (s j)) :
    ∃! x : c.model f, ∀ i, c.principalRestriction f (a i) x = s i := by
  letI (i : ι) : IsLocalizedModule.Away (a i) (c.principalRestrictionLinear f (a i)) :=
    c.principalRestriction_isLocalized f (a i)
  letI (i j : ι) : IsLocalizedModule.Away (a i * a j)
      (c.principalRestrictionLinear f (a i * a j)) :=
    c.principalRestriction_isLocalized f (a i * a j)
  exact LocalizedModule.Away.existsUnique_of_isLocalized (c.model f) a ha
    (fun i ↦ c.principalModuleRestricted f (a i))
    (fun i ↦ c.principalRestrictionLinear f (a i))
    (fun i j ↦ c.principalModuleRestricted f (a i * a j))
    (fun i j ↦ c.principalRestrictionLinear f (a i * a j))
    (fun i j ↦ c.principalTransition f (a i) (a i * a j)
      ((Y.basicOpen_mul _ _).trans_le inf_le_left))
    (fun i j ↦ c.principalTransition f (a j) (a i * a j)
      ((Y.basicOpen_mul _ _).trans_le inf_le_right))
    (fun i j ↦ c.principalTransition_restriction f _ _ _)
    (fun i j ↦ c.principalTransition_restriction f _ _ _) s hs

/-- All principal refinements subordinate to an open cover cover each affine chart. -/
theorem Chart.span_subordinate_principals {O : Y.Opens} (c : Chart f O)
    {ι : Type u} (W : ι → Y.Opens) (hcover : O ≤ iSup W) :
    Ideal.span {b : Γ(Y, c.source) | ∃ i, Y.basicOpen b ≤ W i} = ⊤ := by
  apply c.source.property.self_le_iSup_basicOpen_iff.mp
  intro y hy
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover (c.within hy))
  obtain ⟨b, hb, hyb⟩ := c.source.property.exists_basicOpen_le ⟨y, hi⟩ hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, i, hb⟩, hyb⟩

/-- A coordinate glues the given families if it has every prescribed value on every
subordinate principal refinement. This specification makes no choice of refinement. -/
def Chart.IsGluing {O : Y.Opens} (c : Chart f O) {ι : Type u} (W : ι → Y.Opens)
    (s : ∀ i, compatibleFamilies f (W i)) (x : c.model f) : Prop :=
  ∀ i b (hb : Y.basicOpen b ≤ W i), c.principalRestriction f b x =
    chartValue f (s i) c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over) hb (c.principalPresentation f b)

/-- Glue one coordinate on all subordinate principal refinements at once. The overlap
equations come from the supplied families on the intersections of the cover. -/
theorem Chart.existsUnique_coordinateGluing {O : Y.Opens} (c : Chart f O)
    {ι : Type u} (W : ι → Y.Opens) (hcover : O ≤ iSup W)
    (s : ∀ i, compatibleFamilies f (W i))
    (hs : ∀ i j, restrict f (show W i ⊓ W j ≤ W i from inf_le_left) (s i) =
      restrict f (show W i ⊓ W j ≤ W j from inf_le_right) (s j)) :
    ∃! x : c.model f, c.IsGluing f W s x := by
  let I := Σ i, {b : Γ(Y, c.source) // Y.basicOpen b ≤ W i}
  let a : I → Γ(Y, c.source) := fun k ↦ k.2.1
  have hrange : Set.range a = {b : Γ(Y, c.source) | ∃ i, Y.basicOpen b ≤ W i} := by
    ext b
    constructor
    · rintro ⟨⟨i, b, hb⟩, rfl⟩
      exact ⟨i, hb⟩
    · rintro ⟨i, hb⟩
      exact ⟨⟨i, b, hb⟩, rfl⟩
  have ha : Ideal.span (Set.range a) = ⊤ := by
    rw [hrange]
    exact c.span_subordinate_principals f W hcover
  let t (k : I) : c.principalModuleRestricted f (a k) :=
    chartValue f (s k.1) c.base (Y.affineBasicOpen (a k))
      ((Y.basicOpen_le (a k)).trans c.over) k.2.2 (c.principalPresentation f (a k))
  have ht : ∀ i j,
      c.principalTransition f (a i) (a i * a j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_left) (t i) =
        c.principalTransition f (a j) (a i * a j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_right) (t j) := by
    intro i j
    let b := a i * a j
    have hbi : Y.basicOpen b ≤ Y.basicOpen (a i) := (Y.basicOpen_mul _ _).trans_le inf_le_left
    have hbj : Y.basicOpen b ≤ Y.basicOpen (a j) := (Y.basicOpen_mul _ _).trans_le inf_le_right
    have hbW : Y.basicOpen b ≤ W i.1 ⊓ W j.1 := le_inf (hbi.trans i.2.2) (hbj.trans j.2.2)
    change affineTransition f c.base c.base le_rfl (Y.affineBasicOpen (a i))
      (Y.affineBasicOpen b) hbi _ _ _ _
      (chartValue f (s i.1) c.base (Y.affineBasicOpen (a i)) _ i.2.2 _) =
        affineTransition f c.base c.base le_rfl (Y.affineBasicOpen (a j))
          (Y.affineBasicOpen b) hbj _ _ _ _
          (chartValue f (s j.1) c.base (Y.affineBasicOpen (a j)) _ j.2.2 _)
    have hi := chartValue_naturality f (s i.1) c.base c.base le_rfl
      (Y.affineBasicOpen (a i)) (Y.affineBasicOpen b) hbi
      ((Y.basicOpen_le (a i)).trans c.over) ((Y.basicOpen_le b).trans c.over)
      i.2.2 (hbi.trans i.2.2) (c.principalPresentation f (a i)) (c.principalPresentation f b)
    have hj := chartValue_naturality f (s j.1) c.base c.base le_rfl
      (Y.affineBasicOpen (a j)) (Y.affineBasicOpen b) hbj
      ((Y.basicOpen_le (a j)).trans c.over) ((Y.basicOpen_le b).trans c.over)
      j.2.2 (hbj.trans j.2.2) (c.principalPresentation f (a j)) (c.principalPresentation f b)
    have hv := congrArg
      (fun z ↦ chartValue f z c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over) hbW (c.principalPresentation f b)) (hs i.1 j.1)
    have heq : chartValue f (s i.1) c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over) (hbi.trans i.2.2) (c.principalPresentation f b) =
      chartValue f (s j.1) c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over) (hbj.trans j.2.2) (c.principalPresentation f b) := by
      simpa only [chartValue_restrict] using hv
    exact hi.trans (heq.trans hj.symm)
  obtain ⟨x, hx, huniq⟩ := c.existsUnique_principalGluing f a ha t ht
  refine ⟨x, ?_, ?_⟩
  · intro i b hb
    exact hx ⟨i, b, hb⟩
  · intro y hy
    exact huniq y (fun k ↦ hy k.1 k.2.1 k.2.2)

/-- Glued coordinates are compatible. Compare them on principal opens common to
the two source charts and subordinate to the given cover. -/
theorem Chart.coordinateGluing_compatible {O : Y.Opens} (c d : Chart f O)
    (hU : d.base ≤ c.base) (hV : d.source ≤ c.source)
    {ι : Type u} (W : ι → Y.Opens) (hcover : O ≤ iSup W)
    (s : ∀ i, compatibleFamilies f (W i))
    (x : c.model f) (y : d.model f)
    (hx : c.IsGluing f W s x) (hy : d.IsGluing f W s y) :
    affineTransition f c.base d.base hU c.source d.source hV c.over d.over
      c.finiteModel.presentation d.finiteModel.presentation x = y := by
  let ρ := Y.presheaf.map (homOfLE (X := Y.Opens) hV).op
  let S : Set Γ(Y, d.source) := {b | ∃ (i : ι) (a : Γ(Y, c.source)),
    Y.basicOpen a ≤ W i ∧ Y.basicOpen a ≤ d.source.1 ∧ ρ.hom a = b}
  have hS : Ideal.span S = ⊤ := by
    apply d.source.property.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover (d.within hz))
    obtain ⟨a, ha, hza⟩ := c.source.property.exists_basicOpen_le
      (⟨z, hi, hz⟩ : ↥(W i ⊓ d.source.1)) (hV hz)
    have hb : Y.basicOpen (ρ.hom a) = d.source.1 ⊓ Y.basicOpen a :=
      Y.basicOpen_res a (homOfLE (X := Y.Opens) hV).op
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨ρ.hom a,
      i, a, ha.trans inf_le_left, ha.trans inf_le_right, rfl⟩, ?_⟩
    rw [hb]
    exact ⟨hz, hza⟩
  apply d.model_ext_of_principal f S hS
  rintro ⟨b, i, a, haW, haD, rfl⟩
  let b := ρ.hom a
  let A := Y.affineBasicOpen a
  let B := Y.affineBasicOpen b
  have hBA : B.1 ≤ A.1 := (Y.basicOpen_res a (homOfLE (X := Y.Opens) hV).op).trans_le inf_le_right
  have hbW : B.1 ≤ W i := hBA.trans haW
  calc
    _ = affineTransition f c.base d.base hU c.source B
        ((Y.basicOpen_le b).trans hV) c.over
        ((Y.basicOpen_le b).trans d.over)
        c.finiteModel.presentation (d.principalPresentation f b) x := by
      rw [Chart.principalRestriction_eq_transition]
      exact affineTransition_comp f c.base d.base d.base hU le_rfl
        c.source d.source B hV (Y.basicOpen_le b)
        c.over d.over ((Y.basicOpen_le b).trans d.over)
        c.finiteModel.presentation d.finiteModel.presentation (d.principalPresentation f b) x
    _ = affineTransition f c.base d.base hU A B hBA
        ((Y.basicOpen_le a).trans c.over) ((Y.basicOpen_le b).trans d.over)
        (c.principalPresentation f a) (d.principalPresentation f b)
        (c.principalRestriction f a x) := by
      rw [Chart.principalRestriction_eq_transition]
      exact (affineTransition_comp f c.base c.base d.base le_rfl hU
        c.source A B (Y.basicOpen_le a) hBA
        c.over ((Y.basicOpen_le a).trans c.over) ((Y.basicOpen_le b).trans d.over)
        c.finiteModel.presentation (c.principalPresentation f a) (d.principalPresentation f b) x).symm
    _ = affineTransition f c.base d.base hU A B hBA
        ((Y.basicOpen_le a).trans c.over) ((Y.basicOpen_le b).trans d.over)
        (c.principalPresentation f a) (d.principalPresentation f b)
        (chartValue f (s i) c.base A ((Y.basicOpen_le a).trans c.over) haW
          (c.principalPresentation f a)) := congrArg _ (hx i a haW)
    _ = chartValue f (s i) d.base B ((Y.basicOpen_le b).trans d.over) hbW
        (d.principalPresentation f b) :=
      chartValue_naturality f (s i) c.base d.base hU A B hBA
        ((Y.basicOpen_le a).trans c.over) ((Y.basicOpen_le b).trans d.over)
        haW hbW (c.principalPresentation f a) (d.principalPresentation f b)
    _ = _ := (hy i b hbW).symm

/-- The original compatible-family presheaf is separated for arbitrary open covers.
Equality is checked in each coordinate on all subordinate principal refinements. -/
theorem compatibleFamilies_ext_of_cover {O : Y.Opens} {ι : Type u}
    (W : ι → Y.Opens) (hW : ∀ i, W i ≤ O) (hcover : O ≤ iSup W)
    (s t : compatibleFamilies f O)
    (h : ∀ i, restrict f (hW i) s = restrict f (hW i) t) : s = t := by
  apply Subtype.ext
  funext c
  apply c.model_ext_of_principal f
    {b : Γ(Y, c.source) | ∃ i, Y.basicOpen b ≤ W i}
    (c.span_subordinate_principals f W hcover)
  rintro ⟨b, i, hb⟩
  rw [principalRestriction_chartValue, principalRestriction_chartValue]
  have hv := congrArg
    (fun z ↦ chartValue f z c.base (Y.affineBasicOpen b)
      ((Y.basicOpen_le b).trans c.over) hb (c.principalPresentation f b)) (h i)
  simpa only [chartValue_restrict] using hv

/-- Gluing is independent of replacing a cover by any covering refinement. -/
theorem compatibleFamilies_gluing_refinement {O : Y.Opens} {ι κ : Type u}
    (W : ι → Y.Opens) (hW : ∀ i, W i ≤ O)
    (T : κ → Y.Opens) (τ : κ → ι) (hT : ∀ j, T j ≤ W (τ j))
    (hcover : O ≤ iSup T) (sf : ∀ i, compatibleFamilies f (W i))
    (s t : compatibleFamilies f O) (hs : ∀ i, restrict f (hW i) s = sf i)
    (ht : ∀ j, restrict f ((hT j).trans (hW (τ j))) t = restrict f (hT j) (sf (τ j))) :
    s = t := by
  apply compatibleFamilies_ext_of_cover f T (fun j ↦ (hT j).trans (hW (τ j))) hcover
  intro j
  calc
    _ = restrict f (hT j) (restrict f (hW (τ j)) s) := (restrict_restrict f _ _ s).symm
    _ = restrict f (hT j) (sf (τ j)) := congrArg (restrict f (hT j)) (hs (τ j))
    _ = _ := (ht j).symm

/-- Compatible families glue uniquely over an arbitrary open cover, using the original
coordinate modules and the original restriction maps. -/
theorem compatibleFamilies_existsUnique_gluing {O : Y.Opens} {ι : Type u}
    (W : ι → Y.Opens) (hW : ∀ i, W i ≤ O) (hcover : O ≤ iSup W)
    (sf : ∀ i, compatibleFamilies f (W i))
    (hs : ∀ i j, restrict f (show W i ⊓ W j ≤ W i from inf_le_left) (sf i) =
      restrict f (show W i ⊓ W j ≤ W j from inf_le_right) (sf j)) :
    ∃! z : compatibleFamilies f O, ∀ i, restrict f (hW i) z = sf i := by
  classical
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun c : Chart f O ↦
    (c.existsUnique_coordinateGluing f W hcover sf hs).exists)
  let z : compatibleFamilies f O := ⟨v, by
    intro c d hU hV
    exact c.coordinateGluing_compatible f d hU hV W hcover sf (v c) (v d) (hv c) (hv d)⟩
  have hz : ∀ i, restrict f (hW i) z = sf i := by
    intro i
    apply Subtype.ext
    funext d
    let c := d.enlarge f (hW i)
    change v c = (sf i).1 d
    apply c.model_ext_of_principal f Set.univ (by simp)
    rintro ⟨b, _⟩
    exact (hv c i b ((Y.basicOpen_le b).trans d.within)).trans
      (principalRestriction_chartValue f (sf i) d b).symm
  refine ⟨z, hz, ?_⟩
  intro t ht
  apply compatibleFamilies_ext_of_cover f W hW hcover t z
  intro i
  exact (ht i).trans (hz i).symm

/-- The explicit ring traces form an actual compatible family on every open.
Only the compatibility proof uses the named localization/presentation obligation. -/
def traceFamilies [Flat f] (O : Y.Opens) : compatibleFamilies f O :=
  ⟨fun c ↦ affineTraceElement f c.base c.source c.over c.finiteModel.presentation,
    fun c d hU hV ↦ affineTraceElement_transition f c.base d.base hU
      c.source d.source hV c.over d.over
      c.finiteModel.presentation d.finiteModel.presentation⟩

/-- Each chart value is the specified inverse/comparison ring trace. -/
@[simp] theorem traceFamilies_apply [Flat f] (O : Y.Opens) (c : Chart f O) :
    (traceFamilies f O).1 c =
      affineTraceElement f c.base c.source c.over c.finiteModel.presentation := rfl

/-- Restriction of the trace family retains precisely the same ring traces. -/
@[simp] theorem restrict_traceFamilies [Flat f] {O O' : Y.Opens} (h : O' ≤ O) :
    restrict f h (traceFamilies f O) = traceFamilies f O' := by
  apply Subtype.ext
  rfl

/-- The standard presheaf consists of compatible local dualizing-module values. -/
def presheaf : _root_.PresheafOfModules.{u} Y.ringCatSheaf.obj where
  obj O := ModuleCat.of Γ(Y, O.unop) (compatibleFamilies f O.unop)
  map {O O'} i := by
    let N := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map i).hom).obj
      (ModuleCat.of Γ(Y, O'.unop) (compatibleFamilies f O'.unop))
    letI : Module Γ(Y, O.unop) N := N.isModule
    exact ModuleCat.ofHom
      (X := ModuleCat.of Γ(Y, O.unop) (compatibleFamilies f O.unop)) (Y := N)
      { toFun := restrict f (leOfHom i.unop)
        map_add' := (restrict f (leOfHom i.unop)).map_add
        map_smul' := restrict_smul f (leOfHom i.unop) }
  map_id O := by
    ext s c
    rfl
  map_comp i j := by
    ext s c
    rfl

/-- Compatible affine values satisfy descent on the open-set site. The affine pairs form a
basis, and the localization comparisons identify their restrictions with module localization. -/
theorem compatibleFamilies_basis_descent :
    TopCat.Presheaf.IsSheaf (presheaf f).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι W sf hs
  exact compatibleFamilies_existsUnique_gluing f W (fun i ↦ le_iSup W i) le_rfl sf hs

theorem isSheaf : TopCat.Presheaf.IsSheaf (presheaf f).presheaf :=
  compatibleFamilies_basis_descent f

/-- The sheaf obtained from the explicit compatible-family presheaf. -/
def module : Y.Modules where
  val := presheaf f
  isSheaf := isSheaf f

/-- The canonical global section, given on every open by its compatible ring traces. -/
def traceSection [Flat f] : (module f).sections :=
  ⟨fun O ↦ traceFamilies f O.unop, by
    intro O O' i
    exact restrict_traceFamilies f (leOfHom i.unop)⟩

/-- The global section has exactly the prescribed ring trace on each chart. -/
@[simp] theorem traceSection_apply [Flat f] (O : Y.Opens) (c : Chart f O) :
    ((traceSection f).1 (Opposite.op O)).1 c =
      affineTraceElement f c.base c.source c.over c.finiteModel.presentation := rfl

noncomputable def evaluationProjection (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj
        (module f) ⟶ P.smallModel.presentation.module
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (affineQuasiFinite f U V hVU) :=
  ModuleCat.ofHom
    (X := (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj
      (module f))
    (Y := P.smallModel.presentation.module
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (affineQuasiFinite f U V hVU))
    { toFun := fun s ↦ s.1 ⟨U, V, hVU, le_rfl, P.smallModel⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ by
        change (Y.presheaf.map (𝟙 (Opposite.op V.1))).hom r •
          s.1 ⟨U, V, hVU, le_rfl, P.smallModel⟩ = _
        rw [Y.presheaf.map_id]
        rfl }


/-- Evaluate at the explicit image model of the supplied presentation, then apply
the fixed presentation comparison. This specifies both the chart and its direction. -/
def evaluation (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj
        (module f) ⟶
      P.module (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) :=
  evaluationProjection f U V hVU P ≫ (P.smallModel.presentation.canonicalIso P
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom

/-- The forward chart is evaluation followed by the canonical image comparison. -/
@[simp] theorem evaluation_apply (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (s : compatibleFamilies f V.1) :
    evaluation f U V hVU P s =
      (P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
        (s.1 ⟨U, V, hVU, le_rfl, P.smallModel⟩) := rfl

/-- When the chosen base chart is the whole target, every component is obtained
by a fixed transition from the chosen chart. This gives evaluation an explicit inverse. -/
theorem compatibleProjection_isIso_of_top (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (hU : U.1 = ⊤) : IsIso (evaluationProjection f U V hVU P) := by
  let c : Chart f V.1 := ⟨U, V, hVU, le_rfl, P.smallModel⟩
  have hbase (d : Chart f V.1) : d.base ≤ U := by
    change d.base.1 ≤ U.1
    rw [hU]
    exact le_top
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t hst
    apply Subtype.ext
    funext d
    have hs := s.2 c d (hbase d) d.within
    have ht := t.2 c d (hbase d) d.within
    change s.1 c = t.1 c at hst
    exact hs.symm.trans ((congrArg
      (affineTransition f U d.base (hbase d) V d.source d.within hVU d.over
        P.smallModel.presentation d.finiteModel.presentation) hst).trans ht)
  · intro x
    let s : compatibleFamilies f V.1 :=
      ⟨fun d ↦ affineTransition f U d.base (hbase d) V d.source d.within
        hVU d.over P.smallModel.presentation d.finiteModel.presentation x, by
        intro d e hB hS
        exact affineTransition_comp f U d.base e.base (hbase d) hB
          V d.source e.source d.within hS hVU d.over e.over
          P.smallModel.presentation d.finiteModel.presentation e.finiteModel.presentation x⟩
    refine ⟨s, ?_⟩
    change affineTransition f U U _ V V _ hVU hVU
      P.smallModel.presentation P.smallModel.presentation x = x
    have identity (a : Γ(X, U) ⟶ Γ(X, U)) (b : Γ(Y, V) ⟶ Γ(Y, V))
        (hc : f.appLE U V hVU ≫ b = a ≫ f.appLE U V hVU)
        (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
        (ea : a = 𝟙 _) (eb : b = 𝟙 _) :
        P.smallModel.presentation.restriction a b hc P.smallModel.presentation ha hb
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V)
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V)
          (affineQuasiFinite f U V hVU) (affineQuasiFinite f U V hVU) x = x := by
      subst a
      subst b
      exact P.smallModel.presentation.restriction_id ha hb
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU) x
    exact identity _ _ (affineRestriction_comm f U U le_rfl V V le_rfl hVU hVU)
      (affineRestriction_isOpenImmersion U U le_rfl)
      (affineRestriction_isOpenImmersion V V le_rfl)
      (X.presheaf.map_id _) (Y.presheaf.map_id _)


/-- Pullbacks of base principal opens contained in a specified open cover the source
of a chart lying over that open. -/
theorem Chart.span_base_principals {O : Y.Opens} (d : Chart f O)
    (U : X.Opens) (hU : d.source.1 ≤ f ⁻¹ᵁ U) :
    Ideal.span (Set.range (fun a : {a : Γ(X, d.base) // X.basicOpen a ≤ U} ↦
      (f.appLE d.base d.source d.over).hom a.1)) = ⊤ := by
  apply d.source.property.self_le_iSup_basicOpen_iff.mp
  intro y hy
  obtain ⟨a, ha, hya⟩ := d.base.property.exists_basicOpen_le
    (⟨f y, hU hy⟩ : ↥U) (d.over hy)
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, ⟨⟨a, ha⟩, rfl⟩⟩, ?_⟩
  rw [Scheme.basicOpen_appLE]
  exact ⟨hy, hya⟩

/-- The prescribed local recovery value, obtained by restricting the evaluation value
to a common base principal open and applying the specified base-change inverse. -/
noncomputable def Chart.evaluationPrincipalValue {O : Y.Opens} (c d : Chart f O)
    (hsource : d.source ≤ c.source) (x : c.model f)
    (a : Γ(X, d.base)) (ha : X.basicOpen a ≤ c.base.1) :
    d.principalModuleRestricted f ((f.appLE d.base d.source d.over).hom a) :=
  (d.principalBaseChangeIsoWith f a
    (d.principalPresentation f ((f.appLE d.base d.source d.over).hom a))
    (d.basePrincipalPresentation f a)).inv
      (affineTransition f c.base (X.affineBasicOpen a) ha c.source
        (Y.affineBasicOpen ((f.appLE d.base d.source d.over).hom a))
        ((Y.basicOpen_le _).trans hsource) c.over
        (affineBasicOpen_le_preimage f d.base d.source d.over a)
        c.finiteModel.presentation (d.basePrincipalPresentation f a) x)

/-- Further restriction of a recovered principal value is the restriction of the
original value whenever the smaller base lies in the common base principal open. -/
theorem Chart.evaluationPrincipalValue_transition {O : Y.Opens} (c d : Chart f O)
    (hsource : d.source ≤ c.source) (x : c.model f)
    (a : Γ(X, d.base)) (ha : X.basicOpen a ≤ c.base.1)
    (E : X.affineOpens) (hE : E ≤ X.affineBasicOpen a)
    (F : Y.affineOpens)
    (hF : F ≤ Y.affineBasicOpen ((f.appLE d.base d.source d.over).hom a))
    (hover : F ≤ f ⁻¹ᵁ E)
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE E F hover)) :
    affineTransition f d.base E (hE.trans (X.basicOpen_le a))
      (Y.affineBasicOpen ((f.appLE d.base d.source d.over).hom a)) F hF
      ((Y.basicOpen_le _).trans d.over) hover
      (d.principalPresentation f ((f.appLE d.base d.source d.over).hom a)) Q
      (c.evaluationPrincipalValue f d hsource x a ha) =
        affineTransition f c.base E (hE.trans ha) c.source F
          ((hF.trans (Y.basicOpen_le _)).trans hsource) c.over hover
          c.finiteModel.presentation Q x := by
  let b := (f.appLE d.base d.source d.over).hom a
  let R := d.principalPresentation f b
  let T := d.basePrincipalPresentation f a
  let e := d.principalBaseChangeIsoWith f a R T
  let z := affineTransition f c.base (X.affineBasicOpen a) ha c.source
    (Y.affineBasicOpen b) ((Y.basicOpen_le b).trans hsource) c.over
    (affineBasicOpen_le_preimage f d.base d.source d.over a)
    c.finiteModel.presentation T x
  have he : affineTransition f d.base (X.affineBasicOpen a) (X.basicOpen_le a)
      (Y.affineBasicOpen b) (Y.affineBasicOpen b) le_rfl
      ((Y.basicOpen_le b).trans d.over)
      (affineBasicOpen_le_preimage f d.base d.source d.over a) R T (e.inv z) = z := by
    rw [← Chart.principalBaseChangeIsoWith_transition]
    exact e.toLinearEquiv.apply_symm_apply z
  change affineTransition f d.base E _ (Y.affineBasicOpen b) F hF
    _ hover R Q (e.inv z) = _
  rw [← affineTransition_comp f d.base (X.affineBasicOpen a) E
    (X.basicOpen_le a) hE (Y.affineBasicOpen b) (Y.affineBasicOpen b) F
    le_rfl hF ((Y.basicOpen_le b).trans d.over)
    (affineBasicOpen_le_preimage f d.base d.source d.over a) hover R T Q (e.inv z), he]
  exact affineTransition_comp f c.base (X.affineBasicOpen a) E ha hE c.source
    (Y.affineBasicOpen b) F ((Y.basicOpen_le b).trans hsource) hF c.over
    (affineBasicOpen_le_preimage f d.base d.source d.over a) hover
    c.finiteModel.presentation T Q x

/-- Recover a unique coordinate on each chart from the evaluation value. The local
values use the specified base-change inverse and glue over the pulled back principal cover. -/
theorem Chart.existsUnique_evaluationPrincipalGluing {O : Y.Opens} (c d : Chart f O)
    (hsource : d.source ≤ c.source) (hbase : d.source ≤ f ⁻¹ᵁ c.base)
    (x : c.model f) :
    ∃! y : d.model f, ∀ (a : Γ(X, d.base)) (ha : X.basicOpen a ≤ c.base.1),
      d.principalRestriction f ((f.appLE d.base d.source d.over).hom a) y =
        c.evaluationPrincipalValue f d hsource x a ha := by
  let A := {a : Γ(X, d.base) // X.basicOpen a ≤ c.base.1}
  let b (a : A) := (f.appLE d.base d.source d.over).hom a.1
  let t (a : A) := c.evaluationPrincipalValue f d hsource x a.1 a.2
  have ht : ∀ i j,
      d.principalTransition f (b i) (b i * b j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_left) (t i) =
        d.principalTransition f (b j) (b i * b j)
          ((Y.basicOpen_mul _ _).trans_le inf_le_right) (t j) := by
    intro i j
    let p := i.1 * j.1
    have hpi : X.basicOpen p ≤ X.basicOpen i.1 :=
      (X.basicOpen_mul _ _).trans_le inf_le_left
    have hpj : X.basicOpen p ≤ X.basicOpen j.1 :=
      (X.basicOpen_mul _ _).trans_le inf_le_right
    let k : A := ⟨p, hpi.trans i.2⟩
    have hmul : b i * b j = b k := (map_mul _ _ _).symm
    have hbi : Y.basicOpen (b k) ≤ Y.basicOpen (b i) := by
      rw [← hmul]
      exact (Y.basicOpen_mul _ _).trans_le inf_le_left
    have hbj : Y.basicOpen (b k) ≤ Y.basicOpen (b j) := by
      rw [← hmul]
      exact (Y.basicOpen_mul _ _).trans_le inf_le_right
    suffices h : ∀ (q : Γ(Y, d.source)) (_ : q = b k)
        (hqi : Y.basicOpen q ≤ Y.basicOpen (b i))
        (hqj : Y.basicOpen q ≤ Y.basicOpen (b j)),
        d.principalTransition f (b i) q hqi (t i) =
          d.principalTransition f (b j) q hqj (t j) by
      exact h _ hmul _ _
    intro q hq hqi hqj
    subst q
    apply (d.principalBaseTransition_bijective f k.1
      (d.principalPresentation f (b k)) (d.basePrincipalPresentation f k.1)).1
    change affineTransition f d.base (X.affineBasicOpen k.1) _
        (Y.affineBasicOpen (b k)) (Y.affineBasicOpen (b k)) le_rfl _ _ _ _
        (affineTransition f d.base d.base le_rfl
          (Y.affineBasicOpen (b i)) (Y.affineBasicOpen (b k)) _ _ _ _ _ (t i)) =
      affineTransition f d.base (X.affineBasicOpen k.1) _
        (Y.affineBasicOpen (b k)) (Y.affineBasicOpen (b k)) le_rfl _ _ _ _
        (affineTransition f d.base d.base le_rfl
          (Y.affineBasicOpen (b j)) (Y.affineBasicOpen (b k)) _ _ _ _ _ (t j))
    rw [affineTransition_comp, affineTransition_comp]
    exact (c.evaluationPrincipalValue_transition f d hsource x i.1 i.2
      (X.affineBasicOpen k.1) hpi (Y.affineBasicOpen (b k)) hbi
      (affineBasicOpen_le_preimage f d.base d.source d.over k.1)
      (d.basePrincipalPresentation f k.1)).trans
        (c.evaluationPrincipalValue_transition f d hsource x j.1 j.2
          (X.affineBasicOpen k.1) hpj (Y.affineBasicOpen (b k)) hbj
          (affineBasicOpen_le_preimage f d.base d.source d.over k.1)
          (d.basePrincipalPresentation f k.1)).symm
  obtain ⟨y, hy, hu⟩ := d.existsUnique_principalGluing f b
    (d.span_base_principals f c.base.1 hbase) t ht
  refine ⟨y, fun a ha ↦ hy ⟨a, ha⟩, ?_⟩
  intro z hz
  exact hu z (fun a ↦ hz a.1 a.2)

/-- Coordinates recovered by the common-principal prescription commute with every
chart transition. -/
theorem Chart.evaluationPrincipalGluing_compatible {O : Y.Opens}
    (c d e : Chart f O) (hd : d.source ≤ c.source) (he : e.source ≤ c.source)
    (hbase : d.source ≤ f ⁻¹ᵁ c.base) (hU : e.base ≤ d.base)
    (hV : e.source ≤ d.source) (x : c.model f) (yd : d.model f) (ye : e.model f)
    (hyd : ∀ a (ha : X.basicOpen a ≤ c.base.1),
      d.principalRestriction f ((f.appLE d.base d.source d.over).hom a) yd =
        c.evaluationPrincipalValue f d hd x a ha)
    (hye : ∀ a (ha : X.basicOpen a ≤ c.base.1),
      e.principalRestriction f ((f.appLE e.base e.source e.over).hom a) ye =
        c.evaluationPrincipalValue f e he x a ha) :
    affineTransition f d.base e.base hU d.source e.source hV d.over e.over
      d.finiteModel.presentation e.finiteModel.presentation yd = ye := by
  let A := {a : Γ(X, d.base) // X.basicOpen a ≤ c.base.1}
  let r := X.presheaf.map (homOfLE (X := X.Opens) hU).op
  let a' (a : A) := r.hom a.1
  let b (a : A) := (f.appLE d.base d.source d.over).hom a.1
  let b' (a : A) := (f.appLE e.base e.source e.over).hom (a' a)
  have ha' (a : A) : X.basicOpen (a' a) ≤ X.basicOpen a.1 :=
    (X.basicOpen_res a.1 (homOfLE (X := X.Opens) hU).op).trans_le inf_le_right
  have hb' (a : A) : Y.basicOpen (b' a) ≤ Y.basicOpen (b a) := by
    dsimp only [b', b]
    rw [Scheme.basicOpen_appLE, Scheme.basicOpen_appLE]
    intro z hz
    exact ⟨hV hz.1, ha' a hz.2⟩
  have hspan : Ideal.span (Set.range b') = ⊤ := by
    apply e.source.property.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨a, ha, hza⟩ := d.base.property.exists_basicOpen_le
      (⟨f z, hbase (hV hz)⟩ : ↥c.base.1) (d.over (hV hz))
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, ⟨⟨a, ha⟩, rfl⟩⟩, ?_⟩
    change z ∈ Y.basicOpen ((f.appLE e.base e.source e.over).hom (r.hom a))
    rw [Scheme.basicOpen_appLE, X.basicOpen_res]
    exact ⟨hz, e.over hz, hza⟩
  apply e.model_ext_of_principal f (Set.range b') hspan
  rintro ⟨_, a, rfl⟩
  let E := X.affineBasicOpen (a' a)
  let F := Y.affineBasicOpen (b' a)
  let Q := e.basePrincipalPresentation f (a' a)
  have hover : F ≤ f ⁻¹ᵁ E :=
    affineBasicOpen_le_preimage f e.base e.source e.over (a' a)
  apply (e.principalBaseTransition_bijective f (a' a)
    (e.principalPresentation f (b' a)) Q).1
  rw [Chart.principalRestriction_eq_transition, Chart.principalRestriction_eq_transition]
  repeat rw [affineTransition_comp]
  have hleft : affineTransition f d.base E ((ha' a).trans (X.basicOpen_le a.1))
      d.source F ((Y.basicOpen_le (b' a)).trans hV) d.over hover
      d.finiteModel.presentation Q yd =
        affineTransition f c.base E ((ha' a).trans a.2) c.source F
          ((Y.basicOpen_le (b' a)).trans he) c.over hover
          c.finiteModel.presentation Q x := by
    rw [← affineTransition_comp f d.base d.base E le_rfl
      ((ha' a).trans (X.basicOpen_le a.1)) d.source (Y.affineBasicOpen (b a)) F
      (Y.basicOpen_le (b a)) (hb' a) d.over
      ((Y.basicOpen_le (b a)).trans d.over) hover
      d.finiteModel.presentation (d.principalPresentation f (b a)) Q yd]
    rw [← Chart.principalRestriction_eq_transition, hyd a.1 a.2]
    exact c.evaluationPrincipalValue_transition f d hd x a.1 a.2 E (ha' a)
      F (hb' a) hover Q
  have hright : affineTransition f e.base E (X.basicOpen_le (a' a))
      e.source F (Y.basicOpen_le (b' a)) e.over hover
      e.finiteModel.presentation Q ye =
        affineTransition f c.base E ((ha' a).trans a.2) c.source F
          ((Y.basicOpen_le (b' a)).trans he) c.over hover
          c.finiteModel.presentation Q x := by
    rw [← affineTransition_comp f e.base e.base E le_rfl
      (X.basicOpen_le (a' a)) e.source F F (Y.basicOpen_le (b' a)) le_rfl
      e.over ((Y.basicOpen_le (b' a)).trans e.over) hover
      e.finiteModel.presentation (e.principalPresentation f (b' a)) Q ye]
    rw [← Chart.principalRestriction_eq_transition, hye (a' a) ((ha' a).trans a.2)]
    exact c.evaluationPrincipalValue_transition f e he x (a' a) ((ha' a).trans a.2)
      E le_rfl F le_rfl hover Q
  exact hleft.trans hright.symm

/-- Evaluation detects equality on an arbitrary affine pair. Each other coordinate
is tested on pullbacks of base principal opens common to it and the evaluation base. -/
theorem evaluationProjection_injective_common_principal
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    Function.Injective (evaluationProjection f U V hVU P) := by
  intro s t hst
  let c : Chart f V.1 := ⟨U, V, hVU, le_rfl, P.smallModel⟩
  change s.1 c = t.1 c at hst
  apply Subtype.ext
  funext d
  let A := {a : Γ(X, d.base) // X.basicOpen a ≤ U.1}
  let b (a : A) := (f.appLE d.base d.source d.over).hom a.1
  apply d.model_ext_of_principal f (Set.range b)
    (d.span_base_principals f U.1 (d.within.trans hVU))
  rintro ⟨_, a, rfl⟩
  let W := Y.affineBasicOpen (b a)
  let B := X.affineBasicOpen a.1
  have hover : W ≤ f ⁻¹ᵁ B :=
    affineBasicOpen_le_preimage f d.base d.source d.over a.1
  let Q := d.basePrincipalPresentation f a.1
  apply (d.principalBaseTransition_bijective f a.1
    (d.principalPresentation f (b a)) Q).1
  have hs := chartValue_naturality f s d.base B (X.basicOpen_le a.1)
    d.source W (Y.basicOpen_le (b a)) d.over hover d.within
    ((Y.basicOpen_le (b a)).trans d.within) d.finiteModel.presentation Q
  have ht := chartValue_naturality f t d.base B (X.basicOpen_le a.1)
    d.source W (Y.basicOpen_le (b a)) d.over hover d.within
    ((Y.basicOpen_le (b a)).trans d.within) d.finiteModel.presentation Q
  have hs' := chartValue_naturality f s U B a.2 V W
    ((Y.basicOpen_le (b a)).trans d.within) hVU hover le_rfl
    ((Y.basicOpen_le (b a)).trans d.within) P.smallModel.presentation Q
  have ht' := chartValue_naturality f t U B a.2 V W
    ((Y.basicOpen_le (b a)).trans d.within) hVU hover le_rfl
    ((Y.basicOpen_le (b a)).trans d.within) P.smallModel.presentation Q
  rw [chartValue_atChart f s d] at hs
  rw [chartValue_atChart f t d] at ht
  rw [chartValue_atChart f s c] at hs'
  rw [chartValue_atChart f t c] at ht'
  rw [Chart.principalRestriction_eq_transition, Chart.principalRestriction_eq_transition]
  rw [affineTransition_comp, affineTransition_comp]
  exact hs.trans (hs'.symm.trans ((congrArg _ hst).trans (ht'.trans ht.symm)))

/-- Every element of the evaluation chart extends to an actual compatible family.
The coordinate choices in this proposition satisfy the proved unique principal-gluing
specification, and their compatibility is checked on common principal refinements. -/
theorem evaluationProjection_surjective_witness
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    ∀ x, ∃ s : compatibleFamilies f V.1, evaluationProjection f U V hVU P s = x := by
  classical
  intro x
  let c : Chart f V.1 := ⟨U, V, hVU, le_rfl, P.smallModel⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun d : Chart f V.1 ↦
    (c.existsUnique_evaluationPrincipalGluing f d d.within (d.within.trans hVU) x).exists)
  let s : compatibleFamilies f V.1 := ⟨v, by
    intro d e hU hV
    exact c.evaluationPrincipalGluing_compatible f d e d.within e.within
      (d.within.trans hVU) hU hV x (v d) (v e) (hv d) (hv e)⟩
  refine ⟨s, ?_⟩
  change v c = x
  obtain ⟨y, hy, hu⟩ := c.existsUnique_evaluationPrincipalGluing f c le_rfl hVU x
  apply (hu (v c) (hv c)).trans
  symm
  apply hu x
  intro a ha
  let b := (f.appLE c.base c.source c.over).hom a
  let E := X.affineBasicOpen a
  let F := Y.affineBasicOpen b
  let Q := c.basePrincipalPresentation f a
  have hover : F ≤ f ⁻¹ᵁ E := affineBasicOpen_le_preimage f c.base c.source c.over a
  apply (c.principalBaseTransition_bijective f a (c.principalPresentation f b) Q).1
  rw [Chart.principalRestriction_eq_transition, affineTransition_comp]
  exact (c.evaluationPrincipalValue_transition f c le_rfl x a ha E le_rfl
    F le_rfl hover Q).symm

/-- Evaluation is a bijection by principal detection and the actual compatible-family
recovery construction. -/
theorem compatibleProjection_isIso (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    IsIso (evaluationProjection f U V hVU P) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨evaluationProjection_injective_common_principal f U V hVU P,
    evaluationProjection_surjective_witness f U V hVU P⟩

/-- Affine evaluation is invertible by the canonical localization and presentation
comparisons. Its inverse is uniquely determined; it does not choose a gluing object. -/
theorem evaluation_isIso (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    IsIso (evaluation f U V hVU P) := by
  letI := compatibleProjection_isIso f U V hVU P
  change IsIso (evaluationProjection f U V hVU P ≫
      (P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)).hom)
  infer_instance

/-- Each affine dualizing model is finite: the dual of the finite intermediate
algebra is finite over the Noetherian base, hence over the intermediate algebra,
and extension of scalars preserves finiteness. -/
theorem affineModel_finite (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    Module.Finite Γ(Y, V)
      (P.module (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) := by
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let C := P.finiteModel
  letI : Algebra A C := P.toFinite.hom.toAlgebra
  letI : Algebra C B := P.toTarget.hom.toAlgebra
  letI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian U
  letI : Module.Finite A C := P.finite
  letI : Module C (Module.Dual A C) := Algebra.DualModule.module A C
  letI : IsScalarTower A C (Module.Dual A C) := Algebra.DualModule.isScalarTower A C
  letI : Module.Finite A (Module.Dual A C) := inferInstance
  letI : Module.Finite C (Module.Dual A C) :=
    Module.Finite.of_restrictScalars_finite A C (Module.Dual A C)
  let e : (P.module (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)) ≃ₗ[B]
      TensorProduct C B (Module.Dual A C) :=
    { (TensorProduct.comm C (Module.Dual A C) B).toAddEquiv with
      map_smul' := fun r x ↦ by
        change (TensorProduct.comm C (Module.Dual A C) B)
          ((TensorProduct.comm C (Module.Dual A C) B).symm
            (r • (TensorProduct.comm C (Module.Dual A C) B) x)) = _
        exact (TensorProduct.comm C (Module.Dual A C) B).apply_symm_apply _ }
  exact (Module.Finite.equiv_iff e).mpr inferInstance

/-- Evaluation respects restriction between all finite/open presentations. -/
theorem evaluation_naturality
    (U U' : X.affineOpens) (hU : U' ≤ U)
    (V V' : Y.affineOpens) (hV : V' ≤ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hVU' : V' ≤ f ⁻¹ᵁ U')
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (Q : Algebra.RelativeDualizingModule.Presentation (f.appLE U' V' hVU'))
    (s : Γ(module f, V)) :
    affineTransition f U U' hU V V' hV hVU hVU' P Q
        (evaluation f U V hVU P s) =
      evaluation f U' V' hVU' Q (restrictSections (module f) V V' hV s) := by
  let c : Chart f V.1 := ⟨U, V, hVU, le_rfl, P.smallModel⟩
  let d : Chart f V'.1 := ⟨U', V', hVU', le_rfl, Q.smallModel⟩
  let d' : Chart f V.1 := d.enlarge f hV
  have hcompat := s.2 c d' hU hV
  change P.restriction
      (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
      (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
      (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
      (affineRestriction_isOpenImmersion U U' hU)
      (affineRestriction_isOpenImmersion V V' hV)
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')
      ((P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)).hom (s.1 c)) =
    (Q.smallModel.presentation.canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U' V' hVU')).hom
      ((restrict f hV s).1 d)
  change P.restriction
      (X.presheaf.map (homOfLE (X := X.Opens) hU).op)
      (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op)
      (affineRestriction_comm f U U' hU V V' hV hVU hVU') Q
      (affineRestriction_isOpenImmersion U U' hU)
      (affineRestriction_isOpenImmersion V V' hV)
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U V hVU) (affineQuasiFinite f U' V' hVU')
      ((P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V)
        (affineQuasiFinite f U V hVU)).hom (s.1 c)) = _
  rw [Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_source]
  rw [← Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_target]
  exact congrArg (fun z ↦
    (Q.smallModel.presentation.canonicalIso Q
      (IsLocallyNoetherian.component_noetherian U')
      (IsLocallyNoetherian.component_noetherian V')
      (affineQuasiFinite f U' V' hVU')).hom z) hcompat

omit [IsLocallyNoetherian Y] in
/-- The principal restriction criterion for the canonical affine tilde comparison.
The change from affine-open sections to spectrum sections uses the actual chart map. -/
theorem isIso_fromTildeΓ_of_principalRestriction (M : Y.Modules) (V : Y.affineOpens)
    (hM : ∀ b : Γ(Y, V), IsLocalizedModule (.powers b)
      (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b))) :
    IsIso (M.restrict V.property.fromSpec).fromTildeΓ := by
  apply (isIso_fromTildeΓ_iff_isLocalizing _).mpr
  intro b
  let g := V.property.fromSpec
  let N := modulesSpecToSheaf.obj (M.restrict g)
  let W : (Spec Γ(Y, V)).Opens := PrimeSpectrum.basicOpen b
  let himage : g ''ᵁ W = (Y.affineBasicOpen b).1 := V.property.fromSpec_image_basicOpen b
  let eIn := Scheme.Modules.affineOpenSectionsIso M V
  let eAdd := M.restrictAppIso g W ≪≫ M.presheaf.mapIso (eqToIso himage).symm.op
  let eOut : N.obj.obj (Opposite.op W) ≅ principalSections M V b := ModuleCat.isoMk eAdd (by
    intro r
    ext x
    let xN : Γ(M.restrict g, W) := x
    letI targetModule : Module Γ(Y, (Y.affineBasicOpen b).1)
        Γ(M, (Y.affineBasicOpen b).1) := inferInstance
    letI sourceModule : Module Γ(Spec Γ(Y, V), W) Γ(M.restrict g, W) := inferInstance
    change targetModule.smul ((Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op).hom r)
        (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN)) =
      M.presheaf.map (eqToHom himage.symm).op
        ((M.restrictAppIso g W).hom
          (sourceModule.smul (((Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
            ((Scheme.ΓSpecIso Γ(Y, V)).inv.hom r)) xN))
    have ht := congrArg Iso.hom (Scheme.Modules.fromSpecGammaIsoTop V)
    change (g.appIso ⊤).inv ≫ Y.presheaf.map
      (eqToHom (Scheme.Modules.Affine.chart_image_top V).symm).op =
        (Scheme.ΓSpecIso Γ(Y, V)).hom at ht
    have hr : (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
        (Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫
        (g.appIso W).inv ≫ Y.presheaf.map (eqToHom himage.symm).op =
          Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op := by
      rw [g.appIso_inv_naturality_assoc]
      calc
        _ = (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
            ((g.appIso ⊤).inv ≫ Y.presheaf.map
              (eqToHom (Scheme.Modules.Affine.chart_image_top V).symm).op) ≫
            Y.presheaf.map (homOfLE (Y.affineBasicOpen_le b)).op := by
          simp only [Category.assoc, ← Y.presheaf.map_comp]
          rfl
        _ = _ := by rw [ht]; simp
    let r' : Γ(Spec Γ(Y, V), W) :=
      ((Spec Γ(Y, V)).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
        ((Scheme.ΓSpecIso Γ(Y, V)).inv.hom r)
    have hs := Scheme.Modules.smul_restrictAppIso_hom_apply g M W r' xN
    have hm := M.val.map_smul (eqToHom himage.symm).op
      ((g.appIso W).inv r') ((M.restrictAppIso g W).hom xN)
    calc
      _ = targetModule.smul
          ((Y.presheaf.map (eqToHom himage.symm).op).hom ((g.appIso W).inv r'))
          (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN)) :=
        congrArg (fun k : Γ(Y, V) ⟶ Γ(Y, (Y.affineBasicOpen b).1) =>
          targetModule.smul (k.hom r)
            (M.presheaf.map (eqToHom himage.symm).op ((M.restrictAppIso g W).hom xN))) hr.symm
      _ = _ := ((congrArg (M.presheaf.map (eqToHom himage.symm).op) hs).trans hm).symm)

  have heq : eIn.inv ≫ N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫ eOut.hom =
      ModuleCat.ofHom (restrictSectionsLinear M V (Y.affineBasicOpen b) (Y.affineBasicOpen_le b)) := by
    ext s
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Scheme.Modules.affineOpenSectionsIso_inv_apply]
    change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ s)) = _
    rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
    rfl
  have hcomp : IsLocalizedModule (.powers b)
      (eIn.inv ≫ N.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫ eOut.hom).hom := by
    rw [heq]
    exact hM b
  simp only [ModuleCat.hom_comp, LinearMap.comp_assoc] at hcomp
  have hleft := (IsLocalizedModule.comp_iff_of_bijective_left (.powers b) eOut.hom.hom
    (ConcreteCategory.bijective_of_isIso eOut.hom)).mp hcomp
  exact (IsLocalizedModule.comp_iff_of_bijective_right (.powers b) eIn.inv.hom
    (ConcreteCategory.bijective_of_isIso eIn.inv)).mp hleft

/-- Principal restriction of compatible families is localization, because evaluation
identifies it with the specified localization map on the affine dualizing model. -/
theorem Chart.sections_principal_isLocalized {O : Y.Opens} (c : Chart f O)
    (b : Γ(Y, c.source)) :
    IsLocalizedModule (.powers b)
      (restrictSectionsLinear (module f) c.source (Y.affineBasicOpen b)
        (Y.affineBasicOpen_le b)) := by
  let P := c.finiteModel.presentation
  let Q := c.principalPresentation f b
  letI := evaluation_isIso f c.base c.source c.over P
  letI := evaluation_isIso f c.base (Y.affineBasicOpen b)
    ((Y.basicOpen_le b).trans c.over) Q
  let eIn := asIso (evaluation f c.base c.source c.over P)
  let eOut := (ModuleCat.restrictScalars
    (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom).mapIso
      (asIso (evaluation f c.base (Y.affineBasicOpen b)
        ((Y.basicOpen_le b).trans c.over) Q))
  have heq : eOut.hom.hom.comp
      (restrictSectionsLinear (module f) c.source (Y.affineBasicOpen b)
        (Y.affineBasicOpen_le b)) =
      (c.principalRestrictionLinear f b).comp eIn.hom.hom := by
    ext t
    exact (evaluation_naturality f c.base c.base le_rfl c.source (Y.affineBasicOpen b)
      (Y.basicOpen_le b) c.over ((Y.basicOpen_le b).trans c.over) P Q t).symm.trans
        (c.principalRestriction_eq_transition f b (evaluation f c.base c.source c.over P t)).symm
  apply (IsLocalizedModule.comp_iff_of_bijective_left (.powers b) eOut.hom.hom
    (ConcreteCategory.bijective_of_isIso eOut.hom)).mp
  rw [heq]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (.powers b) eIn.hom.hom
    (ConcreteCategory.bijective_of_isIso eIn.hom)).mpr (c.principalRestriction_isLocalized f b)

/-- On each compatible affine chart, the canonical map from the tilde of its
section module is invertible. Together with evaluation, this identifies the restriction
with the tilde of the finite algebraic dualizing model. -/
theorem Chart.fromTildeΓ_isIso {O : Y.Opens} (c : Chart f O) :
    IsIso ((module f).restrict c.source.property.fromSpec).fromTildeΓ :=
  isIso_fromTildeΓ_of_principalRestriction (module f) c.source
    (c.sections_principal_isLocalized f)

/-- The actual affine restriction is the tilde of its specified algebraic model.
Both inverses used here belong to fixed canonical morphisms whose invertibility
has already been proved above. -/
noncomputable def Chart.tildeIso {O : Y.Opens} (c : Chart f O) :
    tilde (c.model f) ≅ (module f).restrict c.source.property.fromSpec := by
  letI := evaluation_isIso f c.base c.source c.over c.finiteModel.presentation
  letI := c.fromTildeΓ_isIso f
  exact (tilde.functor Γ(Y, c.source)).mapIso
    ((Scheme.Modules.affineOpenSectionsIso (module f) c.source) ≪≫
      asIso (evaluation f c.base c.source c.over c.finiteModel.presentation)).symm ≪≫
        asIso ((module f).restrict c.source.property.fromSpec).fromTildeΓ

/-- Sections on a compatible affine chart are finite, via the fixed evaluation
isomorphism and the finite algebraic model. -/
theorem Chart.sections_finite {O : Y.Opens} (c : Chart f O) :
    Module.Finite Γ(Y, c.source) Γ(module f, c.source) := by
  letI := evaluation_isIso f c.base c.source c.over c.finiteModel.presentation
  exact (Module.Finite.equiv_iff
    (asIso (evaluation f c.base c.source c.over c.finiteModel.presentation)).toLinearEquiv).mpr
      (affineModel_finite f c.base c.source c.over c.finiteModel.presentation)

/-- Local presentations with finite generators supply both quasicoherence and finite type.
Only the generators need be finite; no finiteness condition on the relation family is used. -/
theorem compatibleFamilies_isQuasicoherent_and_isFiniteType :
    (module f).IsQuasicoherent ∧ (module f).IsFiniteType := by
  classical
  let N (c : Chart f ⊤) := (module f).restrict c.source.property.fromSpec
  let A (c : Chart f ⊤) := moduleSpecΓFunctor.obj (N c)
  have hfinite (c : Chart f ⊤) : Module.Finite Γ(Y, c.source) (A c) :=
    (Module.Finite.equiv_iff
      (Scheme.Modules.affineOpenSectionsIso (module f) c.source).toLinearEquiv).mpr
        (c.sections_finite f)
  have hgens (c : Chart f ⊤) : ∃ s : Finset (A c),
      Submodule.span Γ(Y, c.source) (s : Set (A c)) = ⊤ := (hfinite c).fg_top
  choose s hs using hgens
  letI (c : Chart f ⊤) : IsIso (N c).fromTildeΓ := c.fromTildeΓ_isIso f
  let p (c : Chart f ⊤) :=
    (presentationTilde (A c) (s c : Set (A c)) (hs c)
      (LinearMap.ker (Finsupp.linearCombination Γ(Y, c.source) ((↑) : s c → A c)))
      (Submodule.span_eq _)).ofIsIso (N c).fromTildeΓ
  let q : (module f).QuasicoherentData :=
    { I := Chart f ⊤
      X := fun c ↦ c.source.1
      coversTop := by
        rw [Opens.coversTop_iff]
        change (⨆ c : Chart f ⊤, c.source.1) = ⊤
        refine top_le_iff.mp (fun y _ ↦ ?_)
        obtain ⟨V, hy⟩ := (isBasis_chartSources f).isOpenCover.exists_mem y
        obtain ⟨c, hc⟩ := V.2
        have hle : V.1 ≤ c.source.1 := le_of_eq hc.symm
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, hle hy⟩
      presentation := fun c ↦ by
        let E := Scheme.Modules.overEquiv c.source.1
        let T := Scheme.Modules.restrictFunctor c.source.property.isoSpec.hom ⋙ E.inverse
        haveI : Limits.PreservesColimitsOfSize.{u, u} T := by
          dsimp [T, E]
          infer_instance
        let e : T.obj (N c) ≅ (module f).over c.source.1 :=
          E.inverse.mapIso (((Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
            Scheme.Modules.restrictFunctorCongr
              (c.source.property.isoSpec_hom_fromSpec)).app (module f)) ≪≫
          E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv c.source.1).app (module f)).symm ≪≫
          (E.unitIso.app ((module f).over c.source.1)).symm
        exact ((p c).map T ((E.inverse.mapIso (Scheme.Modules.restrictUnitIso _)) ≪≫
          c.source.1.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm).ofIsIso e.hom }
  refine ⟨q.isQuasicoherent, ⟨q.localGeneratorsData.shrink, ⟨fun i ↦ ⟨?_⟩⟩⟩⟩
  change Finite (s i.2.choose)
  infer_instance

/-- The compatible-family sheaf is coherent: its local finite models give
quasicoherence and finite type, and the source scheme is locally Noetherian. -/
theorem compatibleFamilies_coherence_descent : (module f).IsCoherent := by
  exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType (module f)).mpr
    (compatibleFamilies_isQuasicoherent_and_isFiniteType f)

theorem isCoherent : (module f).IsCoherent := compatibleFamilies_coherence_descent f

/-- A section of an anchored model gives all of its prescribed affine values. -/
def fromModelFamily (W : RelativeDualizingSheaf f) (O : Y.Opens)
    (s : W.module.obj.val.obj (Opposite.op O)) : compatibleFamilies f O :=
  ⟨fun c ↦ (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
      (W.module.obj.val.map (homOfLE c.within).op s), by
    intro c d hU hV
    rw [W.restriction_naturality]
    congr 1
    exact (W.module.obj.val.map_comp_apply (homOfLE c.within).op
      (homOfLE (X := Y.Opens) hV).op s).symm⟩

/-- The forward comparison uses actual restriction, followed by the stored affine
identification. No section, presentation, or isomorphism is selected. -/
def fromModel (W : RelativeDualizingSheaf f) : W.module.obj ⟶ module f where
  val :=
    { app := fun O ↦ ModuleCat.ofHom
        { toFun := fromModelFamily f W O.unop
          map_add' := by
            intro s t
            apply Subtype.ext
            funext c
            change (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
                (W.module.obj.val.map (homOfLE c.within).op (s + t)) = _
            rw [map_add, map_add]
            rfl
          map_smul' := by
            intro r s
            apply Subtype.ext
            funext c
            change (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
                (W.module.obj.val.map (homOfLE c.within).op (r • s)) = _
            rw [W.module.obj.val.map_smul, map_smul]
            rfl }
      naturality := by
        intro O O' i
        ext s
        apply Subtype.ext
        funext c
        change (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
            (W.module.obj.val.map (homOfLE c.within).op
              (W.module.obj.val.map i s)) =
          (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
            (W.module.obj.val.map (homOfLE (c.within.trans (leOfHom i.unop))).op s)
        congr 1
        exact (W.module.obj.val.map_comp_apply i (homOfLE c.within).op s).symm }

/-- Components of the comparison are the prescribed affine chart values. -/
@[simp] theorem fromModel_apply (W : RelativeDualizingSheaf f) (O : Y.Opens)
    (s : W.module.obj.val.obj (Opposite.op O)) (c : Chart f O) :
    ((fromModel f W).val.app (Opposite.op O) s).1 c =
      (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
        (W.module.obj.val.map (homOfLE c.within).op s) := rfl


/-- Evaluation of the specified comparison is restriction to the chart, followed
by its stored identification and the fixed small-model comparison. -/
@[simp] theorem evaluation_fromModel (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (s : Γ(W.module.obj, V)) :
    evaluation f U V hVU P ((fromModel f W).val.app (Opposite.op V.1) s) =
      (P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
        ((W.sectionIso U V hVU P.smallModel.presentation).hom s) := by
  rw [evaluation_apply, fromModel_apply]
  change (P.smallModel.presentation.canonicalIso P
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
    ((W.sectionIso U V hVU P.smallModel.presentation).hom
      (W.module.obj.val.map (𝟙 (Opposite.op V.1)) s)) = _
  rw [W.module.obj.val.map_id]
  rfl

end StandardGluing

/-- The standard relative dualizing sheaf of `f`. Its sections are compatible families
over all small finite/open models on affine pairs. Only unique inverses of specified
evaluation maps are used; no finite/open presentation or sheaf is selected. -/
def standard : RelativeDualizingSheaf f where
  module := ⟨StandardGluing.module f, StandardGluing.isCoherent f⟩
  sectionIso U V hVU P :=
    letI := StandardGluing.evaluation_isIso f U V hVU P
    asIso (StandardGluing.evaluation f U V hVU P)
  restriction_naturality := StandardGluing.evaluation_naturality f

/-- The explicit global ring trace in the standard relative dualizing sheaf. -/
def standardTraceSection [Flat f] : (standard f).module.obj.sections :=
  StandardGluing.traceSection f

/-- The standard trace evaluates to the specified affine trace in every presentation. -/
@[simp] theorem standardTraceSection_sectionIso [Flat f]
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    ((standard f).sectionIso U V hVU P).hom
      ((standardTraceSection f).1 (Opposite.op V.1)) =
        affineTraceElement f U V hVU P := by
  change StandardGluing.evaluation f U V hVU P
    ((standardTraceSection f).1 (Opposite.op V.1)) = _
  rw [StandardGluing.evaluation_apply]
  exact affineTraceElement_canonicalIso f U V hVU P.smallModel.presentation P

/-- The structure-module morphism classified by the explicit global trace section. -/
def standardTrace [Flat f] :
    SheafOfModules.unit Y.ringCatSheaf ⟶ (standard f).module.obj :=
  (standard f).module.obj.unitHomEquiv.symm (standardTraceSection f)

/-- The trace morphism classifies the prescribed compatible family. -/
@[simp] theorem standardTrace_unitHomEquiv [Flat f] :
    (standard f).module.obj.unitHomEquiv (standardTrace f) = standardTraceSection f :=
  (standard f).module.obj.unitHomEquiv.apply_symm_apply _

/-- The forward chart is the prescribed evaluation comparison. -/
@[simp] theorem standard_sectionIso_hom
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    ((standard f).sectionIso U V hVU P).hom =
      StandardGluing.evaluation f U V hVU P := rfl

/-- Compatibility entry point for callers supplying presentations. The standard
construction now treats all presentations, independently of that supplied system. -/
def standardOfPresentations (_P : AffinePresentations f) : RelativeDualizingSheaf f :=
  standard f

/-- The supplied system's charts are the prescribed evaluations in the standard model. -/
@[simp] theorem standardOfPresentations_sectionIso_hom
    (P : AffinePresentations f) (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    ((standardOfPresentations f P).sectionIso U V hVU (P U V hVU)).hom =
      StandardGluing.evaluation f U V hVU (P U V hVU) := rfl

/-- The specified comparison from an anchored model to the standard sheaf. -/
def toStandard (W : RelativeDualizingSheaf f) : W.module.obj ⟶ (standard f).module.obj :=
  StandardGluing.fromModel f W

/-- The affine chart at the explicit image presentation agrees with the canonical
comparison to the original presentation. This is the identity-open case of the
ring-level restriction comparison, together with `restriction_naturality`. -/
theorem sectionIso_smallModel_canonicalIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (W.sectionIso U V hVU P.smallModel.presentation).hom ≫
        (P.smallModel.presentation.canonicalIso P
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom =
      (W.sectionIso U V hVU P).hom := by
  ext s
  have hn := W.restriction_naturality U U le_rfl V V le_rfl hVU hVU
    P.smallModel.presentation P s
  have hi := W.restriction_naturality U U le_rfl V V le_rfl hVU hVU
    P.smallModel.presentation P.smallModel.presentation s
  have hs : restrictSections W.module.obj V V le_rfl s = s := by
    change W.module.obj.val.map (𝟙 (Opposite.op V.1)) s = s
    rw [W.module.obj.val.map_id]
    rfl
  rw [hs] at hn hi
  change (P.smallModel.presentation.canonicalIso P
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
      ((W.sectionIso U V hVU P.smallModel.presentation).hom s) = _
  calc
    _ = (P.smallModel.presentation.canonicalIso P
        (IsLocallyNoetherian.component_noetherian U)
        (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom
        (affineTransition f U U le_rfl V V le_rfl hVU hVU
          P.smallModel.presentation P.smallModel.presentation
          ((W.sectionIso U V hVU P.smallModel.presentation).hom s)) :=
      congrArg _ hi.symm
    _ = affineTransition f U U le_rfl V V le_rfl hVU hVU
        P.smallModel.presentation P
        ((W.sectionIso U V hVU P.smallModel.presentation).hom s) := by
      exact Algebra.RelativeDualizingModule.Presentation.restriction_canonicalIso_target
        P.smallModel.presentation _ _ _ P.smallModel.presentation P _ _ _ _ _ _ _ _ _
    _ = _ := hn

/-- The specified comparison evaluates to the original model's affine chart.
This computation precedes, and does not use, the compatibility of its inverse. -/
@[simp] theorem toStandard_sectionIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).map (toStandard f W) ≫
        StandardGluing.evaluation f U V hVU P = (W.sectionIso U V hVU P).hom := by
  ext s
  exact (StandardGluing.evaluation_fromModel f W U V hVU P s).trans
    (congrArg (fun g ↦ g s) (sectionIso_smallModel_canonicalIso f W U V hVU P))

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison is invertible on every supplied affine chart. This
uses only the explicit evaluation computation, not chart compatibility. -/
theorem toStandard_sections_isIso (W : RelativeDualizingSheaf f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    IsIso ((RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).map
      (toStandard f W)) := by
  let F := RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V
  let e := StandardGluing.evaluation f U V hVU P
  letI : IsIso e := StandardGluing.evaluation_isIso f U V hVU P
  have he : F.map (toStandard f W) ≫ e =
      (W.sectionIso U V hVU P.smallModel.presentation).hom ≫
        (P.smallModel.presentation.canonicalIso P
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V) (affineQuasiFinite f U V hVU)).hom := by
    ext s
    exact StandardGluing.evaluation_fromModel f W U V hVU P s
  haveI : IsIso (F.map (toStandard f W) ≫ e) := by
    rw [he]
    infer_instance
  have hfactor : F.map (toStandard f W) =
      (F.map (toStandard f W) ≫ e) ≫ inv e := by
    rw [Category.assoc, IsIso.hom_inv_id e]
    exact (Category.comp_id (F.map (toStandard f W))).symm
  rw [hfactor]
  infer_instance

/-- The specified comparison is an isomorphism, as may be checked on affine charts. -/
theorem toStandard_isIso (W : RelativeDualizingSheaf f) : IsIso (toStandard f W) := by
  rw [← isIso_iff_of_reflects_iso (toStandard f W) (SheafOfModules.toSheaf Y.ringCatSheaf)]
  apply TopCat.Sheaf.isIso_iff_isIso_basis (StandardGluing.isBasis_chartSources f)
  intro c
  let F := RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace c.source
  letI : IsIso (F.map (toStandard f W)) :=
    toStandard_sections_isIso f W c.base c.source c.over c.finiteModel.presentation
  exact Functor.map_isIso (forget₂ (ModuleCat Γ(Y, c.source)) AddCommGrpCat)
    (F.map (toStandard f W))

/-- The inverse of the specified comparison transports the standard trace. -/
noncomputable def standardCompatibleIso (W : RelativeDualizingSheaf f) :
    (RelativeDualizingSheaf.standard f).module.obj ≅ W.module.obj :=
  letI := RelativeDualizingSheaf.toStandard_isIso f W
  (asIso (RelativeDualizingSheaf.toStandard f W)).symm

/-- Preserving affine charts also preserves their prescribed transitions. -/
theorem preservesTransitions_of_preservesAffineIdentifications
    {W W' : RelativeDualizingSheaf f} (i : W.module.obj ≅ W'.module.obj)
    (hi : PreservesAffineIdentifications f W W' i) : PreservesTransitions f W W' i := by
  have hm (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
      (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
      (modelIso f W W' i U V hVU P).hom = 𝟙 _ := by
    change (W.sectionIso U V hVU P).inv ≫
      (sectionsIso i V).hom ≫ (W'.sectionIso U V hVU P).hom = _
    rw [hi U V hVU P, Iso.inv_hom_id]
  intro U U' hU V V' hV hVU hVU' P Q x
  rw [hm U V hVU P, hm U' V' hVU' Q]
  rfl

/-- The inverse of the specified comparison preserves all affine identifications. -/
theorem standardCompatibleIso_compatible (W : RelativeDualizingSheaf f) :
    RelativeDualizingSheaf.Compatible f (RelativeDualizingSheaf.standard f) W
      (standardCompatibleIso f W) := by
  have h : PreservesAffineIdentifications f (standard f) W (standardCompatibleIso f W) := by
    intro U V hVU P
    let F := RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V
    change F.map (standardCompatibleIso f W).hom ≫ (W.sectionIso U V hVU P).hom =
      StandardGluing.evaluation f U V hVU P
    rw [← toStandard_sectionIso f W U V hVU P, ← Category.assoc, ← F.map_comp]
    have hinv : (standardCompatibleIso f W).hom ≫ toStandard f W = 𝟙 _ := by
      letI := toStandard_isIso f W
      exact (asIso (toStandard f W)).inv_hom_id
    rw [hinv, F.map_id, Category.id_comp]
  exact ⟨h, preservesTransitions_of_preservesAffineIdentifications f _ h⟩

/-- Compatible comparisons between two anchored models are unique. -/
theorem Compatible.iso_ext {W W' : RelativeDualizingSheaf f}
    {i j : W.module.obj ≅ W'.module.obj}
    (hi : Compatible f W W' i) (hj : Compatible f W W' j) : i = j := by
  letI := toStandard_isIso f W'
  apply Iso.ext
  apply (cancel_mono (toStandard f W')).1
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  ext s
  apply Subtype.ext
  funext c
  change (W'.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
      (W'.module.obj.val.map (homOfLE c.within).op (i.hom.val.app O s)) =
    (W'.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
      (W'.module.obj.val.map (homOfLE c.within).op (j.hom.val.app O s))
  rw [← PresheafOfModules.naturality_apply i.hom.val,
    ← PresheafOfModules.naturality_apply j.hom.val]
  exact (congrArg (fun g ↦ g (W.module.obj.val.map (homOfLE c.within).op s))
    (hi.1 c.base c.source c.over c.finiteModel.presentation)).trans
      (congrArg (fun g ↦ g (W.module.obj.val.map (homOfLE c.within).op s))
        (hj.1 c.base c.source c.over c.finiteModel.presentation)).symm

/-- The standard model admits a unique isomorphism to any relative dualizing sheaf
preserving all affine charts and their transitions. -/
theorem standard_unique (W' : RelativeDualizingSheaf f) :
    ∃! i : (standard f).module.obj ≅ W'.module.obj,
      Compatible f (standard f) W' i := by
  refine ⟨standardCompatibleIso f W', standardCompatibleIso_compatible f W', ?_⟩
  intro i hi
  exact Compatible.iso_ext f hi (standardCompatibleIso_compatible f W')

/-- A locally finite-type and locally quasi-finite morphism between locally Noetherian schemes
admits a relative dualizing sheaf, unique up to a unique compatible isomorphism. -/
theorem existsUnique :
    ∃ W : RelativeDualizingSheaf f,
      ∀ W' : RelativeDualizingSheaf f,
        ∃! i : W.module.obj ≅ W'.module.obj, Compatible f W W' i :=
  ⟨standard f, standard_unique f⟩

end RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom
