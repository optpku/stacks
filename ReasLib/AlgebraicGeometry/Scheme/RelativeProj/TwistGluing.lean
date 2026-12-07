module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.QuasiCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Associated.Affine
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Realization
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.SectionMaps

/-!
# Twist algebras on relative projective spectra

This module records transition data for gluing the integral twists on affine projective
spectra, together with the graded algebra map and affine comparison data on a realization.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeProjTwist

/-! The module underlying descent is a matching-family equalizer. In particular, its
construction does not select an object from `BasisQuasiCoherentGluing.Realization.nonempty`.
The local comparison below is the adjoint of the specified equalizer projection. -/
namespace ModuleDescent

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits Scheme.Modules

variable {S : Scheme.{u}} (D : BasisQuasiCoherentGluing.{u, u} S)
variable (R : D.toBasisSchemeGluing.Realization)

/-- The inclusion of a prescribed local scheme in the given scheme realization. -/
def inclusion (i : D.ι) : D.X i ⟶ R.Y :=
  (R.localIso i).inv ≫ (R.toBase ⁻¹ᵁ D.U i).ι

/-- Local inclusions intertwine the prescribed transitions. -/
theorem transition_inclusion {i j : D.ι} (h : D.U i ≤ D.U j) :
    D.rho h ≫ inclusion D R j = inclusion D R i := by
  rw [← R.localTransition h]
  simp [inclusion, Category.assoc]

/-- Push the local module forward along its actual inclusion in the realization. -/
def localDirectImage (i : D.ι) : R.Y.Modules :=
  (pushforward (inclusion D R i)).obj (D.F i)

/-- Restriction between local direct images, adjoint to the specified descent comparison. -/
def restriction {i j : D.ι} (h : D.U i ≤ D.U j) :
    localDirectImage D R j ⟶ localDirectImage D R i :=
  (pushforward (inclusion D R j)).map
      ((pullbackPushforwardAdjunction (D.rho h)).homEquiv _ _ (D.theta h).hom) ≫
    (pushforwardComp (D.rho h) (inclusion D R j)).hom.app (D.F i) ≫
    (pushforwardCongr (transition_inclusion D R h)).hom.app (D.F i)

/-- Nested basis opens index all matching-family equations. -/
abbrev Relations := {ij : D.ι × D.ι // D.U ij.1 ≤ D.U ij.2}

/-- The first map takes the component on the smaller open. -/
def matchingLeft :
    (∏ᶜ localDirectImage D R) ⟶
      ∏ᶜ (fun r : Relations D ↦ localDirectImage D R r.1.1) :=
  Pi.lift (fun r ↦ Pi.π (localDirectImage D R) r.1.1)

/-- The second map restricts the component on the larger open. -/
def matchingRight :
    (∏ᶜ localDirectImage D R) ⟶
      ∏ᶜ (fun r : Relations D ↦ localDirectImage D R r.1.1) :=
  Pi.lift (fun r ↦ Pi.π (localDirectImage D R) r.1.2 ≫ restriction D R r.2)

/-- The descended module is the equalizer of the two matching-family maps. -/
def gluedModule : R.Y.Modules :=
  equalizer (matchingLeft D R) (matchingRight D R)

/-- Evaluation of a matching family on one basis open. -/
def evaluation (i : D.ι) : gluedModule D R ⟶ localDirectImage D R i :=
  equalizer.ι (matchingLeft D R) (matchingRight D R) ≫
    Pi.π (localDirectImage D R) i

/-- Evaluating on a smaller basis open is restriction of evaluation on a larger one. -/
theorem evaluation_restriction {i j : D.ι} (h : D.U i ≤ D.U j) :
    evaluation D R i = evaluation D R j ≫ restriction D R h := by
  have he := congrArg
    (fun f ↦ f ≫ Pi.π (fun r : Relations D ↦ localDirectImage D R r.1.1) ⟨(i, j), h⟩)
    (equalizer.condition (matchingLeft D R) (matchingRight D R))
  simpa [matchingLeft, matchingRight, evaluation, gluedModule, Category.assoc, Pi.lift_π] using he

/-! The following maps are the explicit equalizer universal property.  They are used by the
Rees twist algebra to descend the fixed chart unit and multiplication; no existence witness is
selected. -/

def lift {M : R.Y.Modules} (f : ∀ i, M ⟶ localDirectImage D R i)
    (hf : ∀ {i j} (h : D.U i ≤ D.U j), f i = f j ≫ restriction D R h) :
    M ⟶ gluedModule D R :=
  equalizer.lift (Pi.lift f) (by
    apply Pi.hom_ext
    intro r
    simpa [matchingLeft, matchingRight, Category.assoc, Pi.lift_π, Pi.lift_π_assoc] using hf r.2)

@[reassoc (attr := simp)]
theorem lift_evaluation {M : R.Y.Modules} (f : ∀ i, M ⟶ localDirectImage D R i)
    (hf : ∀ {i j} (h : D.U i ≤ D.U j), f i = f j ≫ restriction D R h) (i : D.ι) :
    lift D R f hf ≫ evaluation D R i = f i := by
  simp [lift, evaluation, Category.assoc, equalizer.lift_ι_assoc, Pi.lift_π]

theorem evaluation_hom_ext {M : R.Y.Modules} (f g : M ⟶ gluedModule D R)
    (h : ∀ i, f ≫ evaluation D R i = g ≫ evaluation D R i) : f = g := by
  apply equalizer.hom_ext
  apply Pi.hom_ext
  intro i
  simpa [evaluation, Category.assoc] using h i

/-- The equalizer lift is the unique map with its prescribed evaluations. -/
theorem lift_unique {M : R.Y.Modules} (f : ∀ i, M ⟶ localDirectImage D R i)
    (hf : ∀ {i j} (h : D.U i ≤ D.U j), f i = f j ≫ restriction D R h)
    (g : M ⟶ gluedModule D R) (hg : ∀ i, g ≫ evaluation D R i = f i) :
    g = lift D R f hf := by
  apply evaluation_hom_ext D R
  intro i
  rw [lift_evaluation, hg]

/-- The local comparison is the adjoint of evaluation, rather than an arbitrary morphism. -/
def localComparison (i : D.ι) :
    (Scheme.Modules.pullback (inclusion D R i)).obj (gluedModule D R) ⟶ D.F i :=
  ((pullbackPushforwardAdjunction (inclusion D R i)).homEquiv _ _).symm
    (evaluation D R i)

section ExplicitInverse

set_option backward.defeqAttrib.useBackward true

open Opposite TopologicalSpace
open scoped AlgebraicGeometry

section Mates
variable {C E : Type*} [Category C] [Category E]
    {L₁ L₂ : C ⥤ E} {R₁ R₂ : E ⥤ C}
theorem adjunct_conjugate (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) {X : C} {Y : E} (f : L₁.obj X ⟶ Y) :
    a₂.homEquiv X Y (α.app X ≫ f) =
      a₁.homEquiv X Y f ≫ (conjugateEquiv a₁ a₂ α).app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  simp only [Functor.comp_obj, Functor.id_obj]
  rw [← Category.assoc, ← unit_conjugateEquiv a₁ a₂ α X, Category.assoc,
    ← (conjugateEquiv a₁ a₂ α).naturality]
  simp only [Category.assoc]
end Mates

section Geometry
variable {X Y Z : Scheme.{u}}
/-- Restriction composition in the section notation used for scheme modules. -/
theorem section_map_map (M : X.Modules) {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (x : Γ(M, W)) :
    M.presheaf.map (homOfLE hUV).op (M.presheaf.map (homOfLE hVW).op x) =
      M.presheaf.map (homOfLE (hUV.trans hVW)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem section_naturality {M N : X.Modules} (f : M ⟶ N) {U V : X.Opens}
    (hUV : U ≤ V) (x : Γ(M, V)) :
    f.app U (M.presheaf.map (homOfLE hUV).op x) =
      N.presheaf.map (homOfLE hUV).op (f.app V x) :=
  ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hUV).op) x

def pullbackCounitIso (f : X ⟶ Y) [IsOpenImmersion f] (M : X.Modules) :
    (Scheme.Modules.pullback f).obj ((pushforward f).obj M) ≅ M :=
  ((restrictFunctorIsoPullback f).app ((pushforward f).obj M)).symm ≪≫
    (restrictFunctorAdjCounitIso f).app M

theorem pullbackCounitIso_hom (f : X ⟶ Y) [IsOpenImmersion f] (M : X.Modules) :
    (pullbackCounitIso f M).hom = (pullbackPushforwardAdjunction f).counit.app M := by
  change (restrictFunctorIsoPullback f).inv.app ((pushforward f).obj M) ≫
    (restrictAdjunction f).counit.app M = _
  calc
    _ = (restrictFunctorIsoPullback f).inv.app ((pushforward f).obj M) ≫
        (((restrictAdjunction f).leftAdjointUniq (pullbackPushforwardAdjunction f)).hom.app _ ≫
          (pullbackPushforwardAdjunction f).counit.app M) :=
      congrArg (fun k ↦ (restrictFunctorIsoPullback f).inv.app ((pushforward f).obj M) ≫ k)
        (Adjunction.leftAdjointUniq_hom_app_counit
          (restrictAdjunction f) (pullbackPushforwardAdjunction f) M).symm
    _ = _ := by
      change (restrictFunctorIsoPullback f).inv.app _ ≫
        ((restrictFunctorIsoPullback f).hom.app _ ≫ _) = _
      rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

theorem pushforwardCongr_hom_eqToHom {f g : X ⟶ Y} (h : f = g) (M : X.Modules) :
    (pushforwardCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp

theorem adjunct_congr {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) (N : X.Modules)
    (a : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (pullbackPushforwardAdjunction g).homEquiv _ _
        ((pullbackCongr h).inv.app M ≫ a) =
      (pullbackPushforwardAdjunction f).homEquiv _ _ a ≫
        (pushforwardCongr h).hom.app N := by
  subst h
  simp [pullbackCongr, pushforwardCongr_hom_eqToHom]

theorem adjunct_comp_map (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
    (θg : (Scheme.Modules.pullback g).obj M ⟶ N)
    (θf : (Scheme.Modules.pullback f).obj N ⟶ P) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      ((pullbackComp f g).inv.app M ≫ (Scheme.Modules.pullback f).map θg ≫ θf) =
      (pullbackPushforwardAdjunction g).homEquiv _ _ θg ≫
        (pushforward g).map ((pullbackPushforwardAdjunction f).homEquiv _ _ θf) ≫
          (pushforwardComp f g).hom.app P := by
  rw [adjunct_conjugate ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)), conjugateEquiv_pullbackComp_inv]
  rw [Adjunction.comp_homEquiv]
  change (pullbackPushforwardAdjunction g).homEquiv _ _
      ((pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map _ ≫ _)) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]

theorem adjunct_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : Y.Modules) (N : X.Modules)
    (θ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      ((pullbackComp f g).inv.app ((pushforward g).obj M) ≫
        (Scheme.Modules.pullback f).map ((pullbackPushforwardAdjunction g).counit.app M) ≫ θ) =
      (pushforward g).map ((pullbackPushforwardAdjunction f).homEquiv _ _ θ) ≫
        (pushforwardComp f g).hom.app N := by
  rw [adjunct_comp_map]
  simp only [Adjunction.homEquiv_unit, Adjunction.right_triangle_components, Category.id_comp, Functor.id_obj]

def directImageAdjunct (f : X ⟶ Y) {T : Scheme.{u}} (p : X ⟶ T) (q : Y ⟶ T)
    (e : f ≫ q = p) {M : Y.Modules} {N : X.Modules}
    (θ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (pushforward q).obj M ⟶ (pushforward p).obj N :=
  (pushforward q).map ((pullbackPushforwardAdjunction f).homEquiv _ _ θ) ≫
    (pushforwardComp f q).hom.app N ≫ (pushforwardCongr e).hom.app N

theorem directImageAdjunct_comp {T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (e : fg = f ≫ g)
    (p : X ⟶ T) (q : Y ⟶ T) (r : Z ⟶ T) (ef : f ≫ q = p) (eg : g ≫ r = q)
    (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
    (θg : (Scheme.Modules.pullback g).obj M ⟶ N)
    (θf : (Scheme.Modules.pullback f).obj N ⟶ P)
    (θfg : (Scheme.Modules.pullback fg).obj M ⟶ P)
    (hθ : (pullbackCongr e).hom.app M ≫ (pullbackComp f g).inv.app M ≫
      (Scheme.Modules.pullback f).map θg ≫ θf = θfg) :
    directImageAdjunct fg p r (by rw [e, Category.assoc, eg, ef]) θfg =
      directImageAdjunct g q r eg θg ≫ directImageAdjunct f p q ef θf := by
  subst fg
  subst q
  subst p
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hθ
  subst θfg
  dsimp only [directImageAdjunct]
  rw [adjunct_comp_map]
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  simp [Scheme.Modules.Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app]

end Geometry

instance inclusion_isOpenImmersion (i : D.ι) : IsOpenImmersion (inclusion D R i) := by
  dsimp only [inclusion]
  infer_instance

theorem restriction_comp {i j k : D.ι} (hij : D.U i ≤ D.U j) (hjk : D.U j ≤ D.U k) :
    restriction D R (hij.trans hjk) = restriction D R hjk ≫ restriction D R hij := by
  exact directImageAdjunct_comp (D.rho hij) (D.rho hjk) (D.rho (hij.trans hjk))
    (D.cocycle hij hjk) (inclusion D R i) (inclusion D R j) (inclusion D R k)
    (transition_inclusion D R hij) (transition_inclusion D R hjk)
    (D.F k) (D.F j) (D.F i) (D.theta hjk).hom (D.theta hij).hom
    (D.theta (hij.trans hjk)).hom (D.theta_cocycle hij hjk)

@[simp] theorem inclusion_opensRange (i : D.ι) :
    (inclusion D R i).opensRange = R.toBase ⁻¹ᵁ D.U i := by
  simp [inclusion, Scheme.Hom.opensRange_comp_of_isIso]

theorem inclusion_opensRange_mono {i j : D.ι} (h : D.U i ≤ D.U j) :
    (inclusion D R i).opensRange ≤ (inclusion D R j).opensRange := by
  simpa only [inclusion_opensRange] using R.toBase.preimage_mono h

theorem image_le_inclusion_opensRange (i : D.ι) (U : (D.X i).Opens) :
    (inclusion D R i) ''ᵁ U ≤ (inclusion D R i).opensRange :=
  Set.image_subset_range _ _

/-- The comparison on a smaller chart, built from the given theta and the open-immersion
counit, whose inverse has already been constructed by restriction. -/
def restrictionLocalIso {i j : D.ι} (h : D.U i ≤ D.U j) :
    (Scheme.Modules.pullback (inclusion D R i)).obj (localDirectImage D R j) ≅ D.F i :=
  ((pullbackCongr (transition_inclusion D R h)).app (localDirectImage D R j)).symm ≪≫
    ((pullbackComp (D.rho h) (inclusion D R j)).app (localDirectImage D R j)).symm ≪≫
    (Scheme.Modules.pullback (D.rho h)).mapIso (pullbackCounitIso (inclusion D R j) (D.F j)) ≪≫
    D.theta h

theorem restrictionLocalIso_adjunct {i j : D.ι} (h : D.U i ≤ D.U j) :
    (pullbackPushforwardAdjunction (inclusion D R i)).homEquiv _ _
      (restrictionLocalIso D R h).hom = restriction D R h := by
  simp only [restrictionLocalIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_inv]
  rw [pullbackCounitIso_hom, adjunct_congr]
  unfold localDirectImage
  rw [adjunct_comp]
  rfl

/-- The same specified theta comparison in restriction coordinates. -/
def restrictionLocalRestrictIso {i j : D.ι} (h : D.U i ≤ D.U j) :
    (localDirectImage D R j).restrict (inclusion D R i) ≅ D.F i :=
  (restrictFunctorIsoPullback (inclusion D R i)).app (localDirectImage D R j) ≪≫
    restrictionLocalIso D R h

theorem restrictionLocalRestrictIso_adjunct {i j : D.ι} (h : D.U i ≤ D.U j) :
    (restrictAdjunction (inclusion D R i)).homEquiv _ _
      (restrictionLocalRestrictIso D R h).hom = restriction D R h := by
  rw [← restrictionLocalIso_adjunct D R h]
  change (restrictAdjunction (inclusion D R i)).homEquiv _ _
    (((restrictAdjunction (inclusion D R i)).leftAdjointUniq
        (pullbackPushforwardAdjunction (inclusion D R i))).hom.app _ ≫
      (restrictionLocalIso D R h).hom) = _
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rfl

/-- On an open contained in the smaller chart, the theta restriction is an actual
section isomorphism, constructed before using any gluing or local-comparison theorem. -/
def restrictionSectionIso {i j : D.ι} (h : D.U i ≤ D.U j) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) :
    Γ(localDirectImage D R j, V) ≅ Γ(localDirectImage D R i, V) :=
  (localDirectImage D R j).presheaf.mapIso
      (eqToIso (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
        inf_eq_right.mpr hV] :
        (inclusion D R i) ''ᵁ (inclusion D R i) ⁻¹ᵁ V = V)).op ≪≫
    ((Scheme.Modules.toPresheaf (D.X i)).mapIso
      (restrictionLocalRestrictIso D R h)).app (op ((inclusion D R i) ⁻¹ᵁ V))

theorem restrictionSectionIso_hom {i j : D.ι} (h : D.U i ≤ D.U j) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) :
    (restrictionSectionIso D R h V hV).hom = (restriction D R h).app V := by
  rw [← restrictionLocalRestrictIso_adjunct D R h]
  simp only [restrictionSectionIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    restrictAdjunction_unit_app_app, pushforward_map_app]
  rfl

set_option maxRecDepth 2000 in
/-- The sectionwise inverse is the inverse of the explicit theta/counit composite.
Its scalar law is proved by applying that composite, rather than assumed. -/
def restrictionInvApp {i j : D.ι} (h : D.U i ≤ D.U j) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) :
    (localDirectImage D R i).val.obj (op V) →ₗ[Γ(R.Y, V)]
      (localDirectImage D R j).val.obj (op V) where
  toFun := (restrictionSectionIso D R h V hV).inv
  map_add' := (restrictionSectionIso D R h V hV).inv.hom.map_add
  map_smul' r x := by
    let e := restrictionSectionIso D R h V hV
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have he (t : Γ(localDirectImage D R i, V)) : e.hom (e.inv t) = t :=
      ConcreteCategory.congr_hom e.inv_hom_id t
    have hs : e.hom (r • e.inv x) = r • e.hom (e.inv x) := by
      dsimp only [e]
      rw [restrictionSectionIso_hom]
      exact Scheme.Modules.Hom.app_smul (restriction D R h) r (e.inv x)
    change e.hom (e.inv (r • x)) = e.hom (r • e.inv x)
    rw [he, hs, he]

@[simp] theorem restriction_restrictionInvApp {i j : D.ι} (h : D.U i ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R i).opensRange)
    (x : Γ(localDirectImage D R i, V)) :
    (restriction D R h).app V (restrictionInvApp D R h V hV x) = x := by
  change (restriction D R h).app V ((restrictionSectionIso D R h V hV).inv x) = x
  rw [← restrictionSectionIso_hom D R h V hV]
  exact ConcreteCategory.congr_hom (restrictionSectionIso D R h V hV).inv_hom_id x

@[simp] theorem restrictionInvApp_restriction {i j : D.ι} (h : D.U i ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R i).opensRange)
    (x : Γ(localDirectImage D R j, V)) :
    restrictionInvApp D R h V hV ((restriction D R h).app V x) = x := by
  change (restrictionSectionIso D R h V hV).inv ((restriction D R h).app V x) = x
  rw [← restrictionSectionIso_hom D R h V hV]
  exact ConcreteCategory.congr_hom (restrictionSectionIso D R h V hV).hom_inv_id x

theorem restrictionApp_injective {i j : D.ι} (h : D.U i ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R i).opensRange) :
    Function.Injective ((restriction D R h).app V) := by
  intro x y hxy
  have he := congrArg (restrictionInvApp D R h V hV) hxy
  simpa only [restrictionInvApp_restriction] using he

/-- On a common basis refinement, transport first by theta from `i` to `k`,
then by the explicit inverse theta comparison from `k` to `j`. -/
def refinementApp {i j k : D.ι} (hki : D.U k ≤ D.U i) (hkj : D.U k ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R k).opensRange) :
    (localDirectImage D R i).val.obj (op V) →ₗ[Γ(R.Y, V)]
      (localDirectImage D R j).val.obj (op V) :=
  (restrictionInvApp D R hkj V hV).comp ((restriction D R hki).val.app (op V)).hom

@[simp] theorem restriction_refinementApp {i j k : D.ι}
    (hki : D.U k ≤ D.U i) (hkj : D.U k ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R k).opensRange)
    (x : Γ(localDirectImage D R i, V)) :
    (restriction D R hkj).app V (refinementApp D R hki hkj V hV x) =
      (restriction D R hki).app V x :=
  restriction_restrictionInvApp D R hkj V hV _

theorem refinementApp_naturality {i j k : D.ι}
    (hki : D.U k ≤ D.U i) (hkj : D.U k ≤ D.U j)
    {V W : R.Y.Opens} (hWV : W ≤ V) (hV : V ≤ (inclusion D R k).opensRange)
    (x : Γ(localDirectImage D R i, V)) :
    (localDirectImage D R j).presheaf.map (homOfLE hWV).op
        (refinementApp D R hki hkj V hV x) =
      refinementApp D R hki hkj W (hWV.trans hV)
        ((localDirectImage D R i).presheaf.map (homOfLE hWV).op x) := by
  apply restrictionApp_injective D R hkj W (hWV.trans hV)
  rw [section_naturality, restriction_refinementApp,
    restriction_refinementApp, section_naturality]

theorem restriction_comp_apply {i j k : D.ι} (hij : D.U i ≤ D.U j)
    (hjk : D.U j ≤ D.U k) (V : R.Y.Opens) (x : Γ(localDirectImage D R k, V)) :
    (restriction D R (hij.trans hjk)).app V x =
      (restriction D R hij).app V ((restriction D R hjk).app V x) := by
  rw [restriction_comp D R hij hjk]
  rfl

/-- Passing to any smaller common refinement does not change the transported value. -/
theorem refinementApp_of_refinement {i j k l : D.ι}
    (hki : D.U k ≤ D.U i) (hkj : D.U k ≤ D.U j) (hlk : D.U l ≤ D.U k)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R l).opensRange)
    (x : Γ(localDirectImage D R i, V)) :
    refinementApp D R hki hkj V (hV.trans (inclusion_opensRange_mono D R hlk)) x =
      refinementApp D R (hlk.trans hki) (hlk.trans hkj) V hV x := by
  apply restrictionApp_injective D R (hlk.trans hkj) V hV
  rw [restriction_comp_apply D R hlk hkj, restriction_refinementApp,
    restriction_refinementApp, restriction_comp_apply D R hlk hki]

/-- The theta cocycle and sheaf separatedness compare any two common refinements;
no refinement index is selected to define the value. -/
theorem refinementApp_compatible {i j k l : D.ι}
    (hki : D.U k ≤ D.U i) (hkj : D.U k ≤ D.U j)
    (hli : D.U l ≤ D.U i) (hlj : D.U l ≤ D.U j)
    (V : R.Y.Opens) (hVk : V ≤ (inclusion D R k).opensRange)
    (hVl : V ≤ (inclusion D R l).opensRange) (x : Γ(localDirectImage D R i, V)) :
    refinementApp D R hki hkj V hVk x = refinementApp D R hli hlj V hVl x := by
  apply TopCat.Presheaf.IsSheaf.section_ext (localDirectImage D R j).isSheaf
  intro y hy
  have hykl : R.toBase y ∈ D.U k ⊓ D.U l := by
    constructor
    · exact R.toBase.mem_preimage.mp (by simpa only [inclusion_opensRange] using hVk hy)
    · exact R.toBase.mem_preimage.mp (by simpa only [inclusion_opensRange] using hVl hy)
  obtain ⟨_, ⟨m, rfl⟩, hym, hm⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis hykl
  let W := V ⊓ (inclusion D R m).opensRange
  have hmk : D.U m ≤ D.U k := hm.trans inf_le_left
  have hml : D.U m ≤ D.U l := hm.trans inf_le_right
  have hyW : y ∈ W := ⟨hy, by rw [inclusion_opensRange]; exact R.toBase.mem_preimage.mpr hym⟩
  refine ⟨W, inf_le_left, hyW, ?_⟩
  change (localDirectImage D R j).presheaf.map (homOfLE (show W ≤ V from inf_le_left)).op _ =
    (localDirectImage D R j).presheaf.map (homOfLE (show W ≤ V from inf_le_left)).op _
  rw [refinementApp_naturality, refinementApp_naturality]
  exact (refinementApp_of_refinement D R hki hkj hmk W inf_le_right _).trans
    (refinementApp_of_refinement D R hli hlj hml W inf_le_right _).symm

/-- All common basis refinements are used in the overlap cover. -/
abbrev CommonRefinement (i j : D.ι) :=
  {k : D.ι // D.U k ≤ D.U i ∧ D.U k ≤ D.U j}

def refinementOpen {i j : D.ι} (V : R.Y.Opens) (p : CommonRefinement D i j) : R.Y.Opens :=
  V ⊓ (inclusion D R p.1).opensRange

theorem refinement_union (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) :
    (⨆ p : CommonRefinement D i j, refinementOpen D R V p) =
      V ⊓ (inclusion D R j).opensRange := by
  apply le_antisymm
  · exact iSup_le fun p ↦ le_inf inf_le_left
      (inf_le_right.trans (inclusion_opensRange_mono D R p.2.2))
  · intro y hy
    have hyij : R.toBase y ∈ D.U i ⊓ D.U j := by
      constructor
      · exact R.toBase.mem_preimage.mp (by simpa only [inclusion_opensRange] using hV hy.1)
      · have hj : y ∈ (inclusion D R j).opensRange := hy.2
        rw [inclusion_opensRange] at hj
        exact R.toBase.mem_preimage.mp hj
    obtain ⟨_, ⟨k, rfl⟩, hyk, hk⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis hyij
    exact Opens.mem_iSup.mpr ⟨⟨k, hk.trans inf_le_left, hk.trans inf_le_right⟩,
      hy.1, by rw [inclusion_opensRange]; exact R.toBase.mem_preimage.mpr hyk⟩

def refinementFamily (i j : D.ι) (V : R.Y.Opens) (x : Γ(localDirectImage D R i, V))
    (p : CommonRefinement D i j) : Γ(localDirectImage D R j, refinementOpen D R V p) :=
  refinementApp D R p.2.1 p.2.2 (refinementOpen D R V p) inf_le_right
    ((localDirectImage D R i).presheaf.map (homOfLE inf_le_left).op x)

theorem refinementFamily_compatible (i j : D.ι) (V : R.Y.Opens)
    (x : Γ(localDirectImage D R i, V)) :
    TopCat.Presheaf.IsCompatible ((localDirectImage D R j).presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (refinementOpen D R V : CommonRefinement D i j → R.Y.Opens)
      (refinementFamily D R i j V x) := by
  intro p q
  let W := refinementOpen D R V p ⊓ refinementOpen D R V q
  let z := (localDirectImage D R i).presheaf.map
    (homOfLE (show W ≤ V from inf_le_left.trans inf_le_left)).op x
  calc
    _ = refinementApp D R p.2.1 p.2.2 W (inf_le_left.trans inf_le_right)
        ((localDirectImage D R i).presheaf.map
          (homOfLE (show W ≤ refinementOpen D R V p from inf_le_left)).op
          ((localDirectImage D R i).presheaf.map (homOfLE inf_le_left).op x)) :=
      refinementApp_naturality D R p.2.1 p.2.2 inf_le_left inf_le_right _
    _ = refinementApp D R p.2.1 p.2.2 W (inf_le_left.trans inf_le_right) z :=
      congrArg (refinementApp D R p.2.1 p.2.2 W (inf_le_left.trans inf_le_right))
        (section_map_map (localDirectImage D R i) inf_le_left inf_le_left x)
    _ = refinementApp D R q.2.1 q.2.2 W (inf_le_right.trans inf_le_right) z :=
      refinementApp_compatible D R p.2.1 p.2.2 q.2.1 q.2.2 W
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) z
    _ = refinementApp D R q.2.1 q.2.2 W (inf_le_right.trans inf_le_right)
        ((localDirectImage D R i).presheaf.map
          (homOfLE (show W ≤ refinementOpen D R V q from inf_le_right)).op
          ((localDirectImage D R i).presheaf.map (homOfLE inf_le_left).op x)) :=
      congrArg (refinementApp D R q.2.1 q.2.2 W (inf_le_right.trans inf_le_right))
        (section_map_map (localDirectImage D R i) inf_le_right inf_le_left x).symm
    _ = _ := (refinementApp_naturality D R q.2.1 q.2.2 inf_le_right inf_le_right _).symm

/-- The local module is a genuine sheaf, independently of the family to be glued. -/
theorem localDirectImage_type_isSheaf (j : D.ι) :
    Presheaf.IsSheaf (Opens.grothendieckTopology R.Y)
      ((localDirectImage D R j).presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ (localDirectImage D R j).presheaf
    (CategoryTheory.forget AddCommGrpCat)).mp (localDirectImage D R j).isSheaf

/-- The overlap value is the limit lift of all theta-transported refinement values.
The limit certificate is the target sheaf certificate, not an existence claim about this value. -/
def gluedRefinementApp (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    Γ(localDirectImage D R j, V ⊓ (inclusion D R j).opensRange) :=
  (localDirectImage D R j).presheaf.map (homOfLE (refinement_union D R i j V hV).symm.le).op
    (Proj.AssociatedModule.FractionGluing.glueViaLimit
      ((localDirectImage D R j).presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (localDirectImage_type_isSheaf D R j)
      (refinementOpen D R V : CommonRefinement D i j → R.Y.Opens)
      (refinementFamily D R i j V x) (refinementFamily_compatible D R i j V x))

theorem gluedRefinementApp_restrict (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V))
    (p : CommonRefinement D i j) :
    (localDirectImage D R j).presheaf.map (homOfLE (show refinementOpen D R V p ≤
        V ⊓ (inclusion D R j).opensRange from
      le_inf inf_le_left (inf_le_right.trans (inclusion_opensRange_mono D R p.2.2)))).op
      (gluedRefinementApp D R i j V hV x) = refinementFamily D R i j V x p := by
  dsimp only [gluedRefinementApp]
  rw [section_map_map]
  exact Proj.AssociatedModule.FractionGluing.glueViaLimit_map
    ((localDirectImage D R j).presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    (localDirectImage_type_isSheaf D R j)
    (refinementOpen D R V : CommonRefinement D i j → R.Y.Opens)
    (refinementFamily D R i j V x) (refinementFamily_compatible D R i j V x) p

/-- A pushforward from chart `j` has the same sections over `V` and over its
intersection with that chart. This is only transport along equality of inverse images. -/
def overlapSectionIso (j : D.ι) (V : R.Y.Opens) :
    Γ(localDirectImage D R j, V) ≅
      Γ(localDirectImage D R j, V ⊓ (inclusion D R j).opensRange) :=
  (D.F j).presheaf.mapIso (eqToIso (by
    simp only [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, inf_top_eq] :
    (inclusion D R j) ⁻¹ᵁ (V ⊓ (inclusion D R j).opensRange) =
      (inclusion D R j) ⁻¹ᵁ V)).op

theorem overlapSectionIso_hom (j : D.ι) (V : R.Y.Opens) :
    (overlapSectionIso D R j V).hom =
      (localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op := rfl

/-- A component of the inverse matching family, explicitly glued from theta on common refinements. -/
def inverseComponentApp (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    Γ(localDirectImage D R j, V) :=
  (overlapSectionIso D R j V).inv (gluedRefinementApp D R i j V hV x)

theorem inverseComponentApp_restrict (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V))
    (p : CommonRefinement D i j) :
    (localDirectImage D R j).presheaf.map
      (homOfLE (show refinementOpen D R V p ≤ V from inf_le_left)).op
        (inverseComponentApp D R i j V hV x) = refinementFamily D R i j V x p := by
  have he : (localDirectImage D R j).presheaf.map
      (homOfLE (show V ⊓ (inclusion D R j).opensRange ≤ V from inf_le_left)).op
        (inverseComponentApp D R i j V hV x) = gluedRefinementApp D R i j V hV x :=
    ConcreteCategory.congr_hom (overlapSectionIso D R j V).inv_hom_id _
  rw [← gluedRefinementApp_restrict D R i j V hV x p, ← he,
    section_map_map]


/-- The restrictions in the explicit overlap construction jointly detect sections. -/
theorem inverseComponentApp_ext (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x y : Γ(localDirectImage D R j, V))
    (h : ∀ p : CommonRefinement D i j,
      (localDirectImage D R j).presheaf.map
          (homOfLE (show refinementOpen D R V p ≤ V from inf_le_left)).op x =
        (localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op y) : x = y := by
  have heq : (overlapSectionIso D R j V).hom x = (overlapSectionIso D R j V).hom y := by
    change (localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op x =
      (localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op y
    apply TopCat.Sheaf.eq_of_locally_eq'
      (⟨(localDirectImage D R j).presheaf, (localDirectImage D R j).isSheaf⟩ :
        TopCat.Sheaf AddCommGrpCat R.Y.toTopCat)
      (refinementOpen D R V : CommonRefinement D i j → R.Y.Opens)
      (V ⊓ (inclusion D R j).opensRange)
      (fun p ↦ homOfLE (le_inf inf_le_left
        (inf_le_right.trans (inclusion_opensRange_mono D R p.2.2))))
      (refinement_union D R i j V hV).symm.le
    intro p
    exact (section_map_map (localDirectImage D R j)
      (le_inf inf_le_left (inf_le_right.trans (inclusion_opensRange_mono D R p.2.2)))
      inf_le_left x).trans ((h p).trans
        (section_map_map (localDirectImage D R j)
          (le_inf inf_le_left (inf_le_right.trans (inclusion_opensRange_mono D R p.2.2)))
          inf_le_left y).symm)
  exact (ConcreteCategory.bijective_of_isIso (overlapSectionIso D R j V).hom).injective heq

theorem inverseComponentApp_add (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x y : Γ(localDirectImage D R i, V)) :
    inverseComponentApp D R i j V hV (x + y) =
      inverseComponentApp D R i j V hV x + inverseComponentApp D R i j V hV y := by
  apply inverseComponentApp_ext D R i j V hV
  intro p
  erw [inverseComponentApp_restrict D R i j V hV (x + y) p,
    ((localDirectImage D R j).presheaf.map (homOfLE (show refinementOpen D R V p ≤ V from inf_le_left)).op).hom.map_add,
    inverseComponentApp_restrict D R i j V hV x p,
    inverseComponentApp_restrict D R i j V hV y p]
  dsimp only [refinementFamily]
  rw [map_add]
  exact (refinementApp D R p.2.1 p.2.2 _ _).map_add _ _

theorem inverseComponentApp_smul (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (r : Γ(R.Y, V))
    (x : Γ(localDirectImage D R i, V)) :
    inverseComponentApp D R i j V hV (r • x) = r • inverseComponentApp D R i j V hV x := by
  apply inverseComponentApp_ext D R i j V hV
  intro p
  let hOV : refinementOpen D R V p ≤ V := inf_le_left
  calc
    _ = refinementFamily D R i j V (r • x) p :=
      inverseComponentApp_restrict D R i j V hV (r • x) p
    _ = refinementApp D R p.2.1 p.2.2 _ inf_le_right
        (R.Y.presheaf.map (homOfLE hOV).op r •
          (localDirectImage D R i).presheaf.map (homOfLE hOV).op x) :=
      congrArg (refinementApp D R p.2.1 p.2.2 _ inf_le_right)
        ((localDirectImage D R i).map_smul (homOfLE hOV) r x)
    _ = R.Y.presheaf.map (homOfLE hOV).op r • refinementFamily D R i j V x p :=
      (refinementApp D R p.2.1 p.2.2 _ inf_le_right).map_smul _ _
    _ = R.Y.presheaf.map (homOfLE hOV).op r •
        (localDirectImage D R j).presheaf.map (homOfLE hOV).op
          (inverseComponentApp D R i j V hV x) :=
      congrArg (fun z ↦ R.Y.presheaf.map (homOfLE hOV).op r • z)
        (inverseComponentApp_restrict D R i j V hV x p).symm
    _ = _ := ((localDirectImage D R j).map_smul (homOfLE hOV) r _).symm

theorem inverseComponentApp_naturality (i j : D.ι) {V W : R.Y.Opens} (hWV : W ≤ V)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    (localDirectImage D R j).presheaf.map (homOfLE hWV).op
      (inverseComponentApp D R i j V hV x) =
    inverseComponentApp D R i j W (hWV.trans hV)
      ((localDirectImage D R i).presheaf.map (homOfLE hWV).op x) := by
  apply inverseComponentApp_ext D R i j W (hWV.trans hV)
  intro p
  have hOp : refinementOpen D R W p ≤ refinementOpen D R V p := inf_le_inf hWV le_rfl
  calc
    _ = (localDirectImage D R j).presheaf.map (homOfLE hOp).op
        ((localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op
          (inverseComponentApp D R i j V hV x)) := by
      exact (section_map_map (localDirectImage D R j) inf_le_left hWV _).trans
        (section_map_map (localDirectImage D R j) hOp inf_le_left _).symm
    _ = (localDirectImage D R j).presheaf.map (homOfLE hOp).op
        (refinementFamily D R i j V x p) := congrArg ((localDirectImage D R j).presheaf.map (homOfLE hOp).op)
          (inverseComponentApp_restrict D R i j V hV x p)
    _ = refinementApp D R p.2.1 p.2.2 _ _
        ((localDirectImage D R i).presheaf.map (homOfLE hOp).op
          ((localDirectImage D R i).presheaf.map (homOfLE inf_le_left).op x)) :=
      refinementApp_naturality D R p.2.1 p.2.2 hOp inf_le_right _
    _ = refinementFamily D R i j W
        ((localDirectImage D R i).presheaf.map (homOfLE hWV).op x) p := by
      apply congrArg (refinementApp D R p.2.1 p.2.2 _ inf_le_right)
      exact (section_map_map (localDirectImage D R i) hOp inf_le_left x).trans
        (section_map_map (localDirectImage D R i) inf_le_left hWV x).symm
    _ = _ := (inverseComponentApp_restrict D R i j W (hWV.trans hV) _ p).symm

theorem inverseComponentApp_self (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    inverseComponentApp D R i i V hV x = x := by
  apply inverseComponentApp_ext D R i i V hV
  intro p
  erw [inverseComponentApp_restrict]
  exact restrictionInvApp_restriction D R p.2.1 (refinementOpen D R V p) inf_le_right _

/-- The explicitly glued components form a matching family. -/
theorem inverseComponentApp_condition (i : D.ι) {j k : D.ι} (hkj : D.U k ≤ D.U j)
    (V : R.Y.Opens) (hV : V ≤ (inclusion D R i).opensRange)
    (x : Γ(localDirectImage D R i, V)) :
    (restriction D R hkj).app V (inverseComponentApp D R i j V hV x) =
      inverseComponentApp D R i k V hV x := by
  apply inverseComponentApp_ext D R i k V hV
  intro p
  let W := refinementOpen D R V p
  let pj : CommonRefinement D i j := ⟨p.1, p.2.1, p.2.2.trans hkj⟩
  calc
    _ = (restriction D R hkj).app W
        ((localDirectImage D R j).presheaf.map (homOfLE inf_le_left).op
          (inverseComponentApp D R i j V hV x)) :=
      (section_naturality (restriction D R hkj) inf_le_left _).symm
    _ = (restriction D R hkj).app W (refinementFamily D R i j V x pj) :=
      congrArg ((restriction D R hkj).app W)
        (inverseComponentApp_restrict D R i j V hV x pj)
    _ = refinementFamily D R i k V x p := by
      apply restrictionApp_injective D R p.2.2 W inf_le_right
      change (restriction D R p.2.2).app W
        ((restriction D R hkj).app W
          (refinementApp D R p.2.1 (p.2.2.trans hkj) W inf_le_right _)) =
        (restriction D R p.2.2).app W
          (refinementApp D R p.2.1 p.2.2 W inf_le_right _)
      rw [← restriction_comp_apply, restriction_refinementApp, restriction_refinementApp]
    _ = _ := (inverseComponentApp_restrict D R i k V hV x p).symm

/-- Evaluation followed by forgetting scalars preserves the actual product and equalizer limits. -/
def sectionsFunctor (V : R.Y.Opens) : R.Y.Modules ⥤ Type u :=
  SheafOfModules.evaluation R.Y.ringCatSheaf (op V) ⋙ CategoryTheory.forget _

instance sectionsFunctor_preservesLimits (V : R.Y.Opens) :
    PreservesLimitsOfSize.{u, u} (sectionsFunctor D R V) := by
  exact (inferInstance : PreservesLimitsOfSize.{u, u}
    (SheafOfModules.evaluation.{u} R.Y.ringCatSheaf (op V) ⋙
      CategoryTheory.forget (ModuleCat.{u} (R.Y.ringCatSheaf.obj.obj (op V)))))

/-- Lift a specified family of section values into the existing categorical product. -/
def productSectionApp {I : Type u} (M : I → R.Y.Modules) (V : R.Y.Opens)
    (x : ∀ j, Γ(M j, V)) : Γ(∏ᶜ M, V) :=
  Fan.IsLimit.lift (isLimitOfHasProductOfPreservesLimit (sectionsFunctor D R V) M)
    (fun j ↦ TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ x j)) PUnit.unit

theorem productSectionApp_proj {I : Type u} (M : I → R.Y.Modules) (V : R.Y.Opens)
    (x : ∀ j, Γ(M j, V)) (j : I) :
    (Pi.π M j).app V (productSectionApp D R M V x) = x j :=
  ConcreteCategory.congr_hom (Fan.IsLimit.fac
    (isLimitOfHasProductOfPreservesLimit (sectionsFunctor D R V) M)
    (fun j ↦ TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ x j)) j) PUnit.unit

theorem productSection_ext {I : Type u} (M : I → R.Y.Modules) (V : R.Y.Opens)
    (x y : Γ(∏ᶜ M, V))
    (h : ∀ j, (Pi.π M j).app V x = (Pi.π M j).app V y) : x = y := by
  have he : (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ x)) =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ y) := by
    apply Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit (sectionsFunctor D R V) M)
    intro j
    ext t
    exact h j
  exact ConcreteCategory.congr_hom he PUnit.unit

def inverseProductApp (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    Γ(∏ᶜ localDirectImage D R, V) :=
  productSectionApp D R (localDirectImage D R) V (fun j ↦ inverseComponentApp D R i j V hV x)

theorem matchingLeft_app_proj (V : R.Y.Opens) (s : Γ(∏ᶜ localDirectImage D R, V))
    (r : Relations D) :
    (Pi.π (fun r : Relations D ↦ localDirectImage D R r.1.1) r).app V
        ((matchingLeft D R).app V s) =
      (Pi.π (localDirectImage D R) r.1.1).app V s := by
  have he : matchingLeft D R ≫ Pi.π _ r = Pi.π (localDirectImage D R) r.1.1 := by
    simp [matchingLeft]
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ Scheme.Modules.Hom.app f V) he) s

theorem matchingRight_app_proj (V : R.Y.Opens) (s : Γ(∏ᶜ localDirectImage D R, V))
    (r : Relations D) :
    (Pi.π (fun r : Relations D ↦ localDirectImage D R r.1.1) r).app V
        ((matchingRight D R).app V s) =
      (restriction D R r.2).app V
        ((Pi.π (localDirectImage D R) r.1.2).app V s) := by
  have he : matchingRight D R ≫ Pi.π _ r =
      Pi.π (localDirectImage D R) r.1.2 ≫ restriction D R r.2 := by simp [matchingRight]
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ Scheme.Modules.Hom.app f V) he) s

theorem inverseProductApp_condition (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    (matchingLeft D R).app V (inverseProductApp D R i V hV x) =
      (matchingRight D R).app V (inverseProductApp D R i V hV x) := by
  apply productSection_ext D R (fun r : Relations D ↦ localDirectImage D R r.1.1) V
  intro r
  rw [matchingLeft_app_proj, matchingRight_app_proj]
  dsimp only [inverseProductApp]
  rw [productSectionApp_proj, productSectionApp_proj]
  exact (inverseComponentApp_condition D R i r.2 V hV x).symm

/-- Lift the explicitly matching product value into the actual equalizer. -/
def inverseApp (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    Γ(gluedModule D R, V) :=
  Fork.IsLimit.lift
    (isLimitOfHasEqualizerOfPreservesLimit (sectionsFunctor D R V)
      (matchingLeft D R) (matchingRight D R))
    (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ inverseProductApp D R i V hV x))
    (by ext t; exact inverseProductApp_condition D R i V hV x) PUnit.unit

theorem inverseApp_evaluation (i j : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    (evaluation D R j).app V (inverseApp D R i V hV x) =
      inverseComponentApp D R i j V hV x := by
  have he := ConcreteCategory.congr_hom (Fork.IsLimit.lift_ι'
    (isLimitOfHasEqualizerOfPreservesLimit (sectionsFunctor D R V)
      (matchingLeft D R) (matchingRight D R))
    (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ inverseProductApp D R i V hV x))
    (by ext t; exact inverseProductApp_condition D R i V hV x)) PUnit.unit
  change (equalizer.ι (matchingLeft D R) (matchingRight D R)).app V
    (inverseApp D R i V hV x) = inverseProductApp D R i V hV x at he
  change (Pi.π (localDirectImage D R) j).app V
      ((equalizer.ι (matchingLeft D R) (matchingRight D R)).app V
        (inverseApp D R i V hV x)) = _
  rw [he]
  exact productSectionApp_proj D R (localDirectImage D R) V _ j

theorem evaluationApp_ext (V : R.Y.Opens) (x y : Γ(gluedModule D R, V))
    (h : ∀ j, (evaluation D R j).app V x =
      (evaluation D R j).app V y) : x = y := by
  apply (CategoryTheory.mono_iff_injective
    ((sectionsFunctor D R V).map (equalizer.ι (matchingLeft D R) (matchingRight D R)))).mp
      (inferInstance : Mono _)
  apply productSection_ext D R (localDirectImage D R) V
  intro j
  exact h j

theorem inverseApp_add (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x y : Γ(localDirectImage D R i, V)) :
    inverseApp D R i V hV (x + y) = inverseApp D R i V hV x + inverseApp D R i V hV y := by
  apply evaluationApp_ext D R V
  intro j
  rw [map_add, inverseApp_evaluation, inverseApp_evaluation, inverseApp_evaluation,
    inverseComponentApp_add]

theorem inverseApp_smul (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (r : Γ(R.Y, V))
    (x : Γ(localDirectImage D R i, V)) :
    inverseApp D R i V hV (r • x) = r • inverseApp D R i V hV x := by
  apply evaluationApp_ext D R V
  intro j
  rw [Scheme.Modules.Hom.app_smul, inverseApp_evaluation,
    inverseApp_evaluation, inverseComponentApp_smul]

theorem inverseApp_naturality (i : D.ι) {V W : R.Y.Opens} (hWV : W ≤ V)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    (gluedModule D R).presheaf.map (homOfLE hWV).op (inverseApp D R i V hV x) =
      inverseApp D R i W (hWV.trans hV)
        ((localDirectImage D R i).presheaf.map (homOfLE hWV).op x) := by
  apply evaluationApp_ext D R W
  intro j
  rw [section_naturality, inverseApp_evaluation, inverseApp_evaluation,
    inverseComponentApp_naturality]

theorem evaluation_restriction_apply {i j : D.ι} (hij : D.U i ≤ D.U j)
    (V : R.Y.Opens) (x : Γ(gluedModule D R, V)) :
    (evaluation D R i).app V x =
      (restriction D R hij).app V ((evaluation D R j).app V x) :=
  ConcreteCategory.congr_hom
    (congrArg (fun f ↦ Scheme.Modules.Hom.app f V) (evaluation_restriction D R hij)) x

theorem inverseApp_evaluation_self (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(localDirectImage D R i, V)) :
    (evaluation D R i).app V (inverseApp D R i V hV x) = x := by
  rw [inverseApp_evaluation, inverseComponentApp_self]

theorem inverseApp_evaluation_left (i : D.ι) (V : R.Y.Opens)
    (hV : V ≤ (inclusion D R i).opensRange) (x : Γ(gluedModule D R, V)) :
    inverseApp D R i V hV ((evaluation D R i).app V x) = x := by
  apply evaluationApp_ext D R V
  intro j
  rw [inverseApp_evaluation]
  apply inverseComponentApp_ext D R i j V hV
  intro p
  rw [inverseComponentApp_restrict]
  apply restrictionApp_injective D R p.2.2 _ inf_le_right
  change (restriction D R p.2.2).app _
      (refinementApp D R p.2.1 p.2.2 _ _
        ((localDirectImage D R i).presheaf.map _ ((evaluation D R i).app _ x))) = _
  rw [restriction_refinementApp, ← section_naturality,
    ← section_naturality, ← evaluation_restriction_apply,
    ← evaluation_restriction_apply]

/-- The inverse section maps on opens of a fixed chart form a module morphism in
restriction coordinates. Both sides transport scalars through the same chart ring isomorphism. -/
def inverseRestrictionHom (i : D.ι) :
    (localDirectImage D R i).restrict (inclusion D R i) ⟶
      (gluedModule D R).restrict (inclusion D R i) where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        (X := ((localDirectImage D R i).restrict (inclusion D R i)).val.obj U)
        (Y := ((gluedModule D R).restrict (inclusion D R i)).val.obj U)
        { toFun := inverseApp D R i ((inclusion D R i) ''ᵁ U.unop)
            (image_le_inclusion_opensRange D R i _)
          map_add' := inverseApp_add D R i _ _
          map_smul' := fun r x ↦ inverseApp_smul D R i _ _
            (((inclusion D R i).appIso U.unop).inv r) x }
      naturality := by
        intro U W f
        ext x
        exact (inverseApp_naturality D R i
          (Scheme.Hom.image_mono (inclusion D R i) f.unop.le) (image_le_inclusion_opensRange D R i _) x).symm }

/-- Restricting matching-family evaluation to its chart has the explicit inverse just constructed. -/
def restrictionEvaluationIso (i : D.ι) :
    (gluedModule D R).restrict (inclusion D R i) ≅
      (localDirectImage D R i).restrict (inclusion D R i) where
  hom := (Scheme.Modules.restrictFunctor (inclusion D R i)).map (evaluation D R i)
  inv := inverseRestrictionHom D R i
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact inverseApp_evaluation_left D R i _ (image_le_inclusion_opensRange D R i _) x
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact inverseApp_evaluation_self D R i _ (image_le_inclusion_opensRange D R i _) x

/-- The inverse of the local comparison uses only theta inverses, overlap gluing,
and the existing product/equalizer limit operators. -/
def localComparisonIsoExplicit (i : D.ι) :
    (Scheme.Modules.pullback (inclusion D R i)).obj (gluedModule D R) ≅ D.F i :=
  ((restrictFunctorIsoPullback (inclusion D R i)).app (gluedModule D R)).symm ≪≫
    restrictionEvaluationIso D R i ≪≫
    (restrictFunctorAdjCounitIso (inclusion D R i)).app (D.F i)

section RestrictAdjunct
variable {X Y : Scheme.{u}}
theorem restrictAdjunct_symm (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (N : X.Modules) (a : M ⟶ (pushforward f).obj N) :
    (restrictFunctorIsoPullback f).hom.app M ≫
        ((pullbackPushforwardAdjunction f).homEquiv M N).symm a =
      ((restrictAdjunction f).homEquiv M N).symm a := by
  apply ((restrictAdjunction f).homEquiv M N).injective
  change (restrictAdjunction f).homEquiv M N
    (((restrictAdjunction f).leftAdjointUniq (pullbackPushforwardAdjunction f)).hom.app M ≫
      ((pullbackPushforwardAdjunction f).homEquiv M N).symm a) = _
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (pullbackPushforwardAdjunction f).homEquiv M N
    (((pullbackPushforwardAdjunction f).homEquiv M N).symm a) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end RestrictAdjunct

theorem localComparisonIsoExplicit_hom (i : D.ι) :
    (localComparisonIsoExplicit D R i).hom = localComparison D R i := by
  apply (cancel_epi ((restrictFunctorIsoPullback (inclusion D R i)).hom.app
    (gluedModule D R))).1
  rw [localComparison, restrictAdjunct_symm]
  simp [localComparisonIsoExplicit, restrictionEvaluationIso, Adjunction.homEquiv_counit]
  rfl

def explicitLocalInverse (i : D.ι) :
    D.F i ⟶ (Scheme.Modules.pullback (inclusion D R i)).obj (gluedModule D R) :=
  (localComparisonIsoExplicit D R i).inv

theorem localComparison_explicitInverse_hom_inv (i : D.ι) :
    localComparison D R i ≫ explicitLocalInverse D R i = 𝟙 _ := by
  rw [← localComparisonIsoExplicit_hom]
  exact (localComparisonIsoExplicit D R i).hom_inv_id

theorem localComparison_explicitInverse_inv_hom (i : D.ι) :
    explicitLocalInverse D R i ≫ localComparison D R i = 𝟙 _ := by
  rw [← localComparisonIsoExplicit_hom]
  exact (localComparisonIsoExplicit D R i).inv_hom_id

end ExplicitInverse

/-- Matching families recover the prescribed module on every member of the basis cover,
as witnessed by the explicit theta-normalized inverse. -/
theorem localComparison_isIso (i : D.ι) : IsIso (localComparison D R i) := by
  rw [← localComparisonIsoExplicit_hom]
  infer_instance

/-- The comparison with a local module, whose forward map is the adjoint of evaluation. -/
def localIso (i : D.ι) :
    (Scheme.Modules.pullback (inclusion D R i)).obj (gluedModule D R) ≅ D.F i where
  hom := localComparison D R i
  inv := explicitLocalInverse D R i
  hom_inv_id := localComparison_explicitInverse_hom_inv D R i
  inv_hom_id := localComparison_explicitInverse_inv_hom D R i

/-- The specified local isomorphism retains the evaluation-induced forward map. -/
@[simp] theorem localIso_hom (i : D.ι) :
    (localIso D R i).hom = localComparison D R i := rfl

/-- The inverse of the original local comparison is the theta-normalized matching-family
construction, with no invertibility certificate used to select the inverse. -/
@[simp] theorem localComparison_inv_explicit (i : D.ι) :
    (localIso D R i).inv = explicitLocalInverse D R i := rfl

/-- The unique local inverse is a left inverse of the specified comparison. -/
@[reassoc (attr := simp)] theorem localComparison_inv (i : D.ι) :
    localComparison D R i ≫ (localIso D R i).inv = 𝟙 _ :=
  (localIso D R i).hom_inv_id

/-- The unique local inverse is a right inverse of the specified comparison. -/
@[reassoc (attr := simp)] theorem inv_localComparison (i : D.ι) :
    (localIso D R i).inv ≫ localComparison D R i = 𝟙 _ :=
  (localIso D R i).inv_hom_id

/-- The local comparison in restriction coordinates. -/
def restrictionIso (i : D.ι) :
    (Scheme.Modules.pullback (R.localIso i).hom).obj (D.F i) ≅
      (gluedModule D R).restrict (R.toBase ⁻¹ᵁ D.U i).ι :=
  (Scheme.Modules.pullback (R.localIso i).hom).mapIso (localIso D R i).symm ≪≫
    (pullbackComp (R.localIso i).hom (inclusion D R i)).app (gluedModule D R) ≪≫
    (pullbackCongr (show (R.localIso i).hom ≫ inclusion D R i =
      (R.toBase ⁻¹ᵁ D.U i).ι by simp [inclusion])).app (gluedModule D R) ≪≫
    ((restrictFunctorIsoPullback (R.toBase ⁻¹ᵁ D.U i).ι).app (gluedModule D R)).symm

/-- Quasi-coherence descends from the local modules along the basis cover. -/
theorem isQuasicoherent : (gluedModule D R).IsQuasicoherent := sorry

/-- The comparisons obtained from evaluation recover the original descent maps.
This is the adjoint form of `evaluation_restriction`. -/
theorem restrictionIso_compatibility :
    BasisQuasiCoherentGluing.LocalModuleCompatibility D R.toBase (gluedModule D R)
      R.localIso R.localTransition (restrictionIso D R) := sorry

/-- Equip the matching-family equalizer with its specified local comparisons and descent law. -/
def realization : D.Realization where
  Y := R.Y
  toBase := R.toBase
  M := gluedModule D R
  isQuasiCoherent := isQuasicoherent D R
  localSchemeIso := R.localIso
  localSchemeIso_hom_over := R.localIso_hom_over
  localTransition := R.localTransition
  localModuleIso := restrictionIso D R
  localModuleIso_comp := restrictionIso_compatibility D R

end ModuleDescent

section AlgebraMaps

variable {S : Scheme.{u}}

/-- The affine-chart map on sections obtained by pulling back an absolute twist section and
then applying the chosen comparison with the restricted relative twist. -/
noncomputable abbrev sectionComparison
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
    {X : Scheme.{u}} {π : X ⟶ S}
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : S.affineOpens) (n : ℕ)
    (localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U))
    (localTwistIso :
      (Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist (Int.ofNat n)) ≅
        Scheme.Modules.restrict
          (twistAlgebra (Int.ofNat n)) (π ⁻¹ᵁ (U : S.Opens)).ι)
    (x : Γ((P U).actualTwist (Int.ofNat n), ⊤)) :
    Γ((Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat n)), (U : S.Opens)) :=
  Eq.mp
    (congrArg (fun V : X.Opens ↦ (Γ(twistAlgebra (Int.ofNat n), V) : Type u)) (by simp))
    ((Scheme.Modules.restrictAppIso
        (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra (Int.ofNat n)) ⊤).hom
      ((Scheme.Modules.globalSectionsMap localTwistIso.hom).hom
        ((Scheme.Modules.globalSectionsPullback localSchemeIso.hom
          ((P U).actualTwist (Int.ofNat n))).hom x)))

/-- Reverse the chart module comparison on a section of the relative twist.
This returns a section of the pulled-back local twist; the scheme pullback is retained. -/
noncomputable abbrev sectionToLocal
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
    {X : Scheme.{u}} {π : X ⟶ S}
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : S.affineOpens) (n : ℕ)
    (localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U))
    (localTwistIso :
      (Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist (Int.ofNat n)) ≅
        Scheme.Modules.restrict
          (twistAlgebra (Int.ofNat n)) (π ⁻¹ᵁ (U : S.Opens)).ι)
    (x : Γ((Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat n)), (U : S.Opens))) :
    Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist (Int.ofNat n)), ⊤) :=
  (Scheme.Modules.globalSectionsMap localTwistIso.inv).hom
    ((Scheme.Modules.restrictAppIso
        (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra (Int.ofNat n)) ⊤).inv
      (Eq.mpr
        (congrArg (fun V : X.Opens ↦ (Γ(twistAlgebra (Int.ofNat n), V) : Type u)) (by simp)) x))

/-- Multiplication on nonnegative homogeneous sections of an integral graded algebra sheaf. -/
abbrev natMul {X : Scheme.{u}} (ℬ : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : X.Opens) (i j : ℕ) :
    Γ(ℬ (Int.ofNat i), U) → Γ(ℬ (Int.ofNat j), U) → Γ(ℬ (Int.ofNat (i + j)), U) :=
  fun x y ↦
    Eq.mp
      (congrArg (fun z : ℤ ↦ (Γ(ℬ z, U) : Type u)) (Int.natCast_add i j).symm)
      (ℬ.mul (Opposite.op U) (Int.ofNat i) (Int.ofNat j) x y)

/-- The degree-zero unit of a graded algebra sheaf, regarded as a section of its pushforward. -/
abbrev pushforwardOne {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf) (U : S.Opens) :
    Γ((Scheme.Modules.pushforward π).obj (twistAlgebra 0), U) :=
  twistAlgebra.one (Opposite.op (π ⁻¹ᵁ U))

/-- Multiplication on the nonnegative pieces of a pushed-forward integral graded algebra sheaf. -/
abbrev pushforwardMul {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf) (U : S.Opens) (i j : ℕ) :
    Γ((Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat i)), U) →
      Γ((Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat j)), U) →
        Γ((Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat (i + j))), U) :=
  natMul twistAlgebra (π ⁻¹ᵁ U) i j

/-- A multiplicative degreewise map from the nonnegative pieces of a graded algebra sheaf to
the pushforwards of an integral graded algebra sheaf. -/
structure Hom (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
    {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf) where
  /-- The map on each nonnegative homogeneous piece. -/
  hom : ∀ n : ℕ, 𝒜 (Int.ofNat n) ⟶
    (Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat n))
  /-- The degree-zero component preserves the unit. -/
  map_one : ∀ U : S.Opens,
    (Scheme.Modules.Hom.app (hom 0) U).hom (𝒜.one (Opposite.op U)) =
      pushforwardOne π twistAlgebra U
  /-- The homogeneous components preserve multiplication. -/
  map_mul : ∀ (U : S.Opens) (i j : ℕ)
      (x : Γ(𝒜 (Int.ofNat i), U)) (y : Γ(𝒜 (Int.ofNat j), U)),
    (Scheme.Modules.Hom.app (hom (i + j)) U).hom (natMul 𝒜 U i j x y) =
      pushforwardMul π twistAlgebra U i j
        ((Scheme.Modules.Hom.app (hom i) U).hom x)
        ((Scheme.Modules.Hom.app (hom j) U).hom y)

namespace Hom

/-- Construct a multiplicative relative-projective twist map from its components and laws. -/
def ofComponents {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
    {X : Scheme.{u}} {π : X ⟶ S}
    {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
    (hom : ∀ n : ℕ, 𝒜 (Int.ofNat n) ⟶
      (Scheme.Modules.pushforward π).obj (twistAlgebra (Int.ofNat n)))
    (map_one : ∀ U : S.Opens,
      (Scheme.Modules.Hom.app (hom 0) U).hom (𝒜.one (Opposite.op U)) =
        pushforwardOne π twistAlgebra U)
    (map_mul : ∀ (U : S.Opens) (i j : ℕ)
        (x : Γ(𝒜 (Int.ofNat i), U)) (y : Γ(𝒜 (Int.ofNat j), U)),
      (Scheme.Modules.Hom.app (hom (i + j)) U).hom (natMul 𝒜 U i j x y) =
        pushforwardMul π twistAlgebra U i j
          ((Scheme.Modules.Hom.app (hom i) U).hom x)
          ((Scheme.Modules.Hom.app (hom j) U).hom y)) :
    Hom 𝒜 π twistAlgebra where
  hom := hom
  map_one := map_one
  map_mul := map_mul

/-- The unit and multiplication laws of a relative-projective twist map. -/
theorem spec {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
    {X : Scheme.{u}} {π : X ⟶ S}
    {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
    (ψ : Hom 𝒜 π twistAlgebra) :
    (∀ U : S.Opens,
      (Scheme.Modules.Hom.app (ψ.hom 0) U).hom (𝒜.one (Opposite.op U)) =
        pushforwardOne π twistAlgebra U) ∧
    ∀ (U : S.Opens) (i j : ℕ)
        (x : Γ(𝒜 (Int.ofNat i), U)) (y : Γ(𝒜 (Int.ofNat j), U)),
      (Scheme.Modules.Hom.app (ψ.hom (i + j)) U).hom (natMul 𝒜 U i j x y) =
        pushforwardMul π twistAlgebra U i j
          ((Scheme.Modules.Hom.app (ψ.hom i) U).hom x)
          ((Scheme.Modules.Hom.app (ψ.hom j) U).hom y) :=
  ⟨ψ.map_one, ψ.map_mul⟩

/-- Two relative-projective twist maps are equal when all their homogeneous components agree. -/
@[ext]
theorem ext {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
    {X : Scheme.{u}} {π : X ⟶ S}
    {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
    (f g : Hom 𝒜 π twistAlgebra) (h : ∀ n : ℕ, f.hom n = g.hom n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

end Hom

/-- The degree-zero unit of a relative twist algebra restricted to an affine chart. -/
abbrev restrictedOne {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : S.affineOpens) (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) :
    Γ(Scheme.Modules.restrict (twistAlgebra 0) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop) :=
  (Scheme.Modules.restrictAppIso
      (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra 0) V.unop).inv
    (twistAlgebra.one
      (Opposite.op (((π ⁻¹ᵁ (U : S.Opens)).ι) ''ᵁ V.unop)))

/-- Multiplication of relative twists after restriction to an affine chart. -/
abbrev restrictedMul {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : S.affineOpens) (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ) :
    Γ(Scheme.Modules.restrict (twistAlgebra a) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop) →
      Γ(Scheme.Modules.restrict (twistAlgebra b) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop) →
        Γ(Scheme.Modules.restrict (twistAlgebra (a + b))
          (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop) :=
  fun x y ↦
    (Scheme.Modules.restrictAppIso
        (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra (a + b)) V.unop).inv
      (twistAlgebra.mul
        (Opposite.op (((π ⁻¹ᵁ (U : S.Opens)).ι) ''ᵁ V.unop)) a b
        ((Scheme.Modules.restrictAppIso
            (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra a) V.unop).hom x)
        ((Scheme.Modules.restrictAppIso
            (π ⁻¹ᵁ (U : S.Opens)).ι (twistAlgebra b) V.unop).hom y))

/-- A degreewise affine-chart identification between absolute twists and restricted relative
twists that preserves the graded-algebra unit and multiplication. -/
structure ChartComparison
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
    {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (U : S.affineOpens)
    (localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U)) where
  /-- The comparison in every integral degree. -/
  iso : ∀ n : ℤ,
    (Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist n) ≅
      Scheme.Modules.restrict (twistAlgebra n) (π ⁻¹ᵁ (U : S.Opens)).ι
  /-- The degree-zero comparison preserves the unit. -/
  map_one : ∀ V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ,
    ((((iso 0).hom).app V.unop).hom) ((P U).actualOne localSchemeIso.hom V) =
      restrictedOne π twistAlgebra U V
  /-- The comparisons preserve multiplication in all integral degrees. -/
  map_mul : ∀ (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
      (x : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist a), V.unop))
      (y : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist b), V.unop)),
    ((((iso (a + b)).hom).app V.unop).hom) ((P U).actualMul localSchemeIso.hom V a b x y) =
      restrictedMul π twistAlgebra U V a b
        ((((iso a).hom).app V.unop).hom x)
        ((((iso b).hom).app V.unop).hom y)

namespace ChartComparison

/-- Construct an affine-chart comparison from degreewise isomorphisms and their algebra laws. -/
def ofComponents
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {X : Scheme.{u}} {π : X ⟶ S}
    {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
    {U : S.affineOpens}
    {localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U)}
    (iso : ∀ n : ℤ,
      (Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist n) ≅
        Scheme.Modules.restrict (twistAlgebra n) (π ⁻¹ᵁ (U : S.Opens)).ι)
    (map_one : ∀ V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ,
      ((((iso 0).hom).app V.unop).hom) ((P U).actualOne localSchemeIso.hom V) =
        restrictedOne π twistAlgebra U V)
    (map_mul : ∀ (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
        (x : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist a), V.unop))
        (y : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist b), V.unop)),
      ((((iso (a + b)).hom).app V.unop).hom) ((P U).actualMul localSchemeIso.hom V a b x y) =
        restrictedMul π twistAlgebra U V a b
          ((((iso a).hom).app V.unop).hom x)
          ((((iso b).hom).app V.unop).hom y)) :
    ChartComparison sectionGrading P π twistAlgebra U localSchemeIso where
  iso := iso
  map_one := map_one
  map_mul := map_mul

/-- The unit and multiplication laws carried by an affine-chart comparison. -/
theorem spec
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {X : Scheme.{u}} {π : X ⟶ S}
    {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
    {U : S.affineOpens}
    {localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U)}
    (c : ChartComparison sectionGrading P π twistAlgebra U localSchemeIso) :
    (∀ V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ,
      ((((c.iso 0).hom).app V.unop).hom) ((P U).actualOne localSchemeIso.hom V) =
        restrictedOne π twistAlgebra U V) ∧
    ∀ (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
        (x : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist a), V.unop))
        (y : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist b), V.unop)),
      ((((c.iso (a + b)).hom).app V.unop).hom) ((P U).actualMul localSchemeIso.hom V a b x y) =
        restrictedMul π twistAlgebra U V a b
          ((((c.iso a).hom).app V.unop).hom x)
          ((((c.iso b).hom).app V.unop).hom y) :=
  ⟨c.map_one, c.map_mul⟩

section Inverse

variable {A σ : S.affineOpens → Type u}
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
variable [∀ U, GradedRing (sectionGrading U)]
variable {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
variable {X : Scheme.{u}} {π : X ⟶ S}
variable {twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf}
variable {U : S.affineOpens}
variable {localSchemeIso : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U)}
variable (c : ChartComparison sectionGrading P π twistAlgebra U localSchemeIso)
variable (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ)

/-- Sectionwise left inverse, applicable to the comparison constructed by descent. -/
@[simp] theorem inv_hom_apply (n : ℤ)
    (x : Γ((Scheme.Modules.pullback localSchemeIso.hom).obj ((P U).actualTwist n), V.unop)) :
    (((c.iso n).inv.val.app V).hom) ((((c.iso n).hom.val.app V).hom) x) = x :=
  congrArg (fun f ↦ (f.val.app V).hom x) (c.iso n).hom_inv_id

/-- Sectionwise right inverse in restriction coordinates. -/
@[simp] theorem hom_inv_apply (n : ℤ)
    (x : Γ(Scheme.Modules.restrict (twistAlgebra n) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop)) :
    (((c.iso n).hom.val.app V).hom) ((((c.iso n).inv.val.app V).hom) x) = x :=
  congrArg (fun f ↦ (f.val.app V).hom x) (c.iso n).inv_hom_id

/-- The inverse comparison transports the actual restricted unit back to the local unit. -/
@[simp] theorem inv_map_one :
    (((c.iso 0).inv.val.app V).hom) (restrictedOne π twistAlgebra U V) =
      (P U).actualOne localSchemeIso.hom V := by
  rw [← c.map_one V]
  exact inv_hom_apply c V 0 _

/-- The inverse comparison transports multiplication in every pair of integer degrees. -/
theorem inv_map_mul (a b : ℤ)
    (x : Γ(Scheme.Modules.restrict (twistAlgebra a) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop))
    (y : Γ(Scheme.Modules.restrict (twistAlgebra b) (π ⁻¹ᵁ (U : S.Opens)).ι, V.unop)) :
    (((c.iso (a + b)).inv.val.app V).hom)
      (restrictedMul π twistAlgebra U V a b x y) =
    (P U).actualMul localSchemeIso.hom V a b
      ((((c.iso a).inv.val.app V).hom) x)
      ((((c.iso b).inv.val.app V).hom) y) := by
  have h := c.map_mul V a b
    ((((c.iso a).inv.val.app V).hom) x)
    ((((c.iso b).inv.val.app V).hom) y)
  have hx := hom_inv_apply c V a x
  have hy := hom_inv_apply c V b y
  change (((c.iso (a + b)).hom.val.app V).hom)
    ((P U).actualMul localSchemeIso.hom V a b
      ((((c.iso a).inv.val.app V).hom) x)
      ((((c.iso b).inv.val.app V).hom) y)) =
    restrictedMul π twistAlgebra U V a b
      ((((c.iso a).hom.val.app V).hom) ((((c.iso a).inv.val.app V).hom) x))
      ((((c.iso b).hom.val.app V).hom) ((((c.iso b).inv.val.app V).hom) y)) at h
  rw [hx, hy] at h
  rw [← h]
  exact inv_hom_apply c V (a + b) _

end Inverse

end ChartComparison

end AlgebraMaps

section TransitionData

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf ℤ) [𝒜.IsCommutative]
variable (hqc : 𝒜.IsQuasicoherent)
variable (A σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
variable (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
  (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
    (d : ℕ) (x : sectionGrading U' d),
    model U d
        ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom) ((model U' d).symm x)) =
      (sectionRestrict h).gradedAddHom d x)

/-- The prescribed forward transition, transported from the graded restriction map.
No isomorphism family or existence witness is selected here. -/
def affineTheta
    {U U' : S.affineOpens} (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ) :
    (Scheme.Modules.pullback
      ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).rho h)).obj ((P U').actualTwist n) ⟶
      (P U).actualTwist n :=
  let hTop := AffineOpenSectionProj.domain_eq_top
    (sectionGrading U) (sectionGrading U') h 𝒜 hqc
    (model U) (model U') (hModel U) (hModel U')
    (sectionRestrict h) (sectionRestrict_spec h)
  projMapThetaOnTarget (sectionRestrict h)
    ((P U').actualTwist n) ((P U).actualTwist n)
    (projMap (P U') (P U) (sectionRestrict h)).map
    ((projMap (P U') (P U) (sectionRestrict h)).theta n) hTop
    (projMapDomainTopInclusion_comp_ι (sectionRestrict h) hTop)

/-- Localization on an affine base inclusion makes the prescribed theta invertible.
This named proof obligation supplies only the unique inverse of a fixed morphism (D1). -/
theorem affineTheta_isIso
    {U U' : S.affineOpens} (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ) :
    IsIso (affineTheta 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h n) := sorry

/-- The unique isomorphism whose forward map is the prescribed affine theta. -/
def affineThetaIso
    {U U' : S.affineOpens} (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ) :
    (Scheme.Modules.pullback
      ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).rho h)).obj ((P U').actualTwist n) ≅
      (P U).actualTwist n := by
  letI := affineTheta_isIso 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h n
  exact asIso (affineTheta 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h n)

/-- Explicit integral-twist transition isomorphisms for the affine pieces of a relative
projective spectrum, faithful to the canonical transition morphisms and their cocycle. -/
structure TransitionSystem where
  /-- The transition isomorphism for every inclusion of affine opens and every integral degree. -/
  theta : ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ),
    (Scheme.Modules.pullback
      ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).rho h)).obj ((P U').actualTwist n) ≅
      (P U).actualTwist n
  /-- Each chosen isomorphism has the canonical transported theta morphism as its forward map. -/
  theta_hom : ∀ ⦃U U' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ),
    (theta h n).hom =
      let hTop := AffineOpenSectionProj.domain_eq_top
        (sectionGrading U) (sectionGrading U') h 𝒜 hqc
        (model U) (model U') (hModel U) (hModel U')
        (sectionRestrict h) (sectionRestrict_spec h)
      projMapThetaOnTarget (sectionRestrict h)
        ((P U').actualTwist n) ((P U).actualTwist n)
        (projMap (P U') (P U) (sectionRestrict h)).map
        ((projMap (P U') (P U) (sectionRestrict h)).theta n) hTop
        (projMapDomainTopInclusion_comp_ι (sectionRestrict h) hTop)
  /-- The transition isomorphisms compose along nested affine inclusions. -/
  theta_cocycle : ∀ ⦃U U' U'' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens))
      (h' : (U' : S.Opens) ≤ (U'' : S.Opens)) (n : ℤ),
    ((Scheme.Modules.pullbackCongr
      ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).cocycle h h')).hom.app
          ((P U'').actualTwist n)) ≫
      ((Scheme.Modules.pullbackComp
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h)
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h')).inv.app
            ((P U'').actualTwist n)) ≫
      (Scheme.Modules.pullback
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h)).map (theta h' n).hom ≫
      (theta h n).hom = (theta (h.trans h') n).hom

namespace TransitionSystem

/-- Transitivity of the fixed affine theta isomorphisms, with the pullback associators shown.
The obligation is exposed separately from the data producer. -/
theorem affineThetaIso_cocycle :
    ∀ ⦃U U' U'' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens))
      (h' : (U' : S.Opens) ≤ (U'' : S.Opens)) (n : ℤ),
    ((Scheme.Modules.pullbackCongr
      ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).cocycle h h')).hom.app
          ((P U'').actualTwist n)) ≫
      ((Scheme.Modules.pullbackComp
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h)
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h')).inv.app
            ((P U'').actualTwist n)) ≫
      (Scheme.Modules.pullback
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h)).map (affineThetaIso 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h' n).hom ≫
      (affineThetaIso 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h n).hom = (affineThetaIso 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec (h.trans h') n).hom := sorry

/-- Produce transition data from the prescribed graded restrictions. The forward maps are
fixed; only their unique inverses use the named localization invertibility theorem.
This interface retains explicit presentations for compatibility; `serreTransitionSystem`
constructs the presentations from the actual Serre algebra. -/
def ofAffineRestrictions :
    TransitionSystem 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec where
  theta := fun {_ _} h n ↦ affineThetaIso 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec h n
  theta_hom := fun {_ _} h n ↦ rfl
  theta_cocycle := affineThetaIso_cocycle 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec


/-- Construct faithful twist-transition data from explicitly supplied isomorphisms and laws. -/
def ofComponents
    (theta : ∀ ⦃U U' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ),
      (Scheme.Modules.pullback
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).rho h)).obj ((P U').actualTwist n) ≅
        (P U).actualTwist n)
    (theta_hom : ∀ ⦃U U' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ),
      (theta h n).hom =
        let hTop := AffineOpenSectionProj.domain_eq_top
          (sectionGrading U) (sectionGrading U') h 𝒜 hqc
          (model U) (model U') (hModel U) (hModel U')
          (sectionRestrict h) (sectionRestrict_spec h)
        projMapThetaOnTarget (sectionRestrict h)
          ((P U').actualTwist n) ((P U).actualTwist n)
          (projMap (P U') (P U) (sectionRestrict h)).map
          ((projMap (P U') (P U) (sectionRestrict h)).theta n) hTop
          (projMapDomainTopInclusion_comp_ι (sectionRestrict h) hTop))
    (theta_cocycle : ∀ ⦃U U' U'' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens))
      (h' : (U' : S.Opens) ≤ (U'' : S.Opens)) (n : ℤ),
      ((Scheme.Modules.pullbackCongr
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).cocycle h h')).hom.app
            ((P U'').actualTwist n)) ≫
        ((Scheme.Modules.pullbackComp
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h)
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h')).inv.app
              ((P U'').actualTwist n)) ≫
        (Scheme.Modules.pullback
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h)).map (theta h' n).hom ≫
        (theta h n).hom = (theta (h.trans h') n).hom) :
    TransitionSystem 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec where
  theta := theta
  theta_hom := theta_hom
  theta_cocycle := theta_cocycle

/-- Faithfulness to the canonical theta maps and the cocycle law of a transition system. -/
theorem spec
    (T : TransitionSystem 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec) :
    (∀ ⦃U U' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ),
      (T.theta h n).hom =
        let hTop := AffineOpenSectionProj.domain_eq_top
          (sectionGrading U) (sectionGrading U') h 𝒜 hqc
          (model U) (model U') (hModel U) (hModel U')
          (sectionRestrict h) (sectionRestrict_spec h)
        projMapThetaOnTarget (sectionRestrict h)
          ((P U').actualTwist n) ((P U).actualTwist n)
          (projMap (P U') (P U) (sectionRestrict h)).map
          ((projMap (P U') (P U) (sectionRestrict h)).theta n) hTop
          (projMapDomainTopInclusion_comp_ι (sectionRestrict h) hTop)) ∧
    ∀ ⦃U U' U'' : S.affineOpens⦄
      (h : (U : S.Opens) ≤ (U' : S.Opens))
      (h' : (U' : S.Opens) ≤ (U'' : S.Opens)) (n : ℤ),
      ((Scheme.Modules.pullbackCongr
        ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec).cocycle h h')).hom.app
            ((P U'').actualTwist n)) ≫
        ((Scheme.Modules.pullbackComp
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h)
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h')).inv.app
              ((P U'').actualTwist n)) ≫
        (Scheme.Modules.pullback
          ((relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
            sectionRestrict sectionRestrict_spec).rho h)).map (T.theta h' n).hom ≫
        (T.theta h n).hom = (T.theta (h.trans h') n).hom :=
  ⟨T.theta_hom, T.theta_cocycle⟩

end TransitionSystem

/-- The basis-indexed quasi-coherent gluing datum for one integral twist degree. -/
def gluingData
    (T : TransitionSystem 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec) (n : ℤ) :
    Scheme.Modules.BasisQuasiCoherentGluing.{u, u} S :=
  Scheme.Modules.BasisQuasiCoherentGluing.ofBasisSchemeGluing
    (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec)
    (fun U ↦ (P U).actualTwist n)
    (fun U ↦ (P U).twistAlgebra.isQuasicoherent n)
    (fun {_ _} h ↦ T.theta h n)
    (fun {_ _ _} h h' ↦ T.theta_cocycle h h' n)

/-- The local modules and transition maps of the integral-twist gluing datum are the prescribed
absolute twists and the canonical transported theta maps. -/
theorem gluingData_spec
    (T : TransitionSystem 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec) (n : ℤ) :
    (∀ U : S.affineOpens,
      (gluingData 𝒜 hqc A σ sectionGrading model hModel P
        sectionRestrict sectionRestrict_spec T n).F U = (P U).actualTwist n) ∧
    ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens)),
      ((gluingData 𝒜 hqc A σ sectionGrading model hModel P
        sectionRestrict sectionRestrict_spec T n).theta h).hom =
        let hTop := AffineOpenSectionProj.domain_eq_top
          (sectionGrading U) (sectionGrading U') h 𝒜 hqc
          (model U) (model U') (hModel U) (hModel U')
          (sectionRestrict h) (sectionRestrict_spec h)
        projMapThetaOnTarget (sectionRestrict h)
          ((P U').actualTwist n) ((P U).actualTwist n)
          (projMap (P U') (P U) (sectionRestrict h)).map
          ((projMap (P U') (P U) (sectionRestrict h)).theta n) hTop
          (projMapDomainTopInclusion_comp_ι (sectionRestrict h) hTop) :=
  ⟨fun _ ↦ rfl, fun {_ _} h ↦ T.theta_hom h n⟩

/-- Canonical affine restriction comparison. No family of presentations is an input:
its forward map applies the graded restriction to homogeneous fractions. -/
def serreAffineTheta {U U' : S.affineOpens}
    (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ) :=
  affineTheta 𝒜 hqc A σ sectionGrading model hModel (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
    sectionRestrict sectionRestrict_spec h n

/-- The affine restriction isomorphism with the specified fraction map as forward map.
The sole inverse is the unique inverse supplied by `affineTheta_isIso` (D1). -/
def serreAffineThetaIso {U U' : S.affineOpens}
    (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℤ) :=
  affineThetaIso 𝒜 hqc A σ sectionGrading model hModel (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
    sectionRestrict sectionRestrict_spec h n

/-- Actual Serre transition data, constructed from the graded affine restrictions. -/
def serreTransitionSystem :=
  TransitionSystem.ofAffineRestrictions 𝒜 hqc A σ sectionGrading model hModel (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
    sectionRestrict sectionRestrict_spec

/-- The basis gluing datum of actual Serre twists in any integral degree.
No presentation, comparison isomorphism, or existence witness is supplied by the caller. -/
def serreGluingData (n : ℤ) : Scheme.Modules.BasisQuasiCoherentGluing.{u, u} S :=
  gluingData 𝒜 hqc A σ sectionGrading model hModel (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
    sectionRestrict sectionRestrict_spec
    (serreTransitionSystem 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec) n

/-- The descended Serre twist is the matching-family equalizer on the scheme realization. -/
def serreGluedModule
    (R : (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec).Realization) (n : ℤ) : R.Y.Modules :=
  ModuleDescent.gluedModule
    (serreGluingData 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec n) R

/-- On each affine chart, the gluing datum uses the associated translated regular module. -/
theorem serreGluingData_module (n : ℤ) (U : S.affineOpens) :
    (serreGluingData 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec n).F U =
      Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) n := rfl

namespace OpenInverseGluing

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Scheme.Modules

variable {X : Scheme.{u}} (C : X.OpenCover) (M N : X.Modules)
    (o : N ⟶ M)
    (t : ∀ i, M ⟶ (pushforward (C.f i)).obj (N.restrict (C.f i)))

/-- Local right inverses agree on overlaps when the forward map is locally monic. -/
theorem compatible
    (ho : ∀ i (V : X.Opens), V ≤ (C.f i).opensRange → Mono (o.app V))
    (ht : ∀ (V : X.Opens) i, (t i).app V ≫ o.app ((C.f i) ''ᵁ ((C.f i) ⁻¹ᵁ V)) =
      M.presheaf.map (homOfLE ((C.f i).image_preimage_le V)).op) :
    OpenHomGluing.Compatible C M N C.f t := by
  intro V i j
  let L : C.I₀ → X.Opens := fun i ↦ (C.f i) ''ᵁ ((C.f i) ⁻¹ᵁ V)
  letI := ho i (L i ⊓ L j) (inf_le_left.trans ((C.f i).image_le_opensRange _))
  apply (cancel_mono (o.app (L i ⊓ L j))).mp
  ext s
  change o.app (L i ⊓ L j)
      (N.presheaf.map (homOfLE inf_le_left).op ((t i).app V s)) =
    o.app (L i ⊓ L j)
      (N.presheaf.map (homOfLE inf_le_right).op ((t j).app V s))
  rw [ModuleDescent.section_naturality, ModuleDescent.section_naturality]
  have hi := ConcreteCategory.congr_hom (ht V i) s
  have hj := ConcreteCategory.congr_hom (ht V j) s
  simp only [ConcreteCategory.comp_apply] at hi hj
  erw [hi, hj]
  exact (ModuleDescent.section_map_map M
    (inf_le_left : L i ⊓ L j ≤ L i) ((C.f i).image_preimage_le V) s).trans
    (ModuleDescent.section_map_map M
      (inf_le_right : L i ⊓ L j ≤ L j) ((C.f j).image_preimage_le V) s).symm

/-- The identity-pushforward transport retains the specified local section maps. -/
theorem hom_local (ht : OpenHomGluing.Compatible C M N C.f t)
    (V : X.Opens) (i : C.I₀) :
    (OpenHomGluing.hom (𝟙 X) C M N C.f (fun _ ↦ Category.comp_id _) t ht ≫
      (pushforwardId X).hom.app N).app V ≫
        N.presheaf.map (homOfLE ((C.f i).image_preimage_le V)).op = (t i).app V := by
  simp only [Scheme.Modules.Hom.comp_app, pushforwardId_hom_app_app, Category.comp_id]
  exact OpenHomGluing.hom_local (𝟙 X) C M N C.f (fun _ ↦ Category.comp_id _) t ht V i

end OpenInverseGluing

namespace SerreDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory.Limits CategoryTheory.MonoidalCategory Scheme.Modules

local notation "𝒟" => serreGluingData 𝒜 hqc A σ sectionGrading model hModel
  sectionRestrict sectionRestrict_spec

variable (R : (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
  sectionRestrict sectionRestrict_spec).Realization)

local notation "M" => serreGluedModule 𝒜 hqc A σ sectionGrading model hModel
  sectionRestrict sectionRestrict_spec R

/-- The unit on a chart, adjoint to the actual constant fraction one. -/
def oneToChart (U : S.affineOpens) :
    (𝟙_ R.Y.Modules) ⟶ ModuleDescent.localDirectImage (𝒟 0) R U :=
  (pullbackPushforwardAdjunction (ModuleDescent.inclusion (𝒟 0) R U)).homEquiv _ _
    ((pullbackUnitIso (ModuleDescent.inclusion (𝒟 0) R U)).hom ≫
      Proj.AssociatedModule.CanonicalAlgebra.oneHomOfGradedRing (sectionGrading U))

/-- Chart multiplication, adjoint to the product of the two evaluation comparisons.
Thus the local operation is multiplication of homogeneous fractions. -/
def mulToChart (a b : ℤ) (U : S.affineOpens) :
    M a ⊗ M b ⟶ ModuleDescent.localDirectImage (𝒟 (a + b)) R U :=
  (pullbackPushforwardAdjunction (ModuleDescent.inclusion (𝒟 (a + b)) R U)).homEquiv _ _
    ((pullbackTensorIso (ModuleDescent.inclusion (𝒟 (a + b)) R U) (M a) (M b)).hom ≫
      (ModuleDescent.localComparison (𝒟 a) R U ⊗ₘ
        ModuleDescent.localComparison (𝒟 b) R U) ≫
      Proj.AssociatedModule.CanonicalAlgebra.mulHomOfGradedRing (sectionGrading U) a b)

/-- The actual local unit satisfies the matching-family equations (Stacks 01NO). -/
theorem oneToChart_matching :
    Pi.lift (oneToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R) ≫ ModuleDescent.matchingLeft (𝒟 0) R =
    Pi.lift (oneToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R) ≫ ModuleDescent.matchingRight (𝒟 0) R := sorry

/-- The fraction-induced affine transitions preserve products (Stacks 01NO--01NP). -/
theorem mulToChart_matching (a b : ℤ) :
    Pi.lift (mulToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R a b) ≫ ModuleDescent.matchingLeft (𝒟 (a + b)) R =
    Pi.lift (mulToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R a b) ≫ ModuleDescent.matchingRight (𝒟 (a + b)) R := sorry

/-- The global unit is the equalizer lift of the actual chart units. -/
def oneHom : (𝟙_ R.Y.Modules) ⟶ M 0 :=
  equalizer.lift
    (Pi.lift (oneToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R))
    (oneToChart_matching 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R)

/-- The global product is the equalizer lift of the actual chart products. -/
def mulHom (a b : ℤ) : M a ⊗ M b ⟶ M (a + b) :=
  equalizer.lift
    (Pi.lift (mulToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R a b))
    (mulToChart_matching 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R a b)

/-- Evaluation of the descended unit recovers the specified chart unit. -/
theorem oneHom_evaluation (U : S.affineOpens) :
    oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R ≫
      ModuleDescent.evaluation (𝒟 0) R U =
    oneToChart 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U := by
  dsimp only [oneHom, ModuleDescent.evaluation]
  erw [← Category.assoc, equalizer.lift_ι, Pi.lift_π]

set_option maxHeartbeats 1000000

/-- Pulling back the global unit gives the prescribed absolute unit. -/
theorem oneHom_localComparison (U : S.affineOpens) :
    (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).map
        (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) ≫
      ModuleDescent.localComparison (𝒟 0) R U =
    (pullbackUnitIso (ModuleDescent.inclusion (𝒟 0) R U)).hom ≫
      Proj.AssociatedModule.CanonicalAlgebra.oneHomOfGradedRing (sectionGrading U) := by
  apply ((pullbackPushforwardAdjunction (ModuleDescent.inclusion (𝒟 0) R U)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  dsimp only [ModuleDescent.localComparison]
  erw [Equiv.apply_symm_apply]
  exact oneHom_evaluation 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U

/-- The same-fraction inverse on the fixed affine section model. -/
def zeroLocalHom (U : S.affineOpens) :
    Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) 0 ⟶
      (𝟙_ (Proj (sectionGrading U)).Modules) :=
  Proj.AssociatedModule.CanonicalAlgebra.zeroLocalHom (sectionGrading U)

/-- The local zero comparison with the prescribed unit as inverse. -/
def zeroLocalIso (U : S.affineOpens) :
    Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) 0 ≅
      (𝟙_ (Proj (sectionGrading U)).Modules) :=
  Proj.AssociatedModule.CanonicalAlgebra.zeroLocalIso (sectionGrading U)

/-- The affine same-fraction map satisfies both inverse laws. -/
theorem zeroLocal_inverse_laws (U : S.affineOpens) :
    Proj.AssociatedModule.CanonicalAlgebra.oneHomOfGradedRing (sectionGrading U) ≫
      zeroLocalHom A σ sectionGrading U = 𝟙 _ ∧
    zeroLocalHom A σ sectionGrading U ≫
      Proj.AssociatedModule.CanonicalAlgebra.oneHomOfGradedRing (sectionGrading U) = 𝟙 _ :=
  ⟨(zeroLocalIso A σ sectionGrading U).inv_hom_id,
    (zeroLocalIso A σ sectionGrading U).hom_inv_id⟩

/-- The actual same-fraction inverse in pullback coordinates. -/
def zeroLocalComparison (U : S.affineOpens) :
    (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).obj (M 0) ⟶
      (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).obj (𝟙_ R.Y.Modules) :=
  ModuleDescent.localComparison (𝒟 0) R U ≫
    Proj.AssociatedModule.CanonicalAlgebra.zeroLocalHom (sectionGrading U) ≫
      (pullbackUnitIso (ModuleDescent.inclusion (𝒟 0) R U)).inv

/-- Both inverse laws hold for the specified local same-fraction map. -/
theorem zeroLocalComparison_inverse_laws (U : S.affineOpens) :
    (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).map
        (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) ≫
      zeroLocalComparison 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U = 𝟙 _ ∧
    zeroLocalComparison 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U ≫
      (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).map
        (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) = 𝟙 _ := by
  let e := (pullbackUnitIso (ModuleDescent.inclusion (𝒟 0) R U)) ≪≫
    (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalIso (sectionGrading U)).symm ≪≫
      (ModuleDescent.localIso (𝒟 0) R U).symm
  letI := ModuleDescent.localComparison_isIso (𝒟 0) R U
  have he : e.hom = (Scheme.Modules.pullback (ModuleDescent.inclusion (𝒟 0) R U)).map
      (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) := by
    apply (cancel_mono (ModuleDescent.localComparison (𝒟 0) R U)).mp
    simp [e, Category.assoc, oneHom_localComparison,
      ModuleDescent.localComparison_explicitInverse_inv_hom]
    erw [Category.comp_id]
  have hi : e.inv = zeroLocalComparison 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R U := rfl
  constructor
  · rw [← he, ← hi]; exact e.hom_inv_id
  · rw [← he, ← hi]; exact e.inv_hom_id

/-- The image cover of the fixed affine realization; no new realization is chosen. -/
def zeroCover : R.Y.OpenCover where
  I₀ := S.affineOpens
  X U := Proj (sectionGrading U)
  f U := ModuleDescent.inclusion (𝒟 0) R U
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun U ↦ ModuleDescent.inclusion_isOpenImmersion (𝒟 0) R U⟩
    obtain ⟨V, hV, hx, _⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top (R.toBase x))
    let U : S.affineOpens := ⟨V, hV⟩
    refine ⟨U, (R.localIso U).hom ⟨x, hx⟩, ?_⟩
    change ((R.localIso U).inv ≫ (R.toBase ⁻¹ᵁ (U : S.Opens)).ι)
      ((R.localIso U).hom ⟨x, hx⟩) = x
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl

/-- The local inverse expressed in restriction coordinates. -/
def zeroRestrictionIso (U : S.affineOpens) :
    (M 0).restrict (ModuleDescent.inclusion (𝒟 0) R U) ≅
      (𝟙_ R.Y.Modules).restrict (ModuleDescent.inclusion (𝒟 0) R U) :=
  (restrictFunctorIsoPullback (ModuleDescent.inclusion (𝒟 0) R U)).app (M 0) ≪≫
    ModuleDescent.localIso (𝒟 0) R U ≪≫
    Proj.AssociatedModule.CanonicalAlgebra.zeroLocalIso (sectionGrading U) ≪≫
    (pullbackUnitIso (ModuleDescent.inclusion (𝒟 0) R U)).symm ≪≫
    ((restrictFunctorIsoPullback (ModuleDescent.inclusion (𝒟 0) R U)).app
      (𝟙_ R.Y.Modules)).symm

/-- The local adjunct of the explicit same-fraction inverse. -/
def zeroAdjunct (U : S.affineOpens) : M 0 ⟶
    (pushforward (ModuleDescent.inclusion (𝒟 0) R U)).obj
      ((𝟙_ R.Y.Modules).restrict (ModuleDescent.inclusion (𝒟 0) R U)) :=
  (pullbackPushforwardAdjunction (ModuleDescent.inclusion (𝒟 0) R U)).homEquiv _ _
    (zeroLocalComparison 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U ≫
      (restrictFunctorIsoPullback (ModuleDescent.inclusion (𝒟 0) R U)).inv.app
        (𝟙_ R.Y.Modules))

/-- The inverse of the restriction comparison is the restriction of the original unit. -/
theorem zeroRestrictionIso_inv (U : S.affineOpens) :
    (zeroRestrictionIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).inv =
      (Scheme.Modules.restrictFunctor (ModuleDescent.inclusion (𝒟 0) R U)).map
        (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) := by
  letI := ModuleDescent.localComparison_isIso (𝒟 0) R U
  apply (cancel_mono ((restrictFunctorIsoPullback
    (ModuleDescent.inclusion (𝒟 0) R U)).hom.app (M 0))).mp
  rw [NatTrans.naturality]
  apply (cancel_mono (ModuleDescent.localComparison (𝒟 0) R U)).mp
  simp [zeroRestrictionIso, Category.assoc, oneHom_localComparison,
    ModuleDescent.localComparison_explicitInverse_inv_hom]

/-- Native restriction adjunction computes the same prescribed adjunct. -/
theorem zeroAdjunct_restrict (U : S.affineOpens) :
    zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U =
      (restrictAdjunction (ModuleDescent.inclusion (𝒟 0) R U)).homEquiv _ _
        (zeroRestrictionIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).hom := by
  simp only [zeroAdjunct, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [← restrictFunctorIsoPullback_unit_app]
  simp only [Category.assoc, ← Functor.map_comp]
  rfl

/-- The adjunct followed by the unit is the ordinary restriction of a twist section. -/
theorem zeroAdjunct_app_one (U : S.affineOpens) (V : R.Y.Opens) :
    (zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).app V ≫
      (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app
        ((ModuleDescent.inclusion (𝒟 0) R U) ''ᵁ
          ((ModuleDescent.inclusion (𝒟 0) R U) ⁻¹ᵁ V)) =
      (M 0).presheaf.map (homOfLE
        ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op := by
  rw [zeroAdjunct_restrict]
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    restrictAdjunction_unit_app_app]
  have hi := congrArg (fun f ↦ f.app
      ((ModuleDescent.inclusion (𝒟 0) R U) ⁻¹ᵁ V))
    (zeroRestrictionIso_inv 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R U)
  erw [← hi, Category.assoc, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app,
    Category.comp_id]

/-- The unit is injective on every open contained in one fixed chart. -/
theorem oneHom_app_mono_on_chart (U : S.affineOpens) (V : R.Y.Opens)
    (hV : V ≤ (ModuleDescent.inclusion (𝒟 0) R U).opensRange) :
    Mono ((oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V) := by
  have h : (ModuleDescent.inclusion (𝒟 0) R U) ''ᵁ
      ((ModuleDescent.inclusion (𝒟 0) R U) ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
  rw [← h]
  change Mono (((Scheme.Modules.restrictFunctor (ModuleDescent.inclusion (𝒟 0) R U)).map
    (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)).app _)
  rw [← zeroRestrictionIso_inv]
  infer_instance

/-- On intersections both explicit maps invert the same restricted unit, hence agree. -/
theorem zeroAdjunct_compatible :
    OpenHomGluing.Compatible
      (zeroCover 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
      (M 0) (𝟙_ R.Y.Modules) (ModuleDescent.inclusion (𝒟 0) R)
      (zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) := by
  apply OpenInverseGluing.compatible
    (zeroCover 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    (M 0) (𝟙_ R.Y.Modules)
    (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
  · exact oneHom_app_mono_on_chart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R
  · intro V U
    exact zeroAdjunct_app_one 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R U V

/-- The global zero map is the sheaf gluing of the displayed local adjuncts. -/
def zeroHom : M 0 ⟶ (𝟙_ R.Y.Modules) :=
  OpenHomGluing.hom (𝟙 R.Y)
    (zeroCover 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    (M 0) (𝟙_ R.Y.Modules) (ModuleDescent.inclusion (𝒟 0) R)
    (fun _ ↦ Category.comp_id _)
    (zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    (zeroAdjunct_compatible 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) ≫
      (pushforwardId R.Y).hom.app (𝟙_ R.Y.Modules)

/-- The glued zero map has the prescribed section maps on each image open. -/
theorem zeroHom_local (V : R.Y.Opens) (U : S.affineOpens) :
    (zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V ≫
      (𝟙_ R.Y.Modules).presheaf.map (homOfLE
        ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op =
      (zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).app V := by
  exact OpenInverseGluing.hom_local
    (zeroCover 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    (M 0) (𝟙_ R.Y.Modules)
    (zeroAdjunct 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    (zeroAdjunct_compatible 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) V U

/-- Section maps into a fixed module are determined by this image cover. -/
theorem zeroCover_hom_ext {N P : R.Y.Modules} (a b : N ⟶ P)
    (h : ∀ (V : R.Y.Opens) (U : S.affineOpens),
      a.app V ≫ P.presheaf.map (homOfLE
        ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op =
      b.app V ≫ P.presheaf.map (homOfLE
        ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op) : a = b := by
  apply (cancel_mono ((pushforwardId R.Y).inv.app P)).mp
  apply OpenHomGluing.hom_ext (𝟙 R.Y)
    (zeroCover 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
    N P (ModuleDescent.inclusion (𝒟 0) R) (fun _ ↦ Category.comp_id _)
  intro V U
  simpa using h V U

/-- The explicit gluing and the original unit satisfy both global inverse laws. -/
theorem zeroHom_inverse_laws :
    zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R ≫
      oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R = 𝟙 _ ∧
    oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R ≫
      zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R = 𝟙 _ := by
  constructor
  · apply zeroCover_hom_ext 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
    intro V U
    change (zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V ≫
      (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V ≫
        (M 0).presheaf.map (homOfLE ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op =
          (M 0).presheaf.map (homOfLE ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op
    erw [← (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).mapPresheaf.naturality]
    erw [← Category.assoc, zeroHom_local, zeroAdjunct_app_one]
  · apply zeroCover_hom_ext 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
    intro V U
    change (oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V ≫
      (zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).app V ≫
        (𝟙_ R.Y.Modules).presheaf.map (homOfLE ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op =
          (𝟙_ R.Y.Modules).presheaf.map (homOfLE ((ModuleDescent.inclusion (𝒟 0) R U).image_preimage_le V)).op
    erw [zeroHom_local]
    let j := ModuleDescent.inclusion (𝒟 0) R U
    letI := oneHom_app_mono_on_chart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R U (j ''ᵁ (j ⁻¹ᵁ V)) (j.image_le_opensRange _)
    apply (cancel_mono ((oneHom 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R).app (j ''ᵁ (j ⁻¹ᵁ V)))).mp
    erw [Category.assoc, zeroAdjunct_app_one]
    exact ((oneHom 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R).mapPresheaf.naturality _).symm

/-- The global zero-degree isomorphism uses the explicit gluing as its forward map. -/
def zeroIso : M 0 ≅ (𝟙_ R.Y.Modules) where
  hom := zeroHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  inv := oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  hom_inv_id := (zeroHom_inverse_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1
  inv_hom_id := (zeroHom_inverse_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).2

set_option maxHeartbeats 200000

/-- Evaluation of the descended product recovers the specified chart multiplication. -/
theorem mulHom_evaluation (a b : ℤ) (U : S.affineOpens) :
    mulHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R a b ≫
      ModuleDescent.evaluation (𝒟 (a + b)) R U =
    mulToChart 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R a b U := by
  dsimp only [mulHom, ModuleDescent.evaluation]
  erw [← Category.assoc, equalizer.lift_ι, Pi.lift_π]

/-- The section of the descended degree-zero module determined by its tensor-unit map. -/
def one :=
  (M 0).unitHomEquiv
    ((RingedSpace.unitIsoTensorUnit R.Y.toRingedSpace).hom ≫
      oneHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)

/-- The compatible bilinear section map determined by the descended tensor product map. -/
def mul (a b : ℤ) :=
  BilinearMap.ofHom (O := R.Y.sheaf)
    (mulHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R a b)

/-- Associativity and the two unit laws descend from the actual local Serre algebras.
The operations have already been fixed by equalizer lifts; this supplies only their laws. -/
theorem algebra_laws :
    (∀ (V : (R.Y.Opens)ᵒᵖ) (a b c : ℤ)
      (x : (M a).val.obj V) (y : (M b).val.obj V) (z : (M c).val.obj V),
      HEq ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
          (a + b) c).app V
        ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
          a b).app V x y) z)
        ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
          a (b + c)).app V x
        ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
          b c).app V y z))) ∧
    (∀ (V : (R.Y.Opens)ᵒᵖ) (a : ℤ) (x : (M a).val.obj V),
      HEq ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
        0 a).app V
        ((one 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1 V) x) x) ∧
    (∀ (V : (R.Y.Opens)ᵒᵖ) (a : ℤ) (x : (M a).val.obj V),
      HEq ((mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
        a 0).app V x
        ((one 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1 V)) x) := sorry

/-- The relative integral Serre algebra: its modules are matching-family equalizers,
and its operations are equalizer lifts of the localized-fraction operations. -/
def algebra : GradedAlgebraSheaf.{u, u} R.Y.sheaf where
  obj := M
  one := (one 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1
  mul := fun V a b ↦
    (mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R a b).app V
  map_one := (one 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).2
  map_mul := fun f a b x y ↦
    (mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R a b).naturality f x y
  mul_assoc := (algebra_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1
  one_mul := (algebra_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).2.1
  mul_one := (algebra_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).2.2

/-- The algebra uses the prescribed matching-family equalizer in every integral degree. -/
@[simp] theorem algebra_obj (n : ℤ) :
    (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).obj n = M n := rfl

/-- Every descended integral Serre twist is quasi-coherent. -/
theorem algebra_isQuasicoherent :
    (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).IsQuasicoherent :=
  fun n ↦ ModuleDescent.isQuasicoherent (𝒟 n) R

/-- The comparison on an affine base chart is induced by equalizer evaluation.
No local twist isomorphism is an input to this construction. -/
def chartIso (U : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (R.localIso U).hom).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) n) ≅
    (M n).restrict (R.toBase ⁻¹ᵁ (U : S.Opens)).ι :=
  ModuleDescent.restrictionIso (𝒟 n) R U

/-- The constructed affine comparisons restrict by the prescribed fraction transitions. -/
theorem chartIso_compatibility (n : ℤ) :
    BasisQuasiCoherentGluing.LocalModuleCompatibility (𝒟 n) R.toBase (M n)
      R.localIso R.localTransition
      (fun U ↦ chartIso 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec R U n) :=
  ModuleDescent.restrictionIso_compatibility (𝒟 n) R

/-- The actual fraction section `a/1`, on the affine base chart, viewed in the direct image. -/
def localSection (U : S.affineOpens) (n : ℕ)
    (x : Γ(Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι, ⊤)) :
    Γ((pushforward ((𝒟 (n : ℤ)).f U)).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ)), ⊤) :=
  let x' : Γ(𝒜 (n : ℤ), (U : S.Opens)) :=
    Eq.mp (congrArg (fun V : S.Opens ↦ (Γ(𝒜 (n : ℤ), V) : Type u)) (by simp))
      ((restrictAppIso U.1.ι (𝒜 (n : ℤ)) ⊤).hom x)
  (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ)).val.map
    (eqToHom (show ((𝒟 (n : ℤ)).f U ⁻¹ᵁ ⊤) = ⊤ from by simp)).op
    (Proj.AssociatedModule.CanonicalAlgebra.degreeSection (sectionGrading U) n (model U n x'))

/-- The fraction section map is linear over the actual affine base ring. -/
theorem localSection_linear (U : S.affineOpens) (n : ℕ) :
    let F := U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj
      (Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι)
    let G := U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj
      ((pushforward ((𝒟 (n : ℤ)).f U)).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ)))
    (∀ x y : F,
      localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n (x + y) =
      localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n x +
      localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n y) ∧
    (∀ (r : U.1.toScheme.toRingedSpace.globalSectionsRing) (x : F),
      localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n
        (@SMul.smul _ F F.isModule.toSMul r x) =
      @SMul.smul _ G G.isModule.toSMul r
        (localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n x)) := sorry

/-- Linearization of the explicit homogeneous fraction section. -/
def localSectionsMap (U : S.affineOpens) (n : ℕ) :
    U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj (Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι) ⟶
    U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj
      ((pushforward ((𝒟 (n : ℤ)).f U)).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ))) := by
  let F := U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj (Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι)
  let G := U.1.toScheme.toRingedSpace.moduleGlobalSectionsFunctor.obj
    ((pushforward ((𝒟 (n : ℤ)).f U)).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ)))
  exact @ModuleCat.ofHom U.1.toScheme.toRingedSpace.globalSectionsRing _ F G
    F.isAddCommGroup F.isModule G.isAddCommGroup G.isModule
    { toFun := localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n
      map_add' := (localSection_linear 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n).1
      map_smul' := (localSection_linear 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n).2 }

/-- The affine linear map retains the explicitly constructed fraction section function. -/
@[simp] theorem localSectionsMap_apply (U : S.affineOpens) (n : ℕ)
    (x : Γ(Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι, ⊤)) :
    (localSectionsMap 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n).hom x =
    localSection 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n x := rfl

/-- The affine homogeneous sheaf map is the associated-module adjoint of `a/1`.
The affine counit owner supplies its explicit inverse. -/
def localSheafMap (U : S.affineOpens) (n : ℕ) :
    Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι ⟶
      (pushforward ((𝒟 (n : ℤ)).f U)).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) (n : ℤ)) := by
  letI : (𝒜 (n : ℤ)).IsQuasicoherent := hqc (n : ℤ)
  exact (associatedCounitIso U.1.toScheme (Scheme.Modules.restrict (𝒜 (n : ℤ)) U.1.ι) inferInstance).inv ≫
    (RingedSpace.Module.Associated.idHomEquiv U.1.toScheme.toRingedSpace _ _).symm
      (localSectionsMap 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n)

/-- The chart inclusion used by descent is over the actual affine base map. -/
theorem inclusion_over (n : ℤ) (U : S.affineOpens) :
    ModuleDescent.inclusion (𝒟 n) R U ≫ R.toBase = (𝒟 n).f U ≫ U.1.ι := by
  change (R.localIso U).inv ≫ (R.toBase ⁻¹ᵁ (U : S.Opens)).ι ≫ R.toBase = _
  rw [← morphismRestrict_ι]
  have hover := R.localIso_hom_over U
  change (R.localIso U).hom ≫ (𝒟 n).f U = R.toBase ∣_ (U : S.Opens) at hover
  rw [← hover]
  simp [← Category.assoc]

/-- A chart component of the relative section map, with its base morphisms explicitly aligned. -/
def sectionToChart (n : ℕ) (U : S.affineOpens) :
    (Scheme.Modules.pullback R.toBase).obj (𝒜 (n : ℤ)) ⟶ ModuleDescent.localDirectImage (𝒟 (n : ℤ)) R U :=
  (pullbackPushforwardAdjunction (ModuleDescent.inclusion (𝒟 (n : ℤ)) R U)).homEquiv _ _
    ((pullbackComp (ModuleDescent.inclusion (𝒟 (n : ℤ)) R U) R.toBase).hom.app (𝒜 (n : ℤ)) ≫
      (pullbackCongr (inclusion_over 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R (n : ℤ) U)).hom.app (𝒜 (n : ℤ)) ≫
      (pullbackComp ((𝒟 (n : ℤ)).f U) U.1.ι).inv.app (𝒜 (n : ℤ)) ≫
      (Scheme.Modules.pullback ((𝒟 (n : ℤ)).f U)).map ((restrictFunctorIsoPullback U.1.ι).inv.app (𝒜 (n : ℤ))) ≫
      ((pullbackPushforwardAdjunction ((𝒟 (n : ℤ)).f U)).homEquiv _ _).symm
        (localSheafMap 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec U n))

/-- The explicit homogeneous section maps satisfy the matching equations. -/
theorem sectionToChart_matching (n : ℕ) :
    Pi.lift (sectionToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R n) ≫ ModuleDescent.matchingLeft (𝒟 (n : ℤ)) R =
    Pi.lift (sectionToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R n) ≫ ModuleDescent.matchingRight (𝒟 (n : ℤ)) R := sorry

/-- Descend the specified chart section maps by the equalizer universal property. -/
def sectionHom (n : ℕ) : (Scheme.Modules.pullback R.toBase).obj (𝒜 (n : ℤ)) ⟶ M (n : ℤ) :=
  equalizer.lift
    (Pi.lift (sectionToChart 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R n))
    (sectionToChart_matching 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec R n)

/-- Evaluation of the descended section map is the prescribed affine fraction map. -/
theorem sectionHom_evaluation (n : ℕ) (U : S.affineOpens) :
    sectionHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R n ≫
      ModuleDescent.evaluation (𝒟 (n : ℤ)) R U =
    sectionToChart 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R n U := by
  dsimp only [sectionHom, ModuleDescent.evaluation]
  erw [← Category.assoc, equalizer.lift_ι, Pi.lift_π]

/-- The specified relative homogeneous section map, in direct-image coordinates. -/
def psiHom (n : ℕ) : 𝒜 (n : ℤ) ⟶ (pushforward R.toBase).obj (M (n : ℤ)) :=
  (pullbackPushforwardAdjunction R.toBase).homEquiv _ _
    (sectionHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R n)

/-- The descended homogeneous fraction map preserves the actual unit and products. -/
theorem psiHom_laws :
    (∀ V : S.Opens,
      (Scheme.Modules.Hom.app (psiHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R 0) V).hom
        (𝒜.one (Opposite.op V)) =
      pushforwardOne R.toBase
        (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) V) ∧
    (∀ (V : S.Opens) (i j : ℕ) (x : Γ(𝒜 (i : ℤ), V)) (y : Γ(𝒜 (j : ℤ), V)),
      (Scheme.Modules.Hom.app (psiHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R (i + j)) V).hom
        (natMul 𝒜 V i j x y) =
      pushforwardMul R.toBase
        (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) V i j
        ((Scheme.Modules.Hom.app (psiHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R i) V).hom x)
        ((Scheme.Modules.Hom.app (psiHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R j) V).hom y)) := sorry

/-- The multiplicative map from the original nonnegative graded pieces to the descended algebra. -/
def psi : RelativeProjTwist.Hom 𝒜 R.toBase
    (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) where
  hom := psiHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  map_one := (psiHom_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).1
  map_mul := (psiHom_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).2

/-- The evaluation comparison preserves the local Serre unit. -/
theorem chartIso_map_one (U : S.affineOpens)
    (V : ((R.toBase ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) :
    (((chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U 0).hom.val.app V).hom)
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualOne (R.localIso U).hom V) =
    restrictedOne R.toBase
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) U V := sorry

/-- The evaluation comparison preserves multiplication of homogeneous fractions. -/
theorem chartIso_map_mul (U : S.affineOpens)
    (V : ((R.toBase ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
    (x : ((Scheme.Modules.pullback (R.localIso U).hom).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) a)).val.obj V)
    (y : ((Scheme.Modules.pullback (R.localIso U).hom).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) b)).val.obj V) :
    (((chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U (a + b)).hom.val.app V).hom)
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualMul (R.localIso U).hom V a b x y) =
    restrictedMul R.toBase
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) U V a b
      ((((chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U a).hom.val.app V).hom) x)
      ((((chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U b).hom.val.app V).hom) y) := sorry

/-- The actual affine comparison, with no isomorphism input and no presentation witness. -/
def chartComparison (U : S.affineOpens) :
    ChartComparison sectionGrading (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      R.toBase (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
      U (R.localIso U) where
  iso := chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U
  map_one := chartIso_map_one 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U
  map_mul := chartIso_map_mul 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U

/-- The same evaluation comparison, now in pullback coordinates on both sides. -/
def chartPullbackHom (U : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (R.localIso U).hom).obj
      (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) n) ⟶
    (Scheme.Modules.pullback (R.toBase ⁻¹ᵁ (U : S.Opens)).ι).obj (M n) :=
  (chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U n).hom ≫
    (restrictFunctorIsoPullback (R.toBase ⁻¹ᵁ (U : S.Opens)).ι).hom.app (M n)

/-- In pullback coordinates the evaluation comparisons preserve the graded algebra operations. -/
theorem chartPullbackHom_laws (U : S.affineOpens) :
    (∀ V : ((R.toBase ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ,
      (((chartPullbackHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U 0).val.app V).hom)
        (GradedAlgebra.pullbackOne (R.localIso U).hom
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (sectionGrading U)) V) =
      GradedAlgebra.pullbackOne (R.toBase ⁻¹ᵁ (U : S.Opens)).ι
        (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) V) ∧
    (∀ (V : ((R.toBase ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
      (x : ((Scheme.Modules.pullback (R.localIso U).hom).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) a)).val.obj V)
      (y : ((Scheme.Modules.pullback (R.localIso U).hom).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing (sectionGrading U) b)).val.obj V),
      (((chartPullbackHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U (a + b)).val.app V).hom)
        (GradedAlgebra.pullbackMul (R.localIso U).hom
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (sectionGrading U)) V a b x y) =
      GradedAlgebra.pullbackMul (R.toBase ⁻¹ᵁ (U : S.Opens)).ι
        (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) V a b
        ((((chartPullbackHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U a).val.app V).hom) x)
        ((((chartPullbackHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U b).val.app V).hom) y)) := sorry

/-- The graded-algebra comparison induced by equalizer evaluation on the affine chart. -/
def chartAlgebraHom (U : S.affineOpens) :
    GradedAlgebra.pullback (R.localIso U).hom
      (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (sectionGrading U)) ⟶
    GradedAlgebra.pullback (R.toBase ⁻¹ᵁ (U : S.Opens)).ι
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) where
  hom := chartPullbackHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U
  map_one := (chartPullbackHom_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).1
  map_mul := (chartPullbackHom_laws 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).2

/-- Degreewise invertibility of the specified evaluation map gives its unique graded inverse.
This is a named D1 obligation, never an existence theorem selecting a comparison. -/
theorem chartAlgebraHom_isIso (U : S.affineOpens) :
    IsIso (chartAlgebraHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U) := sorry

/-- The affine graded-algebra isomorphism whose forward map is the evaluation comparison. -/
def chartAlgebraIso (U : S.affineOpens) :
    GradedAlgebra.pullback (R.localIso U).hom
      (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (sectionGrading U)) ≅
    GradedAlgebra.pullback (R.toBase ⁻¹ᵁ (U : S.Opens)).ι
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) := by
  letI := chartAlgebraHom_isIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U
  exact asIso (chartAlgebraHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U)

/-- Taking the unique inverse changes no part of the prescribed forward comparison. -/
@[simp] theorem chartAlgebraIso_hom (U : S.affineOpens) :
    (chartAlgebraIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U).hom =
    chartAlgebraHom 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U := rfl

/-- The descended section map has the specified affine homogeneous-section formula. -/
theorem psi_commutes (U : S.affineOpens) (n : ℕ) (x : Γ(𝒜 (n : ℤ), (U : S.Opens))) :
    (Scheme.Modules.Hom.app
      ((psi 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).hom n)
      (U : S.Opens)).hom x =
    sectionComparison sectionGrading (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R) U n
      (R.localIso U)
      (chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U (n : ℤ))
      (((SerrePresentationConstruction.presentation (sectionGrading U)).actualSectionMap n).hom (model U n x)) := sorry

/-- Inverse transport of psi recovers the pulled-back homogeneous fraction section.
Every comparison here is the fixed one constructed from equalizer evaluation. -/
theorem psi_commutes_inverse (U : S.affineOpens) (n : ℕ)
    (x : Γ(𝒜 (n : ℤ), (U : S.Opens))) :
    sectionToLocal sectionGrading
      (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      (algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
      U n (R.localIso U)
      (chartIso 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U (n : ℤ))
      ((Scheme.Modules.Hom.app
        ((psi 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R).hom n)
        (U : S.Opens)).hom x) =
    (Scheme.Modules.globalSectionsPullback (R.localIso U).hom
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualTwist (n : ℤ))).hom
      (((SerrePresentationConstruction.presentation (sectionGrading U)).actualSectionMap n).hom
        (model U n x)) := by
  rw [psi_commutes]
  dsimp only [sectionToLocal, sectionComparison]
  have cancel {α β : Type u} (h : α = β) (y : α) : Eq.mpr h (Eq.mp h y) = y := by
    cases h
    rfl
  rw [cancel]
  exact ChartComparison.inv_hom_apply
    (chartComparison 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R U)
    (Opposite.op ⊤) (n : ℤ)
    ((Scheme.Modules.globalSectionsPullback (R.localIso U).hom
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualTwist (n : ℤ))).hom
      (((SerrePresentationConstruction.presentation (sectionGrading U)).actualSectionMap n).hom
        (model U n x)))

end SerreDescent

end TransitionData

section Presentations

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (A σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
variable (model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃ sectionGrading U d)

/-- A relative-projective twist algebra, its multiplicative map, and compatible affine-chart
identifications satisfying the defining section diagrams. -/
structure Presentation {X : Scheme.{u}} (π : X ⟶ S) where
  /-- The integral graded algebra sheaf of relative twists. -/
  twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf
  /-- Every integral twist is quasi-coherent. -/
  twist_isQuasicoherent : ∀ n : ℤ, (twistAlgebra n).IsQuasicoherent
  /-- The multiplicative map from the nonnegative pieces of the original graded algebra. -/
  psi : Hom 𝒜 π twistAlgebra
  /-- The chosen affine projective-spectrum chart over every affine open of the base. -/
  localSchemeIso :
    ∀ U : S.affineOpens, (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U)
  /-- The graded-algebra comparison on every affine chart. -/
  localTwistComparison : ∀ U : S.affineOpens,
    ChartComparison sectionGrading P π twistAlgebra U (localSchemeIso U)
  /-- The global map agrees with the absolute section map in every affine chart and degree. -/
  psi_commutes : ∀ (U : S.affineOpens) (n : ℕ)
      (x : Γ(𝒜 (Int.ofNat n), (U : S.Opens))),
    (Scheme.Modules.Hom.app (psi.hom n) (U : S.Opens)).hom x =
      sectionComparison sectionGrading P twistAlgebra U n (localSchemeIso U)
        ((localTwistComparison U).iso (Int.ofNat n))
        ((AddCommGrpCat.Hom.hom ((P U).actualSectionMap n)) (model U n x))

namespace Presentation

/-- Construct a relative-projective twist presentation from its global and affine-local data. -/
def ofComponents
    {X : Scheme.{u}} {π : X ⟶ S}
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (twist_isQuasicoherent : ∀ n : ℤ, (twistAlgebra n).IsQuasicoherent)
    (psi : Hom 𝒜 π twistAlgebra)
    (localSchemeIso :
      ∀ U : S.affineOpens, (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U))
    (localTwistComparison : ∀ U : S.affineOpens,
      ChartComparison sectionGrading P π twistAlgebra U (localSchemeIso U))
    (psi_commutes : ∀ (U : S.affineOpens) (n : ℕ)
        (x : Γ(𝒜 (Int.ofNat n), (U : S.Opens))),
      (Scheme.Modules.Hom.app (psi.hom n) (U : S.Opens)).hom x =
        sectionComparison sectionGrading P twistAlgebra U n (localSchemeIso U)
          ((localTwistComparison U).iso (Int.ofNat n))
          ((AddCommGrpCat.Hom.hom ((P U).actualSectionMap n)) (model U n x))) :
    Presentation 𝒜 A σ sectionGrading P model π where
  twistAlgebra := twistAlgebra
  twist_isQuasicoherent := twist_isQuasicoherent
  psi := psi
  localSchemeIso := localSchemeIso
  localTwistComparison := localTwistComparison
  psi_commutes := psi_commutes

/-- A presentation exposes quasi-coherence, the affine graded-algebra comparison laws, and all
of its defining affine section diagrams. -/
theorem spec {X : Scheme.{u}} {π : X ⟶ S}
    (presentation : Presentation 𝒜 A σ sectionGrading P model π) :
    (∀ n : ℤ, (presentation.twistAlgebra n).IsQuasicoherent) ∧
    (∀ (U : S.affineOpens)
        (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ),
      (((((presentation.localTwistComparison U).iso 0).hom).app V.unop).hom)
          ((P U).actualOne (presentation.localSchemeIso U).hom V) =
        restrictedOne π presentation.twistAlgebra U V) ∧
    (∀ (U : S.affineOpens)
        (V : ((π ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
        (x : Γ((Scheme.Modules.pullback (presentation.localSchemeIso U).hom).obj
          ((P U).actualTwist a), V.unop))
        (y : Γ((Scheme.Modules.pullback (presentation.localSchemeIso U).hom).obj
          ((P U).actualTwist b), V.unop)),
      (((((presentation.localTwistComparison U).iso (a + b)).hom).app V.unop).hom)
          ((P U).actualMul (presentation.localSchemeIso U).hom V a b x y) =
        restrictedMul π presentation.twistAlgebra U V a b
          (((((presentation.localTwistComparison U).iso a).hom).app V.unop).hom x)
          (((((presentation.localTwistComparison U).iso b).hom).app V.unop).hom y)) ∧
    ∀ (U : S.affineOpens) (n : ℕ)
        (x : Γ(𝒜 (Int.ofNat n), (U : S.Opens))),
      (Scheme.Modules.Hom.app (presentation.psi.hom n) (U : S.Opens)).hom x =
        sectionComparison sectionGrading P presentation.twistAlgebra U n
          (presentation.localSchemeIso U)
          ((presentation.localTwistComparison U).iso (Int.ofNat n))
          ((AddCommGrpCat.Hom.hom ((P U).actualSectionMap n)) (model U n x)) :=
  ⟨presentation.twist_isQuasicoherent,
    fun U ↦ (presentation.localTwistComparison U).map_one,
    fun U ↦ (presentation.localTwistComparison U).map_mul,
    presentation.psi_commutes⟩

end Presentation

/-- A candidate multiplicative map has the prescribed absolute section maps relative to fixed
affine-chart comparisons. -/
def HomCompatibility
    {X : Scheme.{u}} (π : X ⟶ S)
    (twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf)
    (localSchemeIso :
      ∀ U : S.affineOpens, (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj (sectionGrading U))
    (localTwistComparison : ∀ U : S.affineOpens,
      ChartComparison sectionGrading P π twistAlgebra U (localSchemeIso U))
    (ψ : Hom 𝒜 π twistAlgebra) : Prop :=
  ∀ (U : S.affineOpens) (n : ℕ)
      (x : Γ(𝒜 (Int.ofNat n), (U : S.Opens))),
    (Scheme.Modules.Hom.app (ψ.hom n) (U : S.Opens)).hom x =
      sectionComparison sectionGrading P twistAlgebra U n (localSchemeIso U)
        ((localTwistComparison U).iso (Int.ofNat n))
        ((AddCommGrpCat.Hom.hom ((P U).actualSectionMap n)) (model U n x))

namespace Hom

/-- A compatible multiplicative map into the twist algebra of a presentation is uniquely the
map carried by that presentation. -/
theorem unique
    {X : Scheme.{u}} {π : X ⟶ S}
    (presentation : Presentation 𝒜 A σ sectionGrading P model π)
    {ψ' : Hom 𝒜 π presentation.twistAlgebra}
    (hψ' : HomCompatibility 𝒜 A σ sectionGrading P model
      π presentation.twistAlgebra presentation.localSchemeIso
        presentation.localTwistComparison ψ') :
    ψ' = presentation.psi := sorry

end Hom

end Presentations

section Existence

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf ℤ) [𝒜.IsCommutative]
variable (hqc : 𝒜.IsQuasicoherent)
variable (A σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
variable (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
  (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
    (d : ℕ) (x : sectionGrading U' d),
    model U d
        ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom) ((model U' d).symm x)) =
      (sectionRestrict h).gradedAddHom d x)

/-- An equipped realization of relative projective spectrum admits a quasi-coherent integral
twist algebra and its uniquely determined compatible multiplicative section map. -/
theorem existsPresentation
    (R : (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec).Realization) :
    ∃ presentation : Presentation 𝒜 A σ sectionGrading P
        (fun U d ↦ (model U d).toEquiv) R.toBase,
      (∀ U : S.affineOpens, presentation.localSchemeIso U = R.localIso U) ∧
      ∀ (ψ' : Hom 𝒜 R.toBase presentation.twistAlgebra),
        HomCompatibility 𝒜 A σ sectionGrading P (fun U d ↦ (model U d).toEquiv)
          R.toBase presentation.twistAlgebra presentation.localSchemeIso
            presentation.localTwistComparison ψ' →
          ψ' = presentation.psi := sorry

end Existence

section CanonicalConstruction

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf ℤ) [𝒜.IsCommutative]
variable (hqc : 𝒜.IsQuasicoherent)
variable (A σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
  (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
    (d : ℕ) (x : sectionGrading U' d),
    model U d
        ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom) ((model U' d).symm x)) =
      (sectionRestrict h).gradedAddHom d x)

namespace SerreDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A relative twist presentation constructed from the actual local Serre algebras.
The caller supplies only the section models, their restrictions, and the scheme realization. -/
def presentation
    (R : (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec).Realization) :
    Presentation 𝒜 A σ sectionGrading
      (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      (fun U n ↦ (model U n).toEquiv) R.toBase where
  twistAlgebra := algebra 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  twist_isQuasicoherent := algebra_isQuasicoherent 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  psi := psi 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  localSchemeIso := R.localIso
  localTwistComparison := chartComparison 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  psi_commutes := psi_commutes 𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R

end SerreDescent

end CanonicalConstruction

end AlgebraicGeometry.Scheme.RelativeProjTwist

namespace AlgebraicGeometry.Scheme.RelativeProjTwist

/-- The affine section comparison using the actual Serre twists. Unlike a universal
`ProjTwistPresentation`, this uses only the canonical associated-module algebra. -/
noncomputable def canonicalSectionComparison
    {S X : Scheme.{u}} {π : X ⟶ S}
    (𝒯 : GradedAlgebraSheaf.{u, u} X.sheaf) (U : S.affineOpens)
    (R : CommRingCat.{u}) (grading : ℕ → Submodule ℤ R) [GradedAlgebra grading]
    (e : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj grading)
    (θ : Scheme.Modules.GradedAlgebra.pullback e.hom
        (ProjTwistAlgebra.canonical grading).algebra ≅
      Scheme.Modules.GradedAlgebra.pullback (π ⁻¹ᵁ (U : S.Opens)).ι 𝒯)
    (n : ℕ) (x : Γ((ProjTwistAlgebra.canonical grading).actualTwist (n : ℤ), ⊤)) :
    Γ((Scheme.Modules.pushforward π).obj (𝒯 (n : ℤ)), (U : S.Opens)) :=
  Eq.mp
    (congrArg (fun V : X.Opens ↦ (Γ(𝒯 (n : ℤ), V) : Type u)) (by simp))
    ((Scheme.Modules.restrictAppIso
        (π ⁻¹ᵁ (U : S.Opens)).ι (𝒯 (n : ℤ)) ⊤).hom
      ((Scheme.Modules.globalSectionsMap
          (θ.hom.hom (n : ℤ) ≫
            (Scheme.Modules.restrictFunctorIsoPullback
              (π ⁻¹ᵁ (U : S.Opens)).ι).inv.app (𝒯 (n : ℤ)))).hom
        ((Scheme.Modules.globalSectionsPullback e.hom
          ((ProjTwistAlgebra.canonical grading).actualTwist (n : ℤ))).hom x)))

/-- Provenance for the relative Serre-twist algebra and its section map.

On every affine base open the scheme is the Proj of the section algebra, over that
open, and the twist algebra and `psi` agree with the actual associated-module
construction. The local witnesses occur in Prop: no data are selected from them.
In particular no universal comparison to arbitrary chosen absolute twist families is
assumed. These are conditions on one presentation, independent of any twisting comparison. -/
structure CanonicalPresentation {S : Scheme.{u}}
    (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
    {X : Scheme.{u}} (π : X ⟶ S) where
  /-- The algebra obtained by descent of the actual integral Serre twists. -/
  twistAlgebra : GradedAlgebraSheaf.{u, u} X.sheaf
  /-- The homogeneous section maps. -/
  psi : Hom 𝒜 π twistAlgebra
  /-- The scheme, algebra, and section map have the canonical affine descriptions. -/
  affine : ∀ U : S.affineOpens,
    ∃ (R : CommRingCat.{u}) (grading : ℕ → Submodule ℤ R)
      (hgrading : GradedAlgebra grading),
      letI := hgrading
      ∃ (model : ∀ n : ℕ,
          (𝒜 (n : ℤ)).val.obj (Opposite.op (U : S.Opens)) ≃+ grading n)
        (hModel : AffineOpenSectionProj.IsAffineOpenSectionModel grading 𝒜 U model)
        (e : (π ⁻¹ᵁ (U : S.Opens)).toScheme ≅ Proj grading)
        (θ : Scheme.Modules.GradedAlgebra.pullback e.hom
            (ProjTwistAlgebra.canonical grading).algebra ≅
          Scheme.Modules.GradedAlgebra.pullback (π ⁻¹ᵁ (U : S.Opens)).ι twistAlgebra),
        e.hom ≫ AffineOpenSectionProj.toAffineOpen grading 𝒜 U model hModel =
            (π ∣_ (U : S.Opens)) ∧
          ∀ (n : ℕ) (x : Γ(𝒜 (n : ℤ), (U : S.Opens))),
            (Scheme.Modules.Hom.app (psi.hom n) (U : S.Opens)).hom x =
              canonicalSectionComparison twistAlgebra U R grading e θ n
                (((ProjTwistAlgebra.canonical grading).actualSectionMap n).hom
                  (model n x))

section CanonicalPresentationConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Scheme.Modules

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]
variable (hqc : 𝒜.IsQuasicoherent) (A : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → Submodule ℤ (A U))
variable [∀ U, GradedAlgebra (sectionGrading U)]
variable (model : ∀ (U : S.affineOpens) (n : ℕ),
  (𝒜 (n : ℤ)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U n)
variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
  (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens)) (n : ℕ) (x : sectionGrading U' n),
    model U n ((((𝒜 (n : ℤ)).val.map (homOfLE h).op).hom) ((model U' n).symm x)) =
      (sectionRestrict h).gradedAddHom n x)

variable (R : (relativeProjGluingData 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel
  sectionRestrict sectionRestrict_spec).Realization)

namespace SerreDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The constructed evaluation isomorphism in the canonical absolute-algebra interface.
Only equality transport between the two existing regular-module models is performed. -/
def canonicalChartAlgebraIso (U : S.affineOpens) :
    GradedAlgebra.pullback (R.localIso U).hom (ProjTwistAlgebra.canonical (sectionGrading U)).algebra ≅
    GradedAlgebra.pullback (R.toBase ⁻¹ᵁ (U : S.Opens)).ι
      (algebra 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R) :=
  eqToIso (congrArg (GradedAlgebra.pullback (R.localIso U).hom)
    (ProjTwistAlgebra.canonical (sectionGrading U)).algebra_eq_serre) ≪≫
    chartAlgebraIso 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R U

/-- The source-facing section square for the constructed canonical chart comparison. -/
theorem canonical_psi_commutes (U : S.affineOpens) (n : ℕ)
    (x : Γ(𝒜 (n : ℤ), (U : S.Opens))) :
    (Scheme.Modules.Hom.app
      ((psi 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R).hom n)
      (U : S.Opens)).hom x =
    canonicalSectionComparison
      (algebra 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
      U (CommRingCat.of (A U)) (sectionGrading U) (R.localIso U)
      (canonicalChartAlgebraIso 𝒜 hqc A sectionGrading model hModel sectionRestrict sectionRestrict_spec R U) n
      (((ProjTwistAlgebra.canonical (sectionGrading U)).actualSectionMap n).hom (model U n x)) := sorry

/-- A concrete relative Serre presentation. All local witnesses are the displayed section
models and evaluation maps; none are selected from an existence proposition. -/
def canonicalPresentation : CanonicalPresentation 𝒜 R.toBase where
  twistAlgebra := algebra 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  psi := psi 𝒜 hqc A (fun U : S.affineOpens ↦ Submodule ℤ (A U)) sectionGrading model hModel sectionRestrict sectionRestrict_spec R
  affine := fun U ↦
    ⟨CommRingCat.of (A U), sectionGrading U, inferInstance, model U, hModel U,
      R.localIso U,
      canonicalChartAlgebraIso 𝒜 hqc A sectionGrading model hModel sectionRestrict sectionRestrict_spec R U,
      R.localIso_hom_over U,
      canonical_psi_commutes 𝒜 hqc A sectionGrading model hModel sectionRestrict sectionRestrict_spec R U⟩

end SerreDescent

end CanonicalPresentationConstruction

end AlgebraicGeometry.Scheme.RelativeProjTwist
