module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk

/-!
# Module stalks in the function field

This file provides the linear section-to-stalk germ map and its affine quasicoherent localization
property, together with a canonical comparison with global sections of the actual pullback to
the spectrum of a local ring. It also bundles the canonical specialization map from a module stalk to the stalk at the
generic point and records its functoriality and localization property.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The canonical linear germ map on any open, with stalk scalars restricted along the
structure-sheaf germ. -/
noncomputable def sectionToStalk (ℱ : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U) :
    Γ(ℱ, U) →ₗ[Γ(X, U)]
      (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj
        (RingedSpace.stalkModuleCat ℱ x) :=
  (PresheafOfModules.germToStalk ℱ.val x U hx).hom

/-- The linear germ map uses the usual germ of the underlying additive presheaf. -/
@[simp]
theorem sectionToStalk_apply (ℱ : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U)
    (m : Γ(ℱ, U)) :
    sectionToStalk ℱ U x hx m = ℱ.presheaf.germ U x hx m := rfl

set_option maxHeartbeats 800000 in
/-- On an affine open, the germ map of a quasicoherent module sheaf is localization at
the complement of the prime corresponding to the point. This holds on any scheme. -/
theorem isLocalizedModule_sectionToStalk (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U))
    (hp : hU.fromSpec p ∈ U) :
    IsLocalizedModule p.asIdeal.primeCompl (sectionToStalk ℱ U (hU.fromSpec p) hp) := by
  classical
  -- Local instance justification (proof-local temporary data): expose the section-to-stalk
  -- algebra map while comparing the affine tilde model with the given module sheaf.
  letI : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    (X.presheaf.germ U (hU.fromSpec p) hp).hom.toAlgebra
  let G : (Spec (.of Γ(X, U))).Modules := ℱ.restrict hU.fromSpec
  let M₀ : ModuleCat Γ(X, U) := moduleSpecΓFunctor.obj G
  let f₀ : M₀ →ₗ[Γ(X, U)]
      (ModuleCat.of Γ(X, U) ((tilde M₀).presheaf.stalk p)) :=
    (tilde.toStalk M₀ p).hom
  let eIn : Γ(ℱ, U) ≃ₗ[Γ(X, U)] M₀ := by
    let htop : hU.fromSpec ''ᵁ (⊤ : (Spec (.of Γ(X, U))).Opens) = U :=
      hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec
    -- Local instance justification (defeq pin): expose the transported section module on the
    -- image of the top open while constructing the canonical restriction equivalence.
    letI imageModule : Module Γ(X, hU.fromSpec ''ᵁ
        (⊤ : (Spec (.of Γ(X, U))).Opens))
        Γ(ℱ, hU.fromSpec ''ᵁ (⊤ : (Spec (.of Γ(X, U))).Opens)) := inferInstance
    let eEq := ℱ.val.presheaf.mapIso (eqToIso htop).op
    let eIso := eEq ≪≫ (ℱ.restrictAppIso hU.fromSpec ⊤).symm
    let eAdd : Γ(ℱ, U) ≃+ M₀ :=
      { toFun := eIso.hom
        invFun := eIso.inv
        left_inv := eIso.hom_inv_id_apply
        right_inv := eIso.inv_hom_id_apply
        map_add' := fun a b ↦ eIso.hom.hom.map_add a b }
    refine { eAdd with map_smul' := ?_ }
    intro r m
    change (ℱ.restrictAppIso hU.fromSpec ⊤).inv
        (ℱ.val.map (eqToHom htop).op (r • m)) =
      r • (ℱ.restrictAppIso hU.fromSpec ⊤).inv
        (ℱ.val.map (eqToHom htop).op m)
    apply (ConcreteCategory.bijective_of_isIso
      (ℱ.restrictAppIso hU.fromSpec ⊤).hom).1
    change ℱ.val.presheaf.map (eqToHom htop).op (r • m) =
      imageModule.smul ((hU.fromSpec.appIso ⊤).inv
          ((Spec Γ(X, U)).presheaf.map (homOfLE le_rfl).op
            ((Scheme.ΓSpecIso Γ(X, U)).inv r)))
        (ℱ.val.presheaf.map (eqToHom htop).op m)
    have hmap :
        ℱ.val.presheaf.map (eqToHom htop).op (r • m) =
          imageModule.smul (X.presheaf.map (eqToHom htop).op r)
            (ℱ.val.presheaf.map (eqToHom htop).op m) := by
      exact ℱ.val.map_smul (eqToHom htop).op r m
    rw [hmap]
    congr 1
    apply (ConcreteCategory.bijective_of_isIso
      (hU.fromSpec.appIso ⊤).hom).1
    rw [Iso.inv_hom_id_apply]
    change (X.presheaf.map (eqToHom htop).op ≫
        (hU.fromSpec.appIso ⊤).hom) r =
      ((Scheme.ΓSpecIso Γ(X, U)).inv ≫
        (Spec Γ(X, U)).presheaf.map (homOfLE le_rfl).op) r
    simp only [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    simp [Scheme.Hom.appLE, hU.fromSpec_app_self]
    convert rfl using 1
    rw [← (Spec Γ(X, U)).presheaf.map_comp_apply]
    simp only [Subsingleton.elim _
        (𝟙 (Opposite.op (⊤ : (Spec Γ(X, U)).Opens)))]
    exact (congrArg (fun k ↦ k ((Scheme.ΓSpecIso Γ(X, U)).inv r))
      ((Spec Γ(X, U)).presheaf.map_id
        (Opposite.op (⊤ : (Spec Γ(X, U)).Opens)))).symm
  let eOut :
      (ModuleCat.of Γ(X, U) ((tilde M₀).presheaf.stalk p)) ≃ₗ[Γ(X, U)]
        (ModuleCat.restrictScalars
          (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)))).obj
            (RingedSpace.stalkModuleCat ℱ (hU.fromSpec p)) := by
    -- Local instance justification (proof-local temporary data): restriction preserves the
    -- given quasicoherence while constructing the stalk comparison.
    haveI : G.IsQuasicoherent := inferInstance
    -- Local instance justification (proof-local temporary data): the affine tilde comparison
    -- is invertible for the restricted quasicoherent module.
    haveI hFrom : IsIso G.fromTildeΓ := inferInstance
    let A := (Spec Γ(X, U)).presheaf.stalk p
    let N₁ := RingedSpace.stalkModuleCat (tilde M₀) p
    let N₀ := RingedSpace.stalkModuleCat G p
    let N₂ := RingedSpace.stalkModuleCat ℱ (hU.fromSpec p)
    let hAN₀ : Module A N₀ := inferInstance
    let hXN₂ : Module (X.presheaf.stalk (hU.fromSpec p)) N₂ := inferInstance
    -- Local instance justification (defeq pin): expose the canonical section-to-stalk algebra
    -- map on the affine spectrum.
    letI : Algebra Γ(X, U) A :=
      ((Scheme.ΓSpecIso Γ(X, U)).inv ≫
        (Spec Γ(X, U)).presheaf.germ ⊤ p (by simp)).hom.toAlgebra
    -- Local instance justification (defeq pin): restrict the tilde stalk scalars along the
    -- affine stalk algebra map.
    letI : Module Γ(X, U) N₁ := Module.compHom N₁ (algebraMap Γ(X, U) A)
    -- Local instance justification (defeq pin): restrict the module stalk scalars along the
    -- affine stalk algebra map.
    letI : Module Γ(X, U) N₀ := Module.compHom N₀ (algebraMap Γ(X, U) A)
    -- Local instance justification (defeq pin): restrict the target stalk scalars along its
    -- section algebra map.
    letI : Module Γ(X, U) N₂ :=
      Module.compHom N₂ (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)))
    -- Local instance justification (defeq pin): record the canonical scalar tower for the
    -- tilde stalk.
    letI : IsScalarTower Γ(X, U) A N₁ := .of_algebraMap_smul fun _ _ ↦ rfl
    -- Local instance justification (defeq pin): record the canonical scalar tower for the
    -- restricted module stalk.
    letI : IsScalarTower Γ(X, U) A N₀ := .of_algebraMap_smul fun _ _ ↦ rfl
    -- Local instance justification (defeq pin): record the canonical scalar tower for the
    -- target stalk.
    letI : IsScalarTower Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) N₂ :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    let eFrom : tilde M₀ ≅ G := @asIso _ _ _ _ G.fromTildeΓ hFrom
    let e₁ := ((RingedSpace.stalkModuleFunctor p).mapIso eFrom).toLinearEquiv
      |>.restrictScalars Γ(X, U)
    let e₂ :
        (ModuleCat.of Γ(X, U) N₀) ≃ₗ[Γ(X, U)]
          (ModuleCat.restrictScalars
            (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)))).obj
              (RingedSpace.stalkModuleCat ℱ (hU.fromSpec p)) := by
      let eIso := (Scheme.Modules.restrictStalkNatIso hU.fromSpec p).app ℱ
      let eAdd : N₀ ≃+ RingedSpace.stalkModuleCat ℱ (hU.fromSpec p) :=
        eIso.addCommGroupIsoToAddEquiv
      refine { eAdd with map_smul' := ?_ }
      intro r n
      obtain ⟨V, hpV, s, rfl⟩ := G.presheaf.exists_germ_eq n
      dsimp only [eAdd]
      let rV : Γ(Spec (.of Γ(X, U)), V) :=
        (Spec Γ(X, U)).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso Γ(X, U)).inv r)
      have hr : algebraMap Γ(X, U) A r =
          (Spec Γ(X, U)).presheaf.germ V p hpV rV := by
        change ((Scheme.ΓSpecIso Γ(X, U)).inv ≫
          (Spec Γ(X, U)).presheaf.germ ⊤ p (by simp)) r = _
        exact ((Spec Γ(X, U)).presheaf.germ_res_apply
          (homOfLE le_top) p hpV ((Scheme.ΓSpecIso Γ(X, U)).inv r)).symm
      have hleft : r • (show N₀ from G.presheaf.germ V p hpV s) =
          (show N₀ from G.presheaf.germ V p hpV (rV • s)) := by
        -- Local instance justification (defeq pin): restore the native stalk-module structure
        -- for this scalar computation.
        letI : Module ((Spec Γ(X, U)).presheaf.stalk p) N₀ := hAN₀
        change (algebraMap Γ(X, U) ((Spec Γ(X, U)).presheaf.stalk p) r) •
            (show N₀ from G.presheaf.germ V p hpV s) = _
        rw [hr]
        exact (PresheafOfModules.germ_smul G.val p V hpV rV s).symm
      rw [hleft]
      change eIso.hom (G.presheaf.germ V p hpV (rV • s)) = _
      have hnat := ConcreteCategory.congr_hom
        (Scheme.Modules.germ_restrictStalkNatIso_hom_app hU.fromSpec p ℱ hpV) (rV • s)
      have hnat' : eIso.hom (G.presheaf.germ V p hpV (rV • s)) =
          ℱ.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) (by simpa) (rV • s) := by
        convert hnat using 1 <;> simp only [ConcreteCategory.comp_apply] <;> rfl
      rw [hnat']
      have hnat_s := ConcreteCategory.congr_hom
        (Scheme.Modules.germ_restrictStalkNatIso_hom_app hU.fromSpec p ℱ hpV) s
      have hnat_s' : eIso.hom (G.presheaf.germ V p hpV s) =
          ℱ.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) (by simpa) s := by
        convert hnat_s using 1 <;> simp only [ConcreteCategory.comp_apply] <;> rfl
      have hsection :
          ℱ.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) (by simpa)
              ((ℱ.restrictAppIso hU.fromSpec V).hom s) =
            eIso.hom (G.presheaf.germ V p hpV s) := by
        convert hnat_s'.symm using 1 <;> rfl
      have hscalar :
          X.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) (by simpa)
              ((hU.fromSpec.appIso V).inv rV) =
            algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) r := by
        change X.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) _
            ((hU.fromSpec.appIso V).inv rV) = X.presheaf.germ U (hU.fromSpec p) hp r
        apply (ConcreteCategory.bijective_of_isIso (hU.fromSpec.stalkMap p)).1
        rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply]
        change (((hU.fromSpec.appIso V).inv ≫ hU.fromSpec.app (hU.fromSpec ''ᵁ V) ≫
            (Spec Γ(X, U)).presheaf.germ
              (hU.fromSpec ⁻¹ᵁ hU.fromSpec ''ᵁ V) p _) rV) =
          ((hU.fromSpec.app U ≫ (Spec Γ(X, U)).presheaf.germ
              (hU.fromSpec ⁻¹ᵁ U) p _) r)
        rw [Scheme.Hom.appIso_inv_app_assoc, hU.fromSpec_app_self]
        simp only [Category.assoc]
        rw [TopCat.Presheaf.germ_res, TopCat.Presheaf.germ_res]
        exact hr.symm
      have hfinal :
          ℱ.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) (by simpa) (rV • s) =
            r • (show N₂ from eIso.hom (G.presheaf.germ V p hpV s)) := by
        -- Local instance justification (defeq pin): restore the native target-stalk module
        -- structure for the final scalar calculation.
        letI : Module (X.presheaf.stalk (hU.fromSpec p)) N₂ := hXN₂
        change ℱ.presheaf.germ (hU.fromSpec ''ᵁ V) (hU.fromSpec p) _
            ((ℱ.restrictAppIso hU.fromSpec V).hom (rV • s)) =
          (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) r) •
            (show N₂ from eIso.hom (G.presheaf.germ V p hpV s))
        rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
        refine (PresheafOfModules.germ_smul ℱ.val (hU.fromSpec p)
          (hU.fromSpec ''ᵁ V) _ ((hU.fromSpec.appIso V).inv rV)
          ((ℱ.restrictAppIso hU.fromSpec V).hom s)).trans ?_
        exact (congrArg (fun a : X.presheaf.stalk (hU.fromSpec p) ↦
          a • (show N₂ from ℱ.presheaf.germ (hU.fromSpec ''ᵁ V)
            (hU.fromSpec p) _ ((ℱ.restrictAppIso hU.fromSpec V).hom s))) hscalar).trans
          (congrArg (fun m : N₂ ↦
            (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) r) • m) hsection)
      exact hfinal
    exact e₁.trans e₂
  let g := eOut.toLinearMap ∘ₗ f₀ ∘ₗ eIn.toLinearMap
  -- Local instance justification (proof-local temporary data): transport localization across
  -- the source linear equivalence.
  haveI : IsLocalizedModule p.asIdeal.primeCompl (f₀ ∘ₗ eIn.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right p.asIdeal.primeCompl f₀ eIn
  -- Local instance justification (proof-local temporary data): transport localization across
  -- the target linear equivalence.
  haveI : IsLocalizedModule p.asIdeal.primeCompl g :=
    IsLocalizedModule.of_linearEquiv p.asIdeal.primeCompl
      (f₀ ∘ₗ eIn.toLinearMap) eOut
  have hgf : g =
      sectionToStalk ℱ U (hU.fromSpec p) hp := by
    apply LinearMap.ext
    intro m
    dsimp only [g, LinearMap.comp_apply]
    change ((Scheme.Modules.restrictStalkNatIso hU.fromSpec p).hom.app ℱ)
        ((RingedSpace.stalkModuleFunctor p).map G.fromTildeΓ
          (tilde.toStalk M₀ p (eIn m))) = ℱ.presheaf.germ U (hU.fromSpec p) hp m
    have hstalk :
        (RingedSpace.stalkModuleFunctor p).map G.fromTildeΓ
            (tilde.toStalk M₀ p (eIn m)) =
          G.presheaf.germ ⊤ p (by simp) (eIn m) := by
      calc
        _ = G.presheaf.germ ⊤ p (by simp)
              (((Scheme.Modules.toPresheaf (Spec (.of Γ(X, U)))).map G.fromTildeΓ).app
                (Opposite.op ⊤) (tilde.toOpen M₀ ⊤ (eIn m))) := by
            exact TopCat.Presheaf.stalkFunctor_map_germ_apply
              (F := (tilde M₀).presheaf) (G := G.presheaf) ⊤ p (by simp)
              ((Scheme.Modules.toPresheaf (Spec (.of Γ(X, U)))).map G.fromTildeΓ)
              (tilde.toOpen M₀ ⊤ (eIn m))
        _ = _ := by
          change G.presheaf.germ ⊤ p _
              (G.fromTildeΓ.val.app (Opposite.op ⊤) (tilde.toOpen M₀ ⊤ (eIn m))) = _
          have happ : G.fromTildeΓ.val.app (Opposite.op ⊤)
                  (tilde.toOpen M₀ ⊤ (eIn m)) =
                G.val.map (homOfLE le_rfl).op (eIn m) := by
            change (modulesSpecToSheaf.map G.fromTildeΓ).hom.app (Opposite.op ⊤)
                  (tilde.toOpen ((modulesSpecToSheaf.obj G).presheaf.obj
                    (Opposite.op ⊤)) ⊤ (eIn m)) =
              (modulesSpecToSheaf.obj G).obj.map (homOfLE le_rfl).op (eIn m)
            simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
              (Scheme.Modules.toOpen_fromTildeΓ_app G ⊤) (eIn m)
          rw [happ]
          exact G.presheaf.germ_res_apply (homOfLE le_rfl) p (by simp) (eIn m)
    rw [hstalk]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app hU.fromSpec p ℱ (by simp)) (eIn m)
    rw [show ((Scheme.Modules.restrictStalkNatIso hU.fromSpec p).hom.app ℱ)
          (G.presheaf.germ ⊤ p (by simp) (eIn m)) =
        ℱ.presheaf.germ (hU.fromSpec ''ᵁ (⊤ : (Spec (.of Γ(X, U))).Opens))
          (hU.fromSpec p) (by simpa) (eIn m) by
      convert hnat using 1 <;> simp only [ConcreteCategory.comp_apply] <;> rfl]
    let htop : hU.fromSpec ''ᵁ (⊤ : (Spec (.of Γ(X, U))).Opens) = U :=
      hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec
    dsimp only [eIn]
    change ℱ.presheaf.germ (hU.fromSpec ''ᵁ
        (⊤ : (Spec (.of Γ(X, U))).Opens)) (hU.fromSpec p) _
        (ℱ.val.presheaf.map (eqToHom htop).op m) =
      ℱ.presheaf.germ U (hU.fromSpec p) hp m
    exact ℱ.presheaf.germ_res_apply (eqToHom htop) (hU.fromSpec p) (by simpa) m
  rw [← hgf]
  infer_instance

/-- The inverse image of a neighbourhood of `x` in its local spectrum is the whole spectrum.
No reducedness or integrality hypothesis is needed. -/
theorem fromSpecStalk_preimage_eq_top (x : X) (U : X.Opens) (hx : x ∈ U) :
    (X.fromSpecStalk x) ⁻¹ᵁ U = ⊤ := by
  exact Scheme.preimage_eq_top_of_closedPoint_mem (X.fromSpecStalk x)
    (by simpa using hx)

/-- The actual pullback to the spectrum of the local ring, evaluated on the whole spectrum,
with its canonical local-ring module structure. -/
noncomputable abbrev stalkPullbackSections (ℱ : X.Modules) (x : X) :
    ModuleCat (X.presheaf.stalk x) :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv.hom).obj
    (((pullback (X.fromSpecStalk x)).obj ℱ).val.obj (op ⊤))

/-- Pull a section on a neighbourhood of `x` back to the whole local spectrum, using the
specified scheme-module adjunction unit. -/
noncomputable def sectionToStalkPullback (ℱ : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) :
    Γ(ℱ, U) ⟶ Γ((pullback (X.fromSpecStalk x)).obj ℱ, ⊤) :=
  ((pullbackPushforwardAdjunction (X.fromSpecStalk x)).unit.app ℱ).app U ≫
    ((pullback (X.fromSpecStalk x)).obj ℱ).presheaf.map
      (eqToHom (fromSpecStalk_preimage_eq_top x U hx).symm).op

set_option backward.isDefEq.respectTransparency false in
/-- Pullback to the local spectrum does not change when a representative is restricted to a
smaller neighbourhood. -/
theorem sectionToStalkPullback_restrict (ℱ : X.Modules) (x : X)
    {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) :
    ℱ.presheaf.map i.op ≫ sectionToStalkPullback ℱ x U hx =
      sectionToStalkPullback ℱ x V (i.le hx) := by
  let η := (pullbackPushforwardAdjunction (X.fromSpecStalk x)).unit.app ℱ
  let N := (pullback (X.fromSpecStalk x)).obj ℱ
  have hn := η.val.naturality i.op
  have hn' : ℱ.presheaf.map i.op ≫ η.app U =
      η.app V ≫ N.presheaf.map ((Opens.map (X.fromSpecStalk x).base).map i).op := by
    exact congrArg (fun f ↦ (forget₂ _ AddCommGrpCat).map f) hn
  dsimp only [sectionToStalkPullback]
  rw [← Category.assoc, hn']
  change (η.app V ≫ N.presheaf.map _) ≫ N.presheaf.map _ = η.app V ≫ N.presheaf.map _
  rw [Category.assoc, ← N.presheaf.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar map used by the neighbourhood comparison is the ordinary structure-sheaf
germ followed by the canonical global-functions map of the local spectrum. -/
theorem sectionToStalkPullback_scalar (x : X) (U : X.Opens) (hx : x ∈ U) :
    (X.fromSpecStalk x).app U ≫
        (Spec (X.presheaf.stalk x)).presheaf.map
          (eqToHom (fromSpecStalk_preimage_eq_top x U hx).symm).op =
      X.presheaf.germ U x hx ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
  rw [Scheme.fromSpecStalk_app hx]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [Subsingleton.elim
    ((homOfLE le_top).op ≫
      (eqToHom (fromSpecStalk_preimage_eq_top x U hx).symm).op)
    (𝟙 (op (⊤ : (Spec (X.presheaf.stalk x)).Opens)))]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- On neighbourhood representatives, the comparison is semilinear for the germ map. -/
theorem sectionToStalkPullback_smul (ℱ : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) (s : Γ(ℱ, U)) :
    sectionToStalkPullback ℱ x U hx (r • s) =
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv (X.presheaf.germ U x hx r) •
        sectionToStalkPullback ℱ x U hx s := by
  let f := X.fromSpecStalk x
  let N := (pullback f).obj ℱ
  let η := (pullbackPushforwardAdjunction f).unit.app ℱ
  have hη : η.app U (r • s) = f.app U r • (show Γ(N, f ⁻¹ᵁ U) from η.app U s) :=
    (η.val.app (op U)).hom.map_smul r s
  change N.presheaf.map _ (η.app U (r • s)) = _
  rw [hη]
  refine (N.map_smul (eqToHom (fromSpecStalk_preimage_eq_top x U hx).symm)
    (f.app U r) (show Γ(N, f ⁻¹ᵁ U) from η.app U s)).trans ?_
  exact congrArg (fun a ↦ a • sectionToStalkPullback ℱ x U hx s)
    (ConcreteCategory.congr_hom (sectionToStalkPullback_scalar x U hx) r)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary additive stalk maps to global sections of the actual scheme pullback.
The data is a colimit descent of the pullback adjunction unit, not a chosen inverse. -/
noncomputable def stalkToPullbackSectionsAdd (ℱ : X.Modules) (x : X) :
    ℱ.presheaf.stalk x ⟶ Γ((pullback (X.fromSpecStalk x)).obj ℱ, ⊤) :=
  CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion x).op ⋙ ℱ.presheaf)
    { pt := Γ((pullback (X.fromSpecStalk x)).obj ℱ, ⊤)
      ι :=
        { app := fun U ↦ sectionToStalkPullback ℱ x U.unop.1 U.unop.2
          naturality := fun U V i ↦ by
            change ℱ.presheaf.map ((OpenNhds.inclusion x).map i.unop).op ≫
                sectionToStalkPullback ℱ x V.unop.1 V.unop.2 =
              sectionToStalkPullback ℱ x U.unop.1 U.unop.2 ≫ 𝟙 _
            rw [Category.comp_id]
            exact sectionToStalkPullback_restrict ℱ x
              ((OpenNhds.inclusion x).map i.unop) V.unop.2 } }

set_option backward.isDefEq.respectTransparency false in
/-- The stalk comparison sends an ordinary germ to the pullback of its representative on the
whole local spectrum. -/
@[simp]
theorem stalkToPullbackSectionsAdd_germ (ℱ : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ(ℱ, U)) :
    stalkToPullbackSectionsAdd ℱ x (ℱ.presheaf.germ U x hx s) =
      sectionToStalkPullback ℱ x U hx s := by
  change (ℱ.presheaf.germ U x hx ≫ stalkToPullbackSectionsAdd ℱ x) s = _
  rw [show ℱ.presheaf.germ U x hx ≫ stalkToPullbackSectionsAdd ℱ x =
      sectionToStalkPullback ℱ x U hx from
    CategoryTheory.Limits.colimit.ι_desc _ _]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary stalk comparison respects local-ring scalars. -/
theorem stalkToPullbackSectionsAdd_smul (ℱ : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : RingedSpace.stalkModuleCat ℱ x) :
    stalkToPullbackSectionsAdd ℱ x (r • m) =
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv r •
        stalkToPullbackSectionsAdd ℱ x m := by
  obtain ⟨U, hxU, a, ha⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hxV, b, hb⟩ := ℱ.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let aW := X.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op a
  let bW := ℱ.presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op b
  have haW : X.presheaf.germ W x hxW aW = r :=
    (X.presheaf.germ_res_apply (homOfLE (show W ≤ U from inf_le_left)) x hxW a).trans ha
  have hbW : ℱ.presheaf.germ W x hxW bW = m :=
    (ℱ.presheaf.germ_res_apply (homOfLE (show W ≤ V from inf_le_right)) x hxW b).trans hb
  have hsmul : ℱ.presheaf.germ W x hxW (aW • bW) = r • m :=
    (PresheafOfModules.germ_smul ℱ.val x W hxW aW bW).trans
      (congrArg₂ (· • ·) haW hbW)
  rw [← hsmul, stalkToPullbackSectionsAdd_germ, sectionToStalkPullback_smul, haW,
    ← stalkToPullbackSectionsAdd_germ, hbW]

/-- The specified local-ring-linear map from the ordinary module stalk to global sections
of its actual scheme pullback to `Spec(O_x)`. -/
noncomputable def stalkToPullbackSections (ℱ : X.Modules) (x : X) :
    RingedSpace.stalkModuleCat ℱ x ⟶ stalkPullbackSections ℱ x :=
  let source := RingedSpace.stalkModuleCat ℱ x
  let target := stalkPullbackSections ℱ x
  @ModuleCat.ofHom (X.presheaf.stalk x) _ (source : Type _) (target : Type _)
    (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
    (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target)
    { toFun := stalkToPullbackSectionsAdd ℱ x
      map_add' := (stalkToPullbackSectionsAdd ℱ x).hom.map_add
      map_smul' := stalkToPullbackSectionsAdd_smul ℱ x }

/-- Representative formula for the linear comparison. -/
@[simp]
theorem stalkToPullbackSections_germ (ℱ : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ(ℱ, U)) :
    stalkToPullbackSections ℱ x (sectionToStalk ℱ U x hx s) =
      sectionToStalkPullback ℱ x U hx s :=
  stalkToPullbackSectionsAdd_germ ℱ x U hx s

/-- Local-ring linearity of the comparison, in the bundled target module. -/
theorem stalkToPullbackSections_smul (ℱ : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : RingedSpace.stalkModuleCat ℱ x) :
    stalkToPullbackSections ℱ x (r • m) =
      r • stalkToPullbackSections ℱ x m :=
  (stalkToPullbackSections ℱ x).hom.map_smul r m

set_option backward.isDefEq.respectTransparency false in
private theorem stalkPullbackClosedGerm_bijective {R : CommRingCat.{u}} [IsLocalRing R] (N : (Spec R).Modules) :
    Function.Bijective (N.presheaf.germ ⊤ (IsLocalRing.closedPoint R) trivial) := by
  constructor
  · intro s t h
    obtain ⟨W, hW, i, j, hij⟩ := N.presheaf.germ_eq (U := ⊤) (V := ⊤) (IsLocalRing.closedPoint R) trivial trivial s t h
    have hw : W = ⊤ := IsLocalRing.closed_point_mem_iff.mp hW
    subst W
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    have hj : j = 𝟙 _ := Subsingleton.elim _ _
    rw [hi, hj] at hij
    simpa using hij
  · intro m
    obtain ⟨W, hW, s, hs⟩ := N.presheaf.exists_germ_eq m
    have hw : W = ⊤ := IsLocalRing.closed_point_mem_iff.mp hW
    subst W
    exact ⟨s, hs⟩

set_option backward.isDefEq.respectTransparency false in
private theorem stalkPullbackUnit_bijective_of_isIso {Y Z : RingedSpace.{u}} (f : Y ⟶ Z) (F : Z.Modules) (y : Y)
    [IsIso (f.hom.stalkMap y)] :
    Function.Bijective (RingedSpace.Hom.pullbackStalkUnitHom f F y) := by
  let k := (f.hom.stalkMap y).hom
  let M := RingedSpace.stalkModuleCat F (f.hom.base y)
  let e := (asIso (f.hom.stalkMap y)).commRingCatIsoToRingEquiv
  letI : (ModuleCat.restrictScalars k).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  letI := (ModuleCat.extendRestrictScalarsAdj k).isEquivalence_left_of_isEquivalence_right
  have hu := ConcreteCategory.bijective_of_isIso
    ((ModuleCat.extendRestrictScalarsAdj k).unit.app M)
  have hc := ConcreteCategory.bijective_of_isIso
    (RingedSpace.Hom.pullbackStalkComparison f F y)
  have heq : (fun m ↦ RingedSpace.Hom.pullbackStalkComparison f F y
      ((ModuleCat.extendRestrictScalarsAdj k).unit.app M m)) =
      (fun m ↦ RingedSpace.Hom.pullbackStalkUnitHom f F y m) := by
    funext m
    change ((ModuleCat.extendRestrictScalarsAdj k).homEquiv _ _
      (RingedSpace.Hom.pullbackStalkComparison f F y)) m = _
    change (ModuleCat.ExtendRestrictScalarsAdj.homEquiv k
      ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv k).symm
        (RingedSpace.Hom.pullbackStalkUnitHomRestricted f F y))) m = _
    rw [Equiv.apply_symm_apply]
    rfl
  change Function.Bijective (fun m ↦ RingedSpace.Hom.pullbackStalkUnitHom f F y m)
  rw [← heq]
  exact hc.comp hu

set_option backward.isDefEq.respectTransparency false in
/-- After taking the germ at the closed point, the section comparison is the stalk map of
the actual pullback adjunction unit. -/
theorem stalkToPullbackSectionsAdd_stalkUnit {X : Scheme.{u}} (F : X.Modules) (x : X) :
    let p := X.fromSpecStalk x
    let c : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
    let e := F.presheaf.stalkCongr
      (show Inseparable (p c) x from by simp [p, c])
    let N := (Scheme.Modules.pullback p).obj F
    e.hom ≫ Scheme.Modules.stalkToPullbackSectionsAdd F x ≫
        N.presheaf.germ ⊤ c trivial =
      RingedSpace.Hom.pullbackStalkUnitHom p.toLRSHom.toShHom F c := by
  dsimp only
  let p := X.fromSpecStalk x
  let c : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
  let N := (Scheme.Modules.pullback p).obj F
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let e := F.presheaf.stalkCongr
    (show Inseparable (p c) x from by simp [p, c])
  apply F.presheaf.stalk_hom_ext
  intro U hU
  have hxU : x ∈ U := by simpa [p, c] using hU
  ext s
  have he : e.hom (F.presheaf.germ U (p c) hU s) = F.presheaf.germ U x hxU s := by
    exact ConcreteCategory.congr_hom
      (F.presheaf.germ_stalkSpecializes hU (show x ⤳ p c from by simpa [p, c] using specializes_refl x)) s
  change N.presheaf.germ ⊤ c trivial
      (Scheme.Modules.stalkToPullbackSectionsAdd F x
        (e.hom (F.presheaf.germ U (p c) hU s))) = _
  rw [he, Scheme.Modules.stalkToPullbackSectionsAdd_germ]
  change N.presheaf.germ ⊤ c trivial
      (N.presheaf.map (eqToHom (Scheme.Modules.fromSpecStalk_preimage_eq_top x U hxU).symm).op
        (η.app U s)) = _
  rw [N.presheaf.germ_res_apply]
  change _ = TopCat.Presheaf.stalkPushforward AddCommGrpCat p.base N.presheaf c
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p c)).map η.mapPresheaf
      (F.presheaf.germ U (p c) hU s))
  have hn := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := F.presheaf) (G := ((Scheme.Modules.pushforward p).obj N).presheaf)
    U (p c) hU η.mapPresheaf s
  exact ((congrArg (fun z ↦
      TopCat.Presheaf.stalkPushforward AddCommGrpCat p.base N.presheaf c z) hn).trans
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat p.base N.presheaf U c hU)
        (η.app U s))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem stalkPullbackClosedPoint_stalkMap_isIso {X : Scheme.{u}} (x : X) :
    IsIso ((X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint (X.presheaf.stalk x))) := by
  let p := X.fromSpecStalk x
  let c : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have h := Scheme.stalkClosedPointTo_fromSpecStalk (X := X) x
  change p.stalkMap c ≫ (stalkClosedPointIso (X.presheaf.stalk x)).hom = _ at h
  haveI : IsIso (p.stalkMap c ≫ (stalkClosedPointIso (X.presheaf.stalk x)).hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right (p.stalkMap c)
    (stalkClosedPointIso (X.presheaf.stalk x)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The specified ordinary-stalk comparison is bijective, for arbitrary module sheaves. -/
theorem stalkToPullbackSections_bijective {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Function.Bijective (Scheme.Modules.stalkToPullbackSections F x) := by
  let p := X.fromSpecStalk x
  let c : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
  let N := (Scheme.Modules.pullback p).obj F
  let e := F.presheaf.stalkCongr
    (show Inseparable (p c) x from by simp [p, c])
  letI : IsIso (p.toLRSHom.toShHom.hom.stalkMap c) := stalkPullbackClosedPoint_stalkMap_isIso x
  have hu := stalkPullbackUnit_bijective_of_isIso p.toLRSHom.toShHom F c
  have hc := stalkToPullbackSectionsAdd_stalkUnit F x
  change e.hom ≫ Scheme.Modules.stalkToPullbackSectionsAdd F x ≫
    N.presheaf.germ ⊤ c trivial = _ at hc
  rw [← hc] at hu
  have he := ConcreteCategory.bijective_of_isIso e.inv
  have hfg : Function.Bijective (fun m ↦ N.presheaf.germ ⊤ c trivial
      (Scheme.Modules.stalkToPullbackSectionsAdd F x m)) := by
    have hcomp := hu.comp he
    change Function.Bijective (fun m ↦ N.presheaf.germ ⊤ c trivial
      (Scheme.Modules.stalkToPullbackSectionsAdd F x (e.hom (e.inv m)))) at hcomp
    have hh : (fun m ↦ N.presheaf.germ ⊤ c trivial
        (Scheme.Modules.stalkToPullbackSectionsAdd F x (e.hom (e.inv m)))) =
        (fun m ↦ N.presheaf.germ ⊤ c trivial
          (Scheme.Modules.stalkToPullbackSectionsAdd F x m)) := by
      funext m
      exact congrArg (fun n ↦ N.presheaf.germ ⊤ c trivial
        (Scheme.Modules.stalkToPullbackSectionsAdd F x n)) (e.inv_hom_id_apply m)
    exact hh ▸ hcomp
  have hg := stalkPullbackClosedGerm_bijective N
  change Function.Bijective (Scheme.Modules.stalkToPullbackSectionsAdd F x)
  exact ⟨Function.Injective.of_comp hfg.1, fun s ↦ by
    obtain ⟨m, hm⟩ := hfg.2 (N.presheaf.germ ⊤ c trivial s)
    exact ⟨m, hg.1 hm⟩⟩

/-- The specified stalk-to-pullback-sections map is invertible. -/
theorem stalkToPullbackSections_isIso {X : Scheme.{u}} (F : X.Modules) (x : X) :
    IsIso (stalkToPullbackSections F x) :=
  (ConcreteCategory.isIso_iff_bijective (stalkToPullbackSections F x)).mpr
    (stalkToPullbackSections_bijective F x)

/-- The comparison isomorphism for the actual pullback over the local spectrum.
Its forward map is the colimit descent of the specified adjunction unit. -/
noncomputable def stalkPullbackSectionsIso {X : Scheme.{u}} (F : X.Modules) (x : X) :
    RingedSpace.stalkModuleCat F x ≅ stalkPullbackSections F x := by
  letI := stalkToPullbackSections_isIso F x
  exact asIso (stalkToPullbackSections F x)

/-- The unique inverse of the specified ordinary-stalk comparison. -/
noncomputable def pullbackSectionsToStalk {X : Scheme.{u}} (F : X.Modules) (x : X) :
    stalkPullbackSections F x ⟶ RingedSpace.stalkModuleCat F x :=
  (stalkPullbackSectionsIso F x).inv

/-- The inverse comparison recovers the ordinary germ of a neighbourhood representative. -/
@[simp]
theorem pullbackSectionsToStalk_section {X : Scheme.{u}} (F : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ(F, U)) :
    pullbackSectionsToStalk F x (sectionToStalkPullback F x U hx s) = sectionToStalk F U x hx s := by
  rw [← stalkToPullbackSections_germ]
  exact (stalkPullbackSectionsIso F x).hom_inv_id_apply _

/-- The isomorphism retains the specified forward comparison. -/
@[simp]
theorem stalkPullbackSectionsIso_hom (F : X.Modules) (x : X) :
    (stalkPullbackSectionsIso F x).hom = stalkToPullbackSections F x := rfl

@[simp]
theorem pullbackSectionsToStalk_stalkToPullbackSections (F : X.Modules) (x : X)
    (m : RingedSpace.stalkModuleCat F x) :
    pullbackSectionsToStalk F x (stalkToPullbackSections F x m) = m :=
  (stalkPullbackSectionsIso F x).hom_inv_id_apply m

@[simp]
theorem stalkToPullbackSections_pullbackSectionsToStalk (F : X.Modules) (x : X)
    (s : stalkPullbackSections F x) :
    stalkToPullbackSections F x (pullbackSectionsToStalk F x s) = s :=
  (stalkPullbackSectionsIso F x).inv_hom_id_apply s

/-- The inverse comparison is linear over the local ring. -/
@[simp]
theorem pullbackSectionsToStalk_smul (F : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (s : stalkPullbackSections F x) :
    pullbackSectionsToStalk F x (r • s) = r • pullbackSectionsToStalk F x s :=
  (pullbackSectionsToStalk F x).hom.map_smul r s

/-- Restricting a neighbourhood representative before applying the inverse gives its usual germ. -/
theorem pullbackSectionsToStalk_section_restrict (F : X.Modules) (x : X)
    {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (m : Γ(F, V)) :
    pullbackSectionsToStalk F x
        (sectionToStalkPullback F x U hx (F.presheaf.map i.op m)) =
      sectionToStalk F V x (i.le hx) m := by
  rw [pullbackSectionsToStalk_section]
  exact F.presheaf.germ_res_apply i x hx m

/-- The neighbourhood comparison, linear over the neighbourhood structure ring via its germ. -/
noncomputable def sectionToStalkPullbackLinear {X : Scheme.{u}} (F : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) :
    Γ(F, U) →ₗ[Γ(X, U)]
      (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj
        (stalkPullbackSections F x) :=
  ((ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).map
    (stalkToPullbackSections F x)).hom ∘ₗ sectionToStalk F U x hx

/-- The linear neighbourhood comparison agrees with the actual adjunction-unit map. -/
@[simp]
theorem sectionToStalkPullbackLinear_apply {X : Scheme.{u}} (F : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ(F, U)) :
    sectionToStalkPullbackLinear F x U hx s = sectionToStalkPullback F x U hx s :=
  stalkToPullbackSections_germ F x U hx s

set_option backward.isDefEq.respectTransparency false in
/-- For an affine fraction representative, multiplying its image by the germ of its
denominator recovers the pullback of the numerator. This permits zero divisors in the local ring. -/
theorem stalkToPullbackSections_fraction {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U))
    (hp : hU.fromSpec p ∈ U) :
    letI : Module Γ(X, U) (RingedSpace.stalkModuleCat F (hU.fromSpec p)) :=
      Module.compHom _ (X.presheaf.germ U (hU.fromSpec p) hp).hom
    letI := isLocalizedModule_sectionToStalk F hU p hp
    ∀ (m : Γ(F, U)) (s : p.asIdeal.primeCompl),
      (X.presheaf.germ U (hU.fromSpec p) hp s : X.presheaf.stalk (hU.fromSpec p)) •
          stalkToPullbackSections F (hU.fromSpec p)
            (IsLocalizedModule.mk' (sectionToStalk F U (hU.fromSpec p) hp) m s) =
        (show stalkPullbackSections F (hU.fromSpec p) from
          sectionToStalkPullback F (hU.fromSpec p) U hp m) := by
  letI : Module Γ(X, U) (RingedSpace.stalkModuleCat F (hU.fromSpec p)) :=
    Module.compHom _ (X.presheaf.germ U (hU.fromSpec p) hp).hom
  letI := isLocalizedModule_sectionToStalk F hU p hp
  intro m s
  have hfrac : (X.presheaf.germ U (hU.fromSpec p) hp s) •
      (show RingedSpace.stalkModuleCat F (hU.fromSpec p) from
        IsLocalizedModule.mk' (sectionToStalk F U (hU.fromSpec p) hp) m s) =
      sectionToStalk F U (hU.fromSpec p) hp m :=
    IsLocalizedModule.mk'_cancel' (sectionToStalk F U (hU.fromSpec p) hp) m s
  rw [← stalkToPullbackSections_smul, hfrac, stalkToPullbackSections_germ]

set_option backward.isDefEq.respectTransparency false in
/-- On an affine neighbourhood, the actual pullback sections are the localization of the
original sections at the prime corresponding to the point. -/
theorem isLocalizedModule_sectionToStalkPullback {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U))
    (hp : hU.fromSpec p ∈ U) :
    IsLocalizedModule p.asIdeal.primeCompl
      (sectionToStalkPullbackLinear F (hU.fromSpec p) U hp) := by
  letI := isLocalizedModule_sectionToStalk F hU p hp
  let e := ((ModuleCat.restrictScalars (X.presheaf.germ U (hU.fromSpec p) hp).hom).mapIso
    (stalkPullbackSectionsIso F (hU.fromSpec p))).toLinearEquiv
  exact IsLocalizedModule.of_linearEquiv p.asIdeal.primeCompl
    (sectionToStalk F U (hU.fromSpec p) hp) e

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison carries the ordinary localized fraction to the same fraction
in the actual pullback-section localization. -/
theorem stalkToPullbackSections_mk' {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U))
    (hp : hU.fromSpec p ∈ U) :
    letI := isLocalizedModule_sectionToStalk F hU p hp
    letI := isLocalizedModule_sectionToStalkPullback F hU p hp
    ∀ (m : Γ(F, U)) (s : p.asIdeal.primeCompl),
      ((ModuleCat.restrictScalars (X.presheaf.germ U (hU.fromSpec p) hp).hom).map
          (stalkToPullbackSections F (hU.fromSpec p)))
        (IsLocalizedModule.mk' (sectionToStalk F U (hU.fromSpec p) hp) m s) =
      IsLocalizedModule.mk' (sectionToStalkPullbackLinear F (hU.fromSpec p) U hp) m s := by
  letI := isLocalizedModule_sectionToStalk F hU p hp
  letI := isLocalizedModule_sectionToStalkPullback F hU p hp
  intro m s
  let φ := ((ModuleCat.restrictScalars (X.presheaf.germ U (hU.fromSpec p) hp).hom).map
    (stalkToPullbackSections F (hU.fromSpec p))).hom
  apply Eq.symm
  apply (IsLocalizedModule.mk'_eq_iff
    (f := sectionToStalkPullbackLinear F (hU.fromSpec p) U hp)).2
  have h := congrArg φ
    (IsLocalizedModule.mk'_cancel' (sectionToStalk F U (hU.fromSpec p) hp) m s)
  exact h.symm.trans (φ.map_smul (s : Γ(X, U)) _)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison carries a pullback-section fraction back to its ordinary stalk fraction. -/
theorem pullbackSectionsToStalk_mk' {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U))
    (hp : hU.fromSpec p ∈ U) :
    letI := isLocalizedModule_sectionToStalk F hU p hp
    letI := isLocalizedModule_sectionToStalkPullback F hU p hp
    ∀ (m : Γ(F, U)) (s : p.asIdeal.primeCompl),
      ((ModuleCat.restrictScalars (X.presheaf.germ U (hU.fromSpec p) hp).hom).map
          (pullbackSectionsToStalk F (hU.fromSpec p)))
        (IsLocalizedModule.mk' (sectionToStalkPullbackLinear F (hU.fromSpec p) U hp) m s) =
      IsLocalizedModule.mk' (sectionToStalk F U (hU.fromSpec p) hp) m s := by
  letI := isLocalizedModule_sectionToStalk F hU p hp
  letI := isLocalizedModule_sectionToStalkPullback F hU p hp
  intro m s
  have h := congrArg (pullbackSectionsToStalk F (hU.fromSpec p))
    (stalkToPullbackSections_mk' F hU p hp m s)
  exact h.symm.trans (pullbackSectionsToStalk_stalkToPullbackSections F (hU.fromSpec p) _)

variable [IsIntegral X]

/-- The canonical specialization map from a module stalk to the generic stalk respects scalar
multiplication through the canonical map to the function field. -/
theorem stalkToFunctionField_map_smul (ℱ : X.Modules) (x : X)
    (r : X.presheaf.stalk x)
    (m : RingedSpace.stalkModuleCat
      (X := X.toLocallyRingedSpace.toRingedSpace) ℱ x) :
    TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
        ((genericPoint_spec X).specializes trivial) (r • m) =
      algebraMap (X.presheaf.stalk x) X.functionField r •
        TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
          ((genericPoint_spec X).specializes trivial) m := by
  let h := (genericPoint_spec X).specializes (show x ∈ Set.univ from trivial)
  obtain ⟨U, hxU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨V, hxV, b, hb⟩ := TopCat.Presheaf.exists_germ_eq ℱ.val.presheaf m
  let W : Opens X := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hηW : genericPoint X ∈ W := h.mem_open W.isOpen hxW
  let aW : X.presheaf.obj (op W) :=
    X.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op a
  let bW : ℱ.val.obj (op W) :=
    ℱ.val.presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op b
  have haW : X.presheaf.germ W x hxW aW = r :=
    (X.presheaf.germ_res_apply (homOfLE (show W ≤ U from inf_le_left)) x hxW a).trans ha
  have hbW : TopCat.Presheaf.germ ℱ.val.presheaf W x hxW bW = m :=
    (TopCat.Presheaf.germ_res_apply ℱ.val.presheaf
      (homOfLE (show W ≤ V from inf_le_right)) x hxW b).trans hb
  calc
    TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf h (r • m) =
        TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf h
          (TopCat.Presheaf.germ ℱ.val.presheaf W x hxW (aW • bW)) := by
      congr 1
      exact (congrArg₂ (· • ·) haW hbW).symm.trans
        (PresheafOfModules.germ_smul ℱ.val x W hxW aW bW).symm
    _ = TopCat.Presheaf.germ ℱ.val.presheaf W (genericPoint X) hηW (aW • bW) := by
      rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    _ = X.presheaf.germ W (genericPoint X) hηW aW •
        TopCat.Presheaf.germ ℱ.val.presheaf W (genericPoint X) hηW bW :=
      PresheafOfModules.germ_smul ℱ.val (genericPoint X) W hηW aW bW
    _ = algebraMap (X.presheaf.stalk x) X.functionField r •
        TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf h m := by
      change _ = X.presheaf.stalkSpecializes h r •
        TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf h m
      rw [← haW, ← hbW, TopCat.Presheaf.germ_stalkSpecializes_apply,
        TopCat.Presheaf.germ_stalkSpecializes_apply]

/-- The canonical module morphism from the stalk at a point to the generic stalk, regarded by
restriction of scalars as a module over the local ring at that point. -/
noncomputable def stalkToFunctionField (ℱ : X.Modules) (x : X) :
    RingedSpace.stalkModuleCat (X := X.toLocallyRingedSpace.toRingedSpace) ℱ x ⟶
      (ModuleCat.restrictScalars
        (algebraMap (X.presheaf.stalk x) X.functionField)).obj
          (RingedSpace.stalkModuleCat
            (X := X.toLocallyRingedSpace.toRingedSpace) ℱ (genericPoint X)) :=
  (ModuleCat.semilinearMapAddEquiv (algebraMap (X.presheaf.stalk x) X.functionField)
    (RingedSpace.stalkModuleCat (X := X.toLocallyRingedSpace.toRingedSpace) ℱ x)
    (RingedSpace.stalkModuleCat
      (X := X.toLocallyRingedSpace.toRingedSpace) ℱ (genericPoint X)))
    { toFun := fun m : TopCat.Presheaf.stalk
        (C := AddCommGrpCat.{u}) ℱ.val.presheaf x ↦
        TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
          ((genericPoint_spec X).specializes
            (show x ∈ Set.univ from trivial)) m
      map_add' := fun m n ↦
        (TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
          ((genericPoint_spec X).specializes
            (show x ∈ Set.univ from trivial))).hom.map_add m n
      map_smul' := stalkToFunctionField_map_smul ℱ x }

/-- The underlying function of `stalkToFunctionField` is the canonical specialization map on
additive stalks. -/
theorem stalkToFunctionField_apply (ℱ : X.Modules) (x : X)
    (m : RingedSpace.stalkModuleCat
      (X := X.toLocallyRingedSpace.toRingedSpace) ℱ x) :
    stalkToFunctionField ℱ x m =
      TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
        ((genericPoint_spec X).specializes trivial) m := rfl

/-- The canonical maps from module stalks to the function field commute with morphisms of module
sheaves. -/
theorem stalkToFunctionField_naturality {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (x : X) :
    stalkToFunctionField ℱ x ≫
        (ModuleCat.restrictScalars
          (algebraMap (X.presheaf.stalk x) X.functionField)).map
            (RingedSpace.moduleStalkHom
              (X := X.toLocallyRingedSpace.toRingedSpace) (genericPoint X) φ) =
      RingedSpace.moduleStalkHom
        (X := X.toLocallyRingedSpace.toRingedSpace) x φ ≫ stalkToFunctionField 𝒢 x := by
  ext m
  exact TopCat.Presheaf.stalkSpecializes_stalkFunctor_map_apply
    ((PresheafOfModules.toPresheaf _).map φ.val)
      ((genericPoint_spec X).specializes trivial) m

set_option maxHeartbeats 800000 in
/-- For a quasicoherent module sheaf, the canonical map from a stalk to the generic stalk
exhibits the latter as localization at the non-zero-divisors of the local ring. -/
theorem isLocalizedModule_stalkToFunctionField (ℱ : X.Modules) [ℱ.IsQuasicoherent] (x : X) :
    IsLocalizedModule (nonZeroDivisors (X.presheaf.stalk x))
      (stalkToFunctionField ℱ x).hom := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have transportSectionLocalization (z y : X) (hz : z = y)
      (hzU : z ∈ U) (hyU : y ∈ U) (S : Submonoid Γ(X, U))
      (h : IsLocalizedModule S (sectionToStalk ℱ U z hzU)) :
      IsLocalizedModule S (sectionToStalk ℱ U y hyU) := by
    subst y
    exact h
  let p := hU.primeIdealOf ⟨x, hxU⟩
  have hp : hU.fromSpec p = x := by
    simpa only [p] using hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hpU : hU.fromSpec p ∈ U := hp.symm ▸ hxU
  have hfp := transportSectionLocalization (hU.fromSpec p) x hp hpU hxU
    p.asIdeal.primeCompl (isLocalizedModule_sectionToStalk ℱ hU p hpU)
  let f : Γ(ℱ, U) →ₗ[Γ(X, U)]
      (ModuleCat.restrictScalars (X.presheaf.germ U x hxU).hom).obj
        (RingedSpace.stalkModuleCat ℱ x) :=
    sectionToStalk ℱ U x hxU
  change IsLocalizedModule p.asIdeal.primeCompl f at hfp
  -- Local instance justification (proof-local temporary data): the chosen point supplies
  -- temporary nonemptiness of the affine open.
  letI : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  let ηU : U := ⟨genericPoint X, hηU⟩
  let q : PrimeSpectrum Γ(X, U) := hU.primeIdealOf ηU
  have hq : hU.fromSpec q = genericPoint X := by
    simpa only [q, ηU] using hU.fromSpec_primeIdealOf ηU
  have hqU : hU.fromSpec q ∈ U := hq.symm ▸ hηU
  have hg := transportSectionLocalization (hU.fromSpec q) (genericPoint X) hq hqU hηU
    q.asIdeal.primeCompl (isLocalizedModule_sectionToStalk ℱ hU q hqU)
  let g : Γ(ℱ, U) →ₗ[Γ(X, U)]
      (ModuleCat.restrictScalars (X.germToFunctionField U).hom).obj
        (RingedSpace.stalkModuleCat ℱ (genericPoint X)) :=
    sectionToStalk ℱ U (genericPoint X) hηU
  change IsLocalizedModule q.asIdeal.primeCompl g at hg
  have hq0 : q = (⊥ : PrimeSpectrum Γ(X, U)) := by
    dsimp only [q, ηU]
    rw [
      hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
  have hpq : p.asIdeal.primeCompl ≤ q.asIdeal.primeCompl := by
    rw [hq0]
    intro a ha
    change (a : Γ(X, U)) ∉ (⊥ : Ideal Γ(X, U))
    simpa only [Ideal.mem_bot] using
      (show (a : Γ(X, U)) ≠ 0 from fun ha0 ↦ ha (ha0 ▸ p.asIdeal.zero_mem))
  -- Local instance justification (proof-local temporary data): expose the two already proved
  -- affine localization properties while invoking their canonical comparison map.
  letI : IsLocalizedModule p.asIdeal.primeCompl f := hfp
  letI : IsLocalizedModule q.asIdeal.primeCompl g := hg
  let comparison := IsLocalizedModule.liftOfLE p.asIdeal.primeCompl
    q.asIdeal.primeCompl hpq f g
  have hcomparison : IsLocalizedModule q.asIdeal.primeCompl comparison := inferInstance
  -- Local instance justification (defeq pin): use the canonical section-to-stalk algebra map
  -- when restricting the stalk-to-generic-stalk map to the affine section ring.
  letI stalkAlgebra : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  -- Local instance justification (defeq pin): record compatibility of the affine section,
  -- local-ring, and function-field scalar actions.
  letI : IsScalarTower Γ(X, U) (X.presheaf.stalk x) X.functionField :=
    functionField_isScalarTower X U ⟨x, hxU⟩
  let Mx := RingedSpace.stalkModuleCat ℱ x
  let Nη := (ModuleCat.restrictScalars
    (algebraMap (X.presheaf.stalk x) X.functionField)).obj
      (RingedSpace.stalkModuleCat ℱ (genericPoint X))
  -- Local instance justification (defeq pin): expose the restricted affine-section scalar
  -- action on the source stalk module.
  letI : Module Γ(X, U) Mx :=
    Module.compHom Mx (algebraMap Γ(X, U) (X.presheaf.stalk x))
  -- Local instance justification (defeq pin): record the canonical source-stalk scalar tower.
  letI : IsScalarTower Γ(X, U) (X.presheaf.stalk x) Mx :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  -- Local instance justification (defeq pin): expose the restricted affine-section scalar
  -- action on the generic stalk module.
  letI : Module Γ(X, U) Nη :=
    Module.compHom (RingedSpace.stalkModuleCat ℱ (genericPoint X))
      (algebraMap Γ(X, U) X.functionField)
  -- Local instance justification (defeq pin): record the scalar tower through the local ring on
  -- the generic stalk module.
  letI : IsScalarTower Γ(X, U) (X.presheaf.stalk x) Nη :=
    .of_algebraMap_smul fun r m ↦ by
      change algebraMap (X.presheaf.stalk x) X.functionField
          (algebraMap Γ(X, U) (X.presheaf.stalk x) r) • m =
        algebraMap Γ(X, U) X.functionField r • m
      rw [IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk x) X.functionField]
  let h := (stalkToFunctionField ℱ x).hom
  let hR := h.restrictScalars Γ(X, U)
  have hhf : hR.comp f = g := by
    apply LinearMap.ext
    intro m
    change TopCat.Presheaf.stalkSpecializes ℱ.val.presheaf
        ((genericPoint_spec X).specializes trivial)
          (TopCat.Presheaf.germ ℱ.val.presheaf U x hxU m) =
      TopCat.Presheaf.germ ℱ.val.presheaf U (genericPoint X) hηU m
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_stalkSpecializes ℱ.val.presheaf hxU
        ((genericPoint_spec X).specializes trivial)) m
  have hcomparison_eq : comparison = hR := by
    apply IsLocalizedModule.ext p.asIdeal.primeCompl f
      (fun s ↦ IsLocalizedModule.map_units g ⟨s, hpq s.2⟩)
    change (IsLocalizedModule.liftOfLE p.asIdeal.primeCompl
      q.asIdeal.primeCompl hpq f g).comp f = hR.comp f
    rw [IsLocalizedModule.liftOfLE_comp]
    exact hhf.symm
  have hR_localized : IsLocalizedModule q.asIdeal.primeCompl hR := by
    rw [← hcomparison_eq]
    exact hcomparison
  -- Local instance justification (proof-local temporary data): expose the completed affine
  -- localization property while changing scalars to the local ring.
  letI : IsLocalizedModule q.asIdeal.primeCompl hR := hR_localized
  have h_map_localized :
      IsLocalizedModule
        (Algebra.algebraMapSubmonoid (X.presheaf.stalk x) q.asIdeal.primeCompl) h := by
    exact IsLocalizedModule.of_restrictScalars q.asIdeal.primeCompl h
  have hsub :
      Algebra.algebraMapSubmonoid (X.presheaf.stalk x) q.asIdeal.primeCompl ≤
        nonZeroDivisors (X.presheaf.stalk x) := by
    rintro a ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzero
    have hr0 : r = 0 :=
      germ_injective_of_isIntegral (X := X) x hxU (by
        change (X.presheaf.germ U x hxU).hom r = 0 at hzero
        simpa using hzero)
    rw [hq0] at hr
    exact hr (hr0 ▸ (⊥ : Ideal Γ(X, U)).zero_mem)
  -- Local instance justification (proof-local temporary data): use the standard affine
  -- localization description of the local ring to clear a local denominator.
  letI stalkLocalization : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have hdenom : ∀ a : nonZeroDivisors (X.presheaf.stalk x),
      ∃ m : X.presheaf.stalk x,
        m * a ∈ Algebra.algebraMapSubmonoid
          (X.presheaf.stalk x) q.asIdeal.primeCompl := by
    intro a
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      @IsLocalization.surj Γ(X, U) _ p.asIdeal.primeCompl
        (X.presheaf.stalk x) _ stalkAlgebra stalkLocalization a
    have hr0 : r ≠ 0 := by
      intro hr
      have hzero : algebraMap Γ(X, U) (X.presheaf.stalk x) (s : Γ(X, U)) * a = 0 := by
        simpa only [Submonoid.smul_def, Algebra.smul_def, hr, map_zero, mul_comm] using hrs
      have ha0 : (a : X.presheaf.stalk x) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left
          (IsUnit.ne_zero (IsLocalization.map_units (X.presheaf.stalk x) s))
      exact nonZeroDivisors.ne_zero a.2 ha0
    refine ⟨algebraMap Γ(X, U) (X.presheaf.stalk x) s, ?_⟩
    have hrq : r ∈ q.asIdeal.primeCompl := by
      rw [hq0]
      change r ∉ (⊥ : Ideal Γ(X, U))
      exact fun hrbot ↦ hr0 (by simpa using hrbot)
    rw [show algebraMap Γ(X, U) (X.presheaf.stalk x) s * a =
        algebraMap Γ(X, U) (X.presheaf.stalk x) r by
      simpa only [Submonoid.smul_def, Algebra.smul_def, mul_comm] using hrs]
    exact ⟨r, hrq, rfl⟩
  -- Local instance justification (proof-local temporary data): expose the localization at the
  -- image of affine nonzero elements while enlarging to all local non-zero-divisors.
  letI : IsLocalizedModule
      (Algebra.algebraMapSubmonoid (X.presheaf.stalk x) q.asIdeal.primeCompl) h :=
    h_map_localized
  exact IsLocalizedModule.of_exists_mul_mem
    (Algebra.algebraMapSubmonoid (X.presheaf.stalk x) q.asIdeal.primeCompl)
      (nonZeroDivisors (X.presheaf.stalk x)) hsub hdenom h

end AlgebraicGeometry.Scheme.Modules
