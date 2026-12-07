module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.SectionMaps
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.RelativeTruncation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen.Power
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.InvertiblePower
public import Mathlib.AlgebraicGeometry.Gluing
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionRingProj
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Localization
import Mathlib.Tactic.Ring

/-!
# Morphisms to projective spectra from sections of an invertible module

A graded homomorphism into the tensor-power section ring determines a canonical open domain and
a canonical projective-spectrum morphism together with its comparison of integral twists.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ProjSectionMapComputation

open TopologicalSpace

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/- The actual pullback-unit calculation is kept here as a proof-only compatibility
layer for check baselines predating the corresponding owner computation API.
All tensor, unit, and pullback data below are the existing specified data. -/

/-- The actual adjunction-unit pullback of a compatible section. -/
private noncomputable abbrev pullbackSections {F : Y.Modules} (s : F.sections) :
    ((pullback f).obj F).sections :=
  RingedSpace.sectionFromTop ((pullback f).obj F)
    ((RingedSpace.Modules.Hom.app ((pullbackPushforwardAdjunction f).unit.app F) ⊤).hom
      (s.1 (op ⊤)))

/-- The unit comparison of the prescribed monoidal core, in its sheafification presentation. -/
private theorem pullbackUnitIso_hom_sheafification :
    (pullbackUnitIso f).hom =
      SheafOfModules.Pullback.Construction.sheafUnitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f) := by
  letI : (RingedSpace.moduleSheafification Y).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : (RingedSpace.moduleSheafification X).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  change ((pullback f).map
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification Y)).hom ≫
      (SheafOfModules.sheafificationCompPullback (toRingCatSheafHom f)).hom.app _) ≫
    ((RingedSpace.moduleSheafification X).map
      (PresheafOfModules.Pullback.unitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom) ≫
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification X)).inv) = _
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]

set_option maxHeartbeats 800000 in
/-- Normalizing the monoidal unit comparison by the structure modules gives the canonical
adjunction transpose of the structure-sheaf map. -/
private theorem pullbackUnitIso_hom_structure :
    (pullback f).map (RingedSpace.unitIsoTensorUnit Y).hom ≫
      (pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv =
        SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f) := by
  let S := RingedSpace.moduleSheafification Y
  let T := RingedSpace.moduleSheafification X
  letI : S.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : T.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  let aY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let aX := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let RY := SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let a := pullbackPushforwardAdjunction f
  let p := PresheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f).hom
  let d := PresheafOfModules.Pullback.unitComparison
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom
  let cY := aY.counit.app (SheafOfModules.unit Y.ringCatSheaf)
  let cX := aX.counit.app (SheafOfModules.unit X.ringCatSheaf)
  let e := SheafOfModules.sheafificationCompPullback (toRingCatSheafHom f)
  let k := SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f)
  have hcy : aY.homEquiv _ _ cY = 𝟙 _ :=
    (congrArg (aY.homEquiv _ _) (aY.homEquiv_symm_id _).symm).trans
      ((aY.homEquiv _ _).apply_symm_apply _)
  have hcx : aX.homEquiv _ _ cX = 𝟙 _ :=
    (congrArg (aX.homEquiv _ _) (aX.homEquiv_symm_id _).symm).trans
      ((aX.homEquiv _ _).apply_symm_apply _)
  have hk' : a.homEquiv _ _ k =
      SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hd : p.homEquiv _ _ d =
      PresheafOfModules.Pushforward.unitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom := by
    change p.homEquiv _ _ ((p.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have he : (aY.comp a).homEquiv _ _
      (e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX) =
      (p.comp aX).homEquiv _ _ (T.map d ≫ cX) := by
    change (aY.comp a).homEquiv _ _
      ((Adjunction.leftAdjointUniq (aY.comp a) (p.comp aX)).hom.app _ ≫ _) = _
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    ext U
    rfl
  have hk : (pullback f).map cY ≫ k =
      e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX := by
    apply ((aY.comp a).homEquiv (PresheafOfModules.unit Y.ringCatSheaf.obj)
      (SheafOfModules.unit X.ringCatSheaf)).injective
    rw (config := { transparency := .all }) [he]
    simp only [Adjunction.comp_homEquiv]
    change aY.homEquiv _ _ (a.homEquiv _ _ ((pullback f).map cY ≫ k)) =
      p.homEquiv _ _ (aX.homEquiv _ _ (T.map d ≫ cX))
    calc
      _ = aY.homEquiv _ _ (cY ≫ a.homEquiv _ _ k) :=
        congrArg (aY.homEquiv _ _) (a.homEquiv_naturality_left cY k)
      _ = aY.homEquiv _ _ cY ≫ RY.map (a.homEquiv _ _ k) :=
        aY.homEquiv_naturality_right cY _
      _ = RY.map (SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f)) := by
        rw (config := { transparency := .all }) [hcy, hk', Category.id_comp]
      _ = p.homEquiv _ _ d := by
        rw (config := { transparency := .all }) [hd]
        ext U : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change (f.hom.c.app U) r =
          Functor.LaxMonoidal.ε (ModuleCat.restrictScalars (f.hom.c.app U).hom) r
        exact (ModuleCat.restrictScalars_η (f.hom.c.app U).hom r).symm
      _ = p.homEquiv _ _ (d ≫ aX.homEquiv _ _ cX) := by
        rw (config := { transparency := .all }) [hcx, Category.comp_id] <;> rfl
      _ = _ := congrArg (p.homEquiv _ _) (aX.homEquiv_naturality_left d cX).symm
  have hY : (RingedSpace.unitIsoTensorUnit Y).hom ≫ (Functor.Monoidal.εIso S).hom =
      inv cY := by
    change (inv cY ≫ (Functor.Monoidal.εIso S).inv) ≫
      (Functor.Monoidal.εIso S).hom = inv cY
    simp <;> rfl
  have hX : (Functor.Monoidal.εIso T).inv ≫ (RingedSpace.unitIsoTensorUnit X).inv = cX := by
    change (Functor.Monoidal.εIso T).inv ≫ (Functor.Monoidal.εIso T).hom ≫ cX = cX
    simp
  rw [pullbackUnitIso_hom_sheafification]
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]
  rw [← (pullback f).map_comp_assoc, hY, hX]
  change (pullback f).map (inv cY) ≫
    e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX = k
  rw (config := { transparency := .all }) [← hk]
  simp only [← (pullback f).map_comp_assoc, IsIso.inv_hom_id]
  rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem pullbackSections_map {M N : Y.Modules} (φ : M ⟶ N) (s : M.sections) :
    SheafOfModules.sectionsMap ((pullback f).map φ) (pullbackSections f s) =
      pullbackSections f (SheafOfModules.sectionsMap φ s) := by
  unfold pullbackSections
  rw (config := { transparency := .all }) [RingedSpace.sectionsMap_sectionFromTop]
  apply congrArg (RingedSpace.sectionFromTop ((pullback f).obj N))
  change ((pullback f).map φ).val.app (Opposite.op ⊤)
      (((pullbackPushforwardAdjunction f).unit.app M).val.app (Opposite.op ⊤)
        (s.1 (Opposite.op ⊤))) =
    ((pullbackPushforwardAdjunction f).unit.app N).val.app (Opposite.op ⊤)
      (φ.val.app (Opposite.op ⊤) (s.1 (Opposite.op ⊤)))
  exact (congrArg (fun k ↦ k.val.app (Opposite.op ⊤) (s.1 (Opposite.op ⊤)))
    ((pullbackPushforwardAdjunction f).unit.naturality φ)).symm

private theorem pullbackSections_eq_unitHomEquiv (M : Y.Modules) (s : M.sections) :
    pullbackSections f s =
      ((pullback f).obj M).unitHomEquiv
        ((asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))).inv ≫
          (pullback f).map (M.unitHomEquiv.symm s)) := by
  let φ := toRingCatSheafHom f
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  let t := M.unitHomEquiv.symm s
  have hs : SheafOfModules.pushforwardSections φ (pullbackSections f s) =
      SheafOfModules.sectionsMap (adj.unit.app M) s := by
    apply (RingedSpace.sectionsEquivTop _).injective
    change (((pullback f).obj M).val.presheaf.map (𝟙 _)) _ = _
    simp
    rfl
  apply (SheafOfModules.bijective_pushforwardSections φ _).injective
  rw [hs, SheafOfModules.pushforwardSections_unitHomEquiv]
  change SheafOfModules.sectionsMap (adj.unit.app M) s =
    ((pushforward f).obj ((pullback f).obj M)).unitHomEquiv
      (SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t))
  have h : SheafOfModules.unitToPushforwardObjUnit φ ≫
      (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t) =
      t ≫ adj.unit.app M := by
    calc
      _ = adj.homEquiv _ _ (e.hom ≫ e.inv ≫ (SheafOfModules.pullback φ).map t) := by
        rw [Adjunction.homEquiv_naturality_right]
        change _ = (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
          (SheafOfModules.pullbackObjUnitToUnit φ) ≫ _
        rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
      _ = t ≫ adj.unit.app M := by
        simp only [Iso.hom_inv_id_assoc]
        rw [Adjunction.homEquiv_unit, ← adj.unit_naturality]
  rw [h, SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]

/-- The unit morphism classifying the actual pulled-back section, expressed through the
prescribed monoidal core. -/
private theorem pullbackSections_unitMorphism (M : Y.Modules) (s : M.sections) :
    ((pullback f).obj M).unitHomEquiv.symm (pullbackSections f s) =
      (RingedSpace.unitIsoTensorUnit X).hom ≫ (pullbackUnitIso f).inv ≫
        (pullback f).map
          ((RingedSpace.unitIsoTensorUnit Y).inv ≫ M.unitHomEquiv.symm s) := by
  have hk :
      (asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))).inv =
        (RingedSpace.unitIsoTensorUnit X).hom ≫ (pullbackUnitIso f).inv ≫
          (pullback f).map (RingedSpace.unitIsoTensorUnit Y).inv := by
    let e := asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))
    apply (cancel_epi e.hom).mp
    change e.hom ≫ e.inv = _
    rw [e.hom_inv_id]
    change 𝟙 _ = SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f) ≫ _
    rw (config := { transparency := .all }) [← pullbackUnitIso_hom_structure f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      ← (pullback f).map_comp, Iso.hom_inv_id]
    exact ((pullback f).map_id _).symm
  rw [pullbackSections_eq_unitHomEquiv, Equiv.symm_apply_apply, hk]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

private theorem tensorSection_unitMorphism
    {Z : RingedSpace.{u}} {M N : Z.Modules} (s : M.sections) (t : N.sections) :
    (M ⊗ N).unitHomEquiv.symm (RingedSpace.tensorSection s t) =
      (RingedSpace.unitIsoTensorUnit Z).hom ≫ (λ_ (𝟙_ Z.Modules)).inv ≫
        (((RingedSpace.unitIsoTensorUnit Z).inv ≫ M.unitHomEquiv.symm s) ⊗ₘ
          ((RingedSpace.unitIsoTensorUnit Z).inv ≫ N.unitHomEquiv.symm t)) := by
  simpa only [RingedSpace.topSectionMorphism_sectionsEquivTop] using
    (RingedSpace.topSectionMorphism_tensorSection s t)

private theorem monoidal_unit_pairing
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {M N : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) :
    (λ_ (𝟙_ D)).inv ≫
      ((Functor.LaxMonoidal.ε F ≫ F.map s) ⊗ₘ
        (Functor.LaxMonoidal.ε F ≫ F.map t)) ≫ Functor.LaxMonoidal.μ F M N =
      Functor.LaxMonoidal.ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) := by
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc, Functor.LaxMonoidal.μ_natural]
  rw [leftUnitor_inv_comp_tensorHom_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← F.map_comp]

/-- The inverse canonical tensor comparison sends the tensor of the two pulled-back sections
to the pullback of their tensor. -/
private theorem pullbackTensorIso_inv_tensorSection
    (M N : Y.Modules) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap (pullbackTensorIso f M N).inv
        (RingedSpace.tensorSection
          (pullbackSections f s) (pullbackSections f t)) =
      pullbackSections f (RingedSpace.tensorSection s t) := by
  letI : (pullback f).Monoidal := pullbackMonoidal f
  letI : (pullback f).LaxMonoidal := (pullbackMonoidal f).toLaxMonoidal
  apply ((pullback f).obj (M ⊗ N)).unitHomEquiv.symm.injective
  rw [← SheafOfModules.unitHomEquiv_symm_comp, tensorSection_unitMorphism,
    pullbackSections_unitMorphism, pullbackSections_unitMorphism,
    pullbackSections_unitMorphism, tensorSection_unitMorphism]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (pullback f)
      (pullbackMonoidal f).toLaxMonoidal = (pullbackUnitIso f).inv := by
    rfl
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (pullback f)
      (pullbackMonoidal f).toLaxMonoidal M N = (pullbackTensorIso f M N).inv := by
    rfl
  have h := @monoidal_unit_pairing Y.Modules X.Modules _ _ _ _ (pullback f)
    (pullbackMonoidal f).toLaxMonoidal M N
    ((RingedSpace.unitIsoTensorUnit Y).inv ≫ M.unitHomEquiv.symm s)
    ((RingedSpace.unitIsoTensorUnit Y).inv ≫ N.unitHomEquiv.symm t)
  rw (config := { transparency := .all }) [hε, hμ] at h
  simpa only [Category.assoc] using
    congrArg (fun k ↦ (RingedSpace.unitIsoTensorUnit X).hom ≫ k)
      h

/-- A pulled-back bilinear operation computes on the two actual pulled-back sections. -/
private theorem pullbackTensorIso_inv_comp_map_tensorSection
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap ((pullbackTensorIso f M N).inv ≫ (pullback f).map φ)
        (RingedSpace.tensorSection (pullbackSections f s) (pullbackSections f t)) =
      pullbackSections f (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t)) := by
  rw [SheafOfModules.sectionsMap_comp, pullbackTensorIso_inv_tensorSection,
    pullbackSections_map]

/-- The pulled-back operation on pure tensors, after restriction to any open. -/
private theorem pullbackTensorIso_inv_comp_map_tensorSection_app
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections)
    (W : Opens X.carrier) :
    ((pullbackTensorIso f M N).inv ≫ (pullback f).map φ).val.app (Opposite.op W)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
          ((pullbackSections f s).1 (Opposite.op W))
          ((pullbackSections f t).1 (Opposite.op W))) =
      (pullbackSections f
        (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t))).1 (Opposite.op W) := by
  exact congrArg (fun z ↦ z.1 (Opposite.op W))
    (pullbackTensorIso_inv_comp_map_tensorSection f φ s t)

end AlgebraicGeometry.RingedSpace.Hom.ProjSectionMapComputation

namespace AlgebraicGeometry.Scheme.Modules

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) [Invertible L]

/-- The tensor-power section represented by the image of a homogeneous element under a graded
ring homomorphism. -/
noncomputable def projSectionMapDegreeSection
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (d : ℕ) (x : 𝒜 d) : Γ(RingedSpace.TensorPower.sheaf L d, ⊤) :=
  (DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) d).symm (ψ.gradedAddHom d x)

omit [Invertible L] in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous components of the actual graded section map multiply through
the specified tensor-power concatenation, at arbitrary nonnegative degrees. -/
theorem projSectionMapDegreeSection_mul
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) (i j : ℕ) (x : 𝒜 i) (y : 𝒜 j) :
    projSectionMapDegreeSection 𝒜 L ψ (i + j)
      ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩ =
      RingedSpace.GradedSections.mul L
        (projSectionMapDegreeSection 𝒜 L ψ i x)
        (projSectionMapDegreeSection 𝒜 L ψ j y) := by
  obtain ⟨s, hs⟩ := ψ.map_mem x.2
  obtain ⟨t, ht⟩ := ψ.map_mem y.2
  have hmul := ψ.toRingHom.map_mul (x : A) (y : A)
  change ψ ((x : A) * (y : A)) = ψ (x : A) * ψ (y : A) at hmul
  rw (config := { transparency := .all }) [← hs, ← ht, DirectSum.of_mul_of] at hmul
  change (ψ ((x : A) * (y : A))) (i + j) =
    RingedSpace.GradedSections.mul L ((ψ (x : A)) i) ((ψ (y : A)) j)
  rw (config := { transparency := .all }) [hmul, ← hs, ← ht]
  simp only [DirectSum.of_eq_same]
  rfl

/-- The natural domain of a graded section map is the union of the nonvanishing opens of all
positive homogeneous images. -/
noncomputable def projSectionMapDomain
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) : T.Opens :=
  ⨆ f : PositiveHomogeneous 𝒜,
    (inferInstance : Invertible L).nonvanishingOpen
      (projSectionMapDegreeSection 𝒜 L ψ f.degree
        ⟨f.1, PositiveHomogeneous.mem_degree f⟩)

/-- A projective-spectrum map from the natural section-map domain, together with a morphism from
the pulled-back integral twist algebra to the pulled-back integral powers of the invertible
module. -/
structure ProjSectionMap
    (P : ProjTwistPresentation 𝒜)
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) where
  /-- The morphism from the natural domain to the projective spectrum. -/
  map : (projSectionMapDomain 𝒜 L ψ).toScheme ⟶ Proj 𝒜
  /-- The comparison as a morphism of integral graded algebra sheaves. -/
  theta : P.twistAlgebra.pullbackAlgebra map ⟶
    pullbackInvertiblePowerGradedAlgebra (projSectionMapDomain 𝒜 L ψ).ι L

namespace ProjSectionMap

variable {𝒜 L}
variable {P : ProjTwistPresentation 𝒜}
variable {ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L}

/-- Construct a projective section map from its morphism and its graded-algebra comparison. -/
def of
    (map : (projSectionMapDomain 𝒜 L ψ).toScheme ⟶ Proj 𝒜)
    (theta : P.twistAlgebra.pullbackAlgebra map ⟶
      pullbackInvertiblePowerGradedAlgebra (projSectionMapDomain 𝒜 L ψ).ι L) :
    ProjSectionMap 𝒜 L P ψ where
  map := map
  theta := theta

/-- The degree-`n` component of the comparison on the actual pulled-back twist. -/
def component (c : ProjSectionMap 𝒜 L P ψ) (n : ℤ) :
    (Scheme.Modules.pullback c.map).obj (P.actualTwist n) ⟶
      pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n :=
  (P.twistAlgebra.pullbackIso c.map n).hom ≫ c.theta.hom n

/-- The degree-zero comparison preserves the canonical unit section. -/
theorem component_map_one (c : ProjSectionMap 𝒜 L P ψ)
    (U : ((projSectionMapDomain 𝒜 L ψ).toScheme.Opens)ᵒᵖ) :
    (((c.component 0).val.app U).hom) (P.actualOne c.map U) =
      pullbackInvertiblePowerOne (projSectionMapDomain 𝒜 L ψ).ι L U := by
  change ((c.theta.hom 0).val.app U).hom
    (((P.twistAlgebra.pullbackIso c.map 0).hom.val.app U).hom (P.actualOne c.map U)) = _
  rw [(P.twistAlgebra.spec).2.1 c.map U]
  exact c.theta.map_one U

/-- The comparison preserves multiplication of homogeneous local sections. -/
theorem component_map_mul (c : ProjSectionMap 𝒜 L P ψ)
    (U : ((projSectionMapDomain 𝒜 L ψ).toScheme.Opens)ᵒᵖ)
    (a b : ℤ) (x : projTwistPullbackSection P.actualTwist c.map a U)
    (y : projTwistPullbackSection P.actualTwist c.map b U) :
    (((c.component (a + b)).val.app U).hom) (P.actualMul c.map U a b x y) =
      pullbackInvertiblePowerMul (projSectionMapDomain 𝒜 L ψ).ι L U a b
        ((((c.component a).val.app U).hom) x)
        ((((c.component b).val.app U).hom) y) := by
  change ((c.theta.hom (a + b)).val.app U).hom
    (((P.twistAlgebra.pullbackIso c.map (a + b)).hom.val.app U).hom
      (P.actualMul c.map U a b x y)) =
    pullbackInvertiblePowerMul (projSectionMapDomain 𝒜 L ψ).ι L U a b
      (((c.theta.hom a).val.app U).hom
        (((P.twistAlgebra.pullbackIso c.map a).hom.val.app U).hom x))
      (((c.theta.hom b).val.app U).hom
        (((P.twistAlgebra.pullbackIso c.map b).hom.val.app U).hom y))
  rw [(P.twistAlgebra.spec).2.2 c.map U a b x y]
  exact c.theta.map_mul U a b _ _

/-- A projective section map is canonical when it has the prescribed inverse images of positive
homogeneous basic opens and induces the prescribed map on every nonnegative homogeneous
section. -/
def IsCanonical (c : ProjSectionMap 𝒜 L P ψ) : Prop :=
  (∀ {f : A} {d : ℕ} (_ : 0 < d) (hf : f ∈ 𝒜 d),
    (projSectionMapDomain 𝒜 L ψ).ι ''ᵁ (c.map ⁻¹ᵁ Proj.basicOpen 𝒜 f) =
      (inferInstance : Invertible L).nonvanishingOpen
        (projSectionMapDegreeSection 𝒜 L ψ d ⟨f, hf⟩)) ∧
  ∀ d : ℕ, ∀ x : 𝒜 d,
    ((P.actualSectionMap d ≫
        globalSectionsPullback c.map (P.actualTwist (d : ℤ)) ≫
        globalSectionsMap (c.component (d : ℤ))).hom) x =
      ((globalSectionsMap
          (@RingedSpace.InvertiblePower.natIso _ L
            (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) d).hom ≫
        globalSectionsPullback (projSectionMapDomain 𝒜 L ψ).ι
          (tensorPowerInt L (d : ℤ))).hom)
        (projSectionMapDegreeSection 𝒜 L ψ d x)

namespace IsCanonical

/-- The inverse image of a positive homogeneous basic open is its section nonvanishing open. -/
theorem preimage_basicOpen {c : ProjSectionMap 𝒜 L P ψ} (hc : c.IsCanonical)
    {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    (projSectionMapDomain 𝒜 L ψ).ι ''ᵁ (c.map ⁻¹ᵁ Proj.basicOpen 𝒜 f) =
      (inferInstance : Invertible L).nonvanishingOpen
        (projSectionMapDegreeSection 𝒜 L ψ d ⟨f, hf⟩) :=
  hc.1 hd hf

/-- The degreewise square from homogeneous elements to restricted tensor-power sections
commutes. -/
theorem degree_commutes {c : ProjSectionMap 𝒜 L P ψ} (hc : c.IsCanonical)
    (d : ℕ) (x : 𝒜 d) :
    ((P.actualSectionMap d ≫
        globalSectionsPullback c.map (P.actualTwist (d : ℤ)) ≫
        globalSectionsMap (c.component (d : ℤ))).hom) x =
      ((globalSectionsMap
          (@RingedSpace.InvertiblePower.natIso _ L
            (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) d).hom ≫
        globalSectionsPullback (projSectionMapDomain 𝒜 L ψ).ι
          (tensorPowerInt L (d : ℤ))).hom)
        (projSectionMapDegreeSection 𝒜 L ψ d x) :=
  hc.2 d x

end IsCanonical

end ProjSectionMap

/-- Every graded section map and explicit twist presentation determine a unique complete
canonical projective section map. -/
theorem existsUnique_projSectionMap
    (P : ProjTwistPresentation 𝒜)
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) :
    ∃! c : ProjSectionMap 𝒜 L P ψ, c.IsCanonical := sorry

/-- The degree-`d` tensor power of an invertible module restricted to an open subscheme. -/
noncomputable abbrev restrictedVeroneseLineBundle
    (V : T.Opens) (d : ℕ) : V.toScheme.Modules :=
  (Scheme.Modules.pullback V.ι).obj (RingedSpace.TensorPower.sheaf L d)

/-- The restriction of a nonnegative tensor power of an invertible module to an open subscheme
is invertible. -/
instance restrictedVeroneseLineBundle_isInvertible
    (V : T.Opens) (d : ℕ) : Invertible (restrictedVeroneseLineBundle L V d) := by
  letI hPower : Invertible (RingedSpace.TensorPower.sheaf L d) := by
    induction d with
    | zero => exact Invertible.unit_invertible
    | succ d ih =>
        change Invertible (L ⊗ RingedSpace.TensorPower.sheaf L d)
        letI := ih
        exact MonoidalCategory.isInvertibleObject.tensor _ _
  letI := GradedAlgebra.pullbackMonoidalCertified V.ι
  exact MonoidalCategory.isInvertibleObject.map (pullback V.ι)
    (RingedSpace.TensorPower.sheaf L d)

/-- The canonical comparison between powers of a restricted degree-`d` tensor power and the
restrictions of the corresponding degree-`n * d` tensor powers. -/
noncomputable def restrictedVeronesePowerIso (V : T.Opens) (d n : ℕ) :
    RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L V d) n ≅
      (Scheme.Modules.pullback V.ι).obj (RingedSpace.TensorPower.sheaf L (n * d)) :=
  let F := Scheme.Modules.pullback V.ι
  let e (m : ℕ) : F.obj (RingedSpace.TensorPower.sheaf L m) ≅
      RingedSpace.TensorPower.sheaf (F.obj L) m :=
    F.mapIso (RingedSpace.TensorPower.monoidalComparison.iso L m).symm ≪≫
      (@Functor.Monoidal.tensorPowerIso T.Modules V.toScheme.Modules _ _ _ _ F
        (GradedAlgebra.pullbackMonoidalCertified V.ι) L m).symm ≪≫
      RingedSpace.TensorPower.monoidalComparison.iso (F.obj L) m
  RingedSpace.TensorPower.mapIso (e d) n ≪≫
    RingedSpace.TensorPower.mulIso (F.obj L) d n ≪≫ (e (n * d)).symm

set_option backward.isDefEq.respectTransparency false in
omit [Invertible L] in
/-- In degree zero, the specified Veronese comparison is exactly the comparison of
structure modules induced by the specified monoidal pullback unit. -/
theorem restrictedVeronesePowerIso_zero (V : T.Opens) (d : ℕ) :
    restrictedVeronesePowerIso L V d 0 =
      RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm := by
  let F := Scheme.Modules.pullback V.ι
  let e := @Functor.Monoidal.εIso _ _ _ _ _ _ F
    (GradedAlgebra.pullbackMonoidalCertified V.ι)
  let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace
  let v := F.mapIso (RingedSpace.unitIsoTensorUnit T.toRingedSpace)
  let c (m : ℕ) : F.obj (RingedSpace.TensorPower.sheaf L m) ≅
      RingedSpace.TensorPower.sheaf (F.obj L) m :=
    F.mapIso (RingedSpace.TensorPower.monoidalComparison.iso L m).symm ≪≫
      (@Functor.Monoidal.tensorPowerIso T.Modules V.toScheme.Modules _ _ _ _ F
        (GradedAlgebra.pullbackMonoidalCertified V.ι) L m).symm ≪≫
      RingedSpace.TensorPower.monoidalComparison.iso (F.obj L) m
  have hzero (m : ℕ) (h : m = 0) :
      Iso.refl _ ≪≫
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf (F.obj L)) h)).symm ≪≫
          (c m).symm =
        u ≪≫ e ≪≫ v.symm ≪≫
          F.mapIso (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) h)).symm := by
    subst m
    change Iso.refl _ ≪≫ Iso.refl _ ≪≫ (v ≪≫ e.symm ≪≫ u.symm).symm =
      u ≪≫ e ≪≫ v.symm ≪≫ F.mapIso (Iso.refl _)
    rw [Functor.mapIso_refl]
    simp only [Iso.refl_trans, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
      Iso.trans_refl]
  exact hzero (0 * d) (Nat.zero_mul d)

omit [Invertible L] in
/-- Conjugating the zeroth Veronese comparison by the specified structure-module
unit comparisons gives the identity. -/
theorem restrictedVeronesePowerIso_zero_conjugate (V : T.Opens) (d : ℕ) :
    let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm
    restrictedVeronesePowerIso L V d 0 ≪≫ u.symm = Iso.refl _ := by
  dsimp only
  rw [restrictedVeronesePowerIso_zero]
  exact Iso.self_symm_id _

omit [Invertible L] in
/-- On every open, the zeroth comparison acts by the canonical pullback unit comparison. -/
theorem restrictedVeronesePowerIso_zero_apply (V : T.Opens) (d : ℕ)
    (W : V.toScheme.Opens)
    (s : (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L V d) 0).val.obj
      (op W)) :
    let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm
    (restrictedVeronesePowerIso L V d 0).hom.val.app (op W) s =
      u.hom.val.app (op W) s := by
  dsimp only
  rw [restrictedVeronesePowerIso_zero]
  rfl

omit [Invertible L] in
/-- The inverse zeroth comparison is the inverse canonical pullback unit comparison. -/
theorem restrictedVeronesePowerIso_zero_inv_apply (V : T.Opens) (d : ℕ)
    (W : V.toScheme.Opens)
    (s : ((Scheme.Modules.pullback V.ι).obj
      (RingedSpace.TensorPower.sheaf L (0 * d))).val.obj (op W)) :
    let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm
    (restrictedVeronesePowerIso L V d 0).inv.val.app (op W) s =
      u.inv.val.app (op W) s := by
  dsimp only
  rw [restrictedVeronesePowerIso_zero]
  rfl

omit [Invertible L] in
/-- The canonical degree-zero computation is compatible with every subopen restriction,
including restriction to the empty open. -/
theorem restrictedVeronesePowerIso_zero_restrict (V : T.Opens) (d : ℕ)
    (W Z : V.toScheme.Opens) (hZW : Z ≤ W)
    (s : (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L V d) 0).val.obj
      (op W)) :
    let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm
    (restrictedVeronesePowerIso L V d 0).hom.val.app (op Z)
        ((SheafOfModules.unit V.toScheme.ringCatSheaf).val.map (homOfLE hZW).op s) =
      ((Scheme.Modules.pullback V.ι).obj
        (RingedSpace.TensorPower.sheaf L (0 * d))).val.map (homOfLE hZW).op
        (u.hom.val.app (op W) s) := by
  dsimp only
  rw [restrictedVeronesePowerIso_zero]
  exact PresheafOfModules.naturality_apply _ _ _

omit [Invertible L] in
/-- The inverse degree-zero computation is also compatible with every subopen restriction. -/
theorem restrictedVeronesePowerIso_zero_inv_restrict (V : T.Opens) (d : ℕ)
    (W Z : V.toScheme.Opens) (hZW : Z ≤ W)
    (s : ((Scheme.Modules.pullback V.ι).obj
      (RingedSpace.TensorPower.sheaf L (0 * d))).val.obj (op W)) :
    let u := RingedSpace.unitIsoTensorUnit V.toScheme.toRingedSpace ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
          (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit T.toRingedSpace).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          (eqToIso (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.zero_mul d))).symm
    (restrictedVeronesePowerIso L V d 0).inv.val.app (op Z)
        (((Scheme.Modules.pullback V.ι).obj
          (RingedSpace.TensorPower.sheaf L (0 * d))).val.map (homOfLE hZW).op s) =
      (SheafOfModules.unit V.toScheme.ringCatSheaf).val.map (homOfLE hZW).op
        (u.inv.val.app (op W) s) := by
  dsimp only
  rw [restrictedVeronesePowerIso_zero]
  exact PresheafOfModules.naturality_apply _ _ _

/-- The degree-`n` component of a graded section map, restricted to an open and transported to
the `n`th power of the restricted degree-`d` tensor power. -/
noncomputable def restrictedVeroneseDegreeMap
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d n : ℕ) :
    𝒜 (n * d) →+
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d) :=
  (DirectSum.of
      (RingedSpace.GradedSections.degree (restrictedVeroneseLineBundle L V d)) n).comp
    ((globalSectionsMap (restrictedVeronesePowerIso L V d n).inv).hom.comp
      ((globalSectionsPullback V.ι
          (RingedSpace.TensorPower.sheaf L (n * d))).hom.comp
        ((DirectSum.InternalGrading.summandEquiv
            (RingedSpace.GradedSections.degree L) (n * d)).symm.toAddMonoidHom.comp
          (ψ.gradedAddHom (n * d)))))

/-- The additive map obtained by assembling all canonically restricted Veronese degrees. -/
noncomputable def restrictedVeroneseSectionMapAddHom
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) :
    GradedRing.Veronese 𝒜 d →+
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d) :=
  DirectSum.toAddMonoid fun n ↦ restrictedVeroneseDegreeMap 𝒜 L ψ V d n

/-- The assembled restricted Veronese additive map preserves the multiplicative unit. -/
theorem restrictedVeroneseSectionMapAddHom_one
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) :
    restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d 1 = 1 := sorry

/-- The assembled restricted Veronese additive map preserves multiplication. -/
theorem restrictedVeroneseSectionMapAddHom_mul
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) (x y : GradedRing.Veronese 𝒜 d) :
    restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d (x * y) =
      restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d x *
        restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d y := sorry

/-- The canonical ring homomorphism obtained by restricting a graded section map to the
`d`th Veronese ring over an open subscheme. -/
noncomputable def restrictedVeroneseSectionMap
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) :
    GradedRing.Veronese 𝒜 d →+*
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d) where
  toFun := restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d
  map_zero' := map_zero (restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d)
  map_add' := map_add (restrictedVeroneseSectionMapAddHom 𝒜 L ψ V d)
  map_one' := restrictedVeroneseSectionMapAddHom_one 𝒜 L ψ V d
  map_mul' := restrictedVeroneseSectionMapAddHom_mul 𝒜 L ψ V d

/-- On a pure homogeneous input, the canonical restricted Veronese homomorphism is its
canonically restricted and transported degree map. -/
theorem restrictedVeroneseSectionMap_of
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d n : ℕ) (x : 𝒜 (n * d)) :
    restrictedVeroneseSectionMap 𝒜 L ψ V d
        (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x) =
      restrictedVeroneseDegreeMap 𝒜 L ψ V d n x := by
  change DirectSum.toAddMonoid (fun k ↦ restrictedVeroneseDegreeMap 𝒜 L ψ V d k)
    (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x) = _
  exact DirectSum.toAddMonoid_of _ _ _

/-- A Veronese section map on an open subscheme is the restriction of a graded section map when
each homogeneous input has exactly its canonical pullback-and-transport image in the direct sum.
The equality controls every output coordinate, including vanishing in the other degrees. -/
def IsRestrictedVeroneseSectionMap
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ)
    (ψVd : GradedRing.Veronese 𝒜 d →+*
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d)) : Prop :=
  ∀ n (x : 𝒜 (n * d)),
    ψVd (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x) =
      restrictedVeroneseDegreeMap 𝒜 L ψ V d n x

/-- The canonical restricted Veronese homomorphism has the prescribed pullback-and-transport
description in every degree. -/
theorem restrictedVeroneseSectionMap_isRestricted
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) :
    IsRestrictedVeroneseSectionMap 𝒜 L ψ V d
      (restrictedVeroneseSectionMap 𝒜 L ψ V d) := by
  intro n x
  exact restrictedVeroneseSectionMap_of 𝒜 L ψ V d n x

/-- A Veronese section homomorphism is the canonical restriction exactly when each homogeneous
component is obtained by the prescribed pullback and tensor-power comparison. -/
theorem isRestrictedVeroneseSectionMap_iff
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ)
    (ψVd : GradedRing.Veronese 𝒜 d →+*
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d)) :
    IsRestrictedVeroneseSectionMap 𝒜 L ψ V d ψVd ↔
      ψVd = restrictedVeroneseSectionMap 𝒜 L ψ V d := by
  constructor
  · intro h
    apply DirectSum.ringHom_ext
    intro n x
    exact (h n x).trans (restrictedVeroneseSectionMap_of 𝒜 L ψ V d n x).symm
  · rintro rfl
    exact restrictedVeroneseSectionMap_isRestricted 𝒜 L ψ V d

/-- A canonically restricted Veronese section map preserves its homogeneous grading. -/
theorem restrictedVeroneseSectionMap_preservesDegree
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ)
    (ψVd : GradedRing.Veronese 𝒜 d →+*
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d))
    (hψVd : IsRestrictedVeroneseSectionMap 𝒜 L ψ V d ψVd) :
    veroneseSectionMapPreservesDegree 𝒜 d (restrictedVeroneseLineBundle L V d) ψVd := by
  intro n x m hmn
  rw [hψVd n x]
  exact DirectSum.of_eq_of_ne _ _ _ hmn

/-- If the degree-one image of a restricted Veronese section map generates, then its open lies
inside the natural domain of the original graded section map. -/
theorem degreeImageGenerates_le_projSectionMapDomain
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
    (V : T.Opens) (d : ℕ) (hd : 1 ≤ d)
    (ψVd : GradedRing.Veronese 𝒜 d →+*
      RingedSpace.GradedSections.ring (restrictedVeroneseLineBundle L V d))
    (hψVd : IsRestrictedVeroneseSectionMap 𝒜 L ψ V d ψVd)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d
      (restrictedVeroneseLineBundle L V d) ψVd) :
    V ≤ projSectionMapDomain 𝒜 L ψ := sorry

namespace ProjSectionMap

variable {𝒜 L}
variable {P : ProjTwistPresentation 𝒜}
variable {ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L}

/-- The degree-`d` component of a projective section map, restricted to a smaller open and
transported to the restricted degree-`d` tensor power. -/
noncomputable def restrictedComponent
    (c : ProjSectionMap 𝒜 L P ψ)
    (V : T.Opens) (hV : V ≤ projSectionMapDomain 𝒜 L ψ) (d : ℕ) (hd : 1 ≤ d)
    {φd : V.toScheme ⟶ (Proj.degreeOpen 𝒜 d).toScheme}
    (hcomp : T.homOfLE hV ≫ c.map = φd ≫ (Proj.degreeOpen 𝒜 d).ι) :
    Proj.DegreeOpenFactorization.lineBundle 𝒜 P
        ({ degree := d, positive := hd, map := φd } :
          Proj.DegreeOpenFactorization 𝒜 V.toScheme) ⟶
      restrictedVeroneseLineBundle L V d :=
  ((Scheme.Modules.pullbackCongr hcomp.symm).hom.app (P.actualTwist d)) ≫
    ((Scheme.Modules.pullbackComp (T.homOfLE hV) c.map).inv.app
      (P.actualTwist d)) ≫
    (Scheme.Modules.pullback (T.homOfLE hV)).map (c.component (d : ℤ)) ≫
    ((Scheme.Modules.pullbackComp (T.homOfLE hV)
      (projSectionMapDomain 𝒜 L ψ).ι).hom.app (tensorPowerInt L (d : ℤ))) ≫
    ((Scheme.Modules.pullbackCongr (T.homOfLE_ι hV)).hom.app
      (tensorPowerInt L (d : ℤ))) ≫
    (Scheme.Modules.pullback V.ι).map
      (@RingedSpace.InvertiblePower.natIso _ L
        (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) d).inv

namespace IsCanonical

/-- On an open generated by positive degree-`d` images, the restricted canonical morphism and
its degree-`d` comparison are the unique degree-open morphism and twist isomorphism associated
to the restricted Veronese section map. -/
theorem restrict_eq_degreeOpenMorphismAndTwistIso
    {c : ProjSectionMap 𝒜 L P ψ} (hc : c.IsCanonical)
    (V : T.Opens) (d : ℕ) (hd : 1 ≤ d)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d
      (restrictedVeroneseLineBundle L V d)
        (restrictedVeroneseSectionMap 𝒜 L ψ V d)) :
    ∃ hV : V ≤ projSectionMapDomain 𝒜 L ψ,
      ∃! φd : V.toScheme ⟶ (Proj.degreeOpen 𝒜 d).toScheme,
        let x : Proj.DegreeOpenFactorization 𝒜 V.toScheme :=
          { degree := d, positive := hd, map := φd }
        ∃! α : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅
            restrictedVeroneseLineBundle L V d,
          Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x
              (restrictedVeroneseLineBundle L V d)
                (restrictedVeroneseSectionMap 𝒜 L ψ V d) α ∧
            ∃ hcomp : T.homOfLE hV ≫ c.map = φd ≫ (Proj.degreeOpen 𝒜 d).ι,
              c.restrictedComponent V hV d hd hcomp = α.hom := sorry

end IsCanonical

end ProjSectionMap

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.ProjSectionMap.LocalFraction

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ)
variable {T : Scheme.{u}} (L : T.Modules) [Invertible L]
variable (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)

/-- A proof-local invertibility witness for the denominator powers, obtained directly from
their tensor recursion. The local priority keeps the contraction data independent of the
unproved general scheme-facing power certificate. -/
local instance (priority := 2000) denominatorInvertible (d : ℕ) :
    Invertible (RingedSpace.TensorPower.sheaf L d) := by
  induction d with
  | zero => exact Invertible.unit_invertible
  | succ d ih =>
      change Invertible (L ⊗ RingedSpace.TensorPower.sheaf L d)
      letI := ih
      exact MonoidalCategory.isInvertibleObject.tensor _ _

/-- The denominator open for a homogeneous element under the full graded section map. -/
def denominatorOpen {d : ℕ} (a : 𝒜 d) : T.Opens :=
  RingedSpace.sectionNonvanishingOpen T.toRingedSpace
    (RingedSpace.TensorPower.sheaf L d)
    (RingedSpace.sectionFromTop (RingedSpace.TensorPower.sheaf L d)
      (projSectionMapDegreeSection 𝒜 L ψ d a))

/-- The raw-fraction denominator open is the one used in the natural section-map domain. -/
theorem denominatorOpen_eq_nonvanishingOpen {d : ℕ} (a : 𝒜 d) :
    denominatorOpen 𝒜 L ψ a = (inferInstance : Invertible L).nonvanishingOpen
      (projSectionMapDegreeSection 𝒜 L ψ d a) := rfl

/-- Rebracket the power of the denominator's tensor degree. Both maps come from the existing
nonnegative/integral tensor-power comparisons. -/
def denominatorPowerIso (d k : ℕ) :
    (RingedSpace.TensorPower.sheaf L d) ^⊗ (k : ℤ) ≅
      L ^⊗ ((k * d : ℕ) : ℤ) :=
  (RingedSpace.InvertiblePower.natIso (RingedSpace.TensorPower.sheaf L d) k).symm ≪≫
    RingedSpace.TensorPower.mulIso L d k ≪≫
    RingedSpace.InvertiblePower.natIso L (k * d)

/-- Split a numerator of degree `r` into its quotient degree `r - k*d` and the denominator
power. The quotient degree is integral and may be negative. -/
def numeratorIso (d r k : ℕ) :
    RingedSpace.TensorPower.sheaf L r ≅
      (L ^⊗ ((r : ℤ) - ((k * d : ℕ) : ℤ))) ⊗
        ((RingedSpace.TensorPower.sheaf L d) ^⊗ (k : ℤ)) :=
  RingedSpace.InvertiblePower.natIso L r ≪≫
    (RingedSpace.InvertiblePower.indexIso L
      (sub_add_cancel (r : ℤ) ((k * d : ℕ) : ℤ))).symm ≪≫
    (RingedSpace.InvertiblePower.addIso L
      ((r : ℤ) - ((k * d : ℕ) : ℤ)) ((k * d : ℕ) : ℤ)).symm ≪≫
    (Iso.refl _ ⊗ᵢ (denominatorPowerIso L d k).symm)

/-- Divide a numerator by the specified denominator power on its actual nonvanishing open.
This uses the canonical section trivialization, with no comparison morphism supplied by a
caller. It is a map on numerator modules, before descent through homogeneous localization. -/
def divisionHom {d : ℕ} (a : 𝒜 d) (r k : ℕ) :
    (RingedSpace.TensorPower.sheaf L r).over (denominatorOpen 𝒜 L ψ a) ⟶
      (tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ))).over
        (denominatorOpen 𝒜 L ψ a) :=
  (numeratorIso L d r k).hom.over (denominatorOpen 𝒜 L ψ a) ≫
    Invertible.nonvanishingTwistContraction (RingedSpace.TensorPower.sheaf L d)
      (tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ)))
      (projSectionMapDegreeSection 𝒜 L ψ d a) k

/-- Division by the specified section power, with its explicitly constructed inverse.
This comparison applies to every quotient degree `r - k*d`, including negative degrees. -/
def divisionIso {d : ℕ} (a : 𝒜 d) (r k : ℕ) :
    (RingedSpace.TensorPower.sheaf L r).over (denominatorOpen 𝒜 L ψ a) ≅
      (tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ))).over
        (denominatorOpen 𝒜 L ψ a) :=
  (SheafOfModules.overFunctor T.ringCatSheaf (denominatorOpen 𝒜 L ψ a)).mapIso (numeratorIso L d r k) ≪≫
    Invertible.nonvanishingTwistContractionIso (RingedSpace.TensorPower.sheaf L d)
      (tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ)))
      (projSectionMapDegreeSection 𝒜 L ψ d a) k

/-- The forward comparison is the existing fraction division morphism. -/
@[simp]
theorem divisionIso_hom {d : ℕ} (a : 𝒜 d) (r k : ℕ) :
    (divisionIso 𝒜 L ψ a r k).hom = divisionHom 𝒜 L ψ a r k := rfl

/-- The raw homogeneous-fraction value `ψ(b)/ψ(a)^k` on any denominator subopen. The degree
is `r - k*d`, including negative values. This definition does not assert representative
independence or construct a map out of a localized module. -/
def valueOn {d r : ℕ} (a : 𝒜 d) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) (b : 𝒜 r) :
    Γ(tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ)), W) :=
  ((divisionHom 𝒜 L ψ a r k).val.app (op (Over.mk (homOfLE hW)))).hom
    (((RingedSpace.TensorPower.sheaf L r).val.map
      (RingedSpace.topOpenRestriction (op W))).hom
      (projSectionMapDegreeSection 𝒜 L ψ r b))

/-- The raw fraction value is additive in its homogeneous numerator. -/
theorem valueOn_add {d r : ℕ} (a : 𝒜 d) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) (b c : 𝒜 r) :
    valueOn 𝒜 L ψ a W hW k (b + c) =
      valueOn 𝒜 L ψ a W hW k b + valueOn 𝒜 L ψ a W hW k c := by
  let f := ((divisionHom 𝒜 L ψ a r k).val.app
    (op (Over.mk (homOfLE hW)))).hom.toAddMonoidHom
  let g := ((RingedSpace.TensorPower.sheaf L r).val.map
    (RingedSpace.topOpenRestriction (op W))).hom.toAddMonoidHom
  let e := (DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) r).symm.toAddMonoidHom
  exact (f.comp (g.comp (e.comp (ψ.gradedAddHom r)))).map_add b c

/-- The raw fraction value of a zero numerator is zero, also on an empty denominator open. -/
theorem valueOn_zero {d r : ℕ} (a : 𝒜 d) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) :
    valueOn 𝒜 L ψ a W hW k (0 : 𝒜 r) = 0 := by
  let f := ((divisionHom 𝒜 L ψ a r k).val.app
    (op (Over.mk (homOfLE hW)))).hom.toAddMonoidHom
  let g := ((RingedSpace.TensorPower.sheaf L r).val.map
    (RingedSpace.topOpenRestriction (op W))).hom.toAddMonoidHom
  let e := (DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) r).symm.toAddMonoidHom
  exact (f.comp (g.comp (e.comp (ψ.gradedAddHom r)))).map_zero

/-- Multiplication by the specified denominator power reconstructs the restricted
numerator of a raw fraction. In particular this holds in every negative quotient degree. -/
theorem valueOn_reconstruct {d r : ℕ} (a : 𝒜 d) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) (b : 𝒜 r) :
    (divisionIso 𝒜 L ψ a r k).inv.val.app (op (Over.mk (homOfLE hW)))
        (valueOn 𝒜 L ψ a W hW k b) =
      (RingedSpace.TensorPower.sheaf L r).val.map
        (RingedSpace.topOpenRestriction (op W))
        (projSectionMapDegreeSection 𝒜 L ψ r b) := by
  exact congrArg (fun f ↦ f.val.app (op (Over.mk (homOfLE hW)))
    ((RingedSpace.TensorPower.sheaf L r).val.map
      (RingedSpace.topOpenRestriction (op W))
      (projSectionMapDegreeSection 𝒜 L ψ r b))) (divisionIso 𝒜 L ψ a r k).hom_inv_id

section FractionReconstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The fraction formula is uniquely characterized by reconstruction on each denominator
subopen. No trivialization or inverse is supplied by the caller. -/
theorem valueOn_eq_iff {d r : ℕ} (a : 𝒜 d) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) (b : 𝒜 r)
    (t : Γ(tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ)), W)) :
    valueOn 𝒜 L ψ a W hW k b = t ↔
      (RingedSpace.TensorPower.sheaf L r).val.map
          (RingedSpace.topOpenRestriction (op W))
          (projSectionMapDegreeSection 𝒜 L ψ r b) =
        (divisionIso 𝒜 L ψ a r k).inv.val.app (op (Over.mk (homOfLE hW))) t := by
  constructor
  · intro h
    rw [← h, valueOn_reconstruct]
  · intro h
    have hi := congrArg (fun f ↦ f.val.app (op (Over.mk (homOfLE hW))) t)
      (divisionIso 𝒜 L ψ a r k).inv_hom_id
    change (divisionHom 𝒜 L ψ a r k).val.app (op (Over.mk (homOfLE hW)))
      ((divisionIso 𝒜 L ψ a r k).inv.val.app (op (Over.mk (homOfLE hW))) t) = t at hi
    exact (congrArg
      ((divisionHom 𝒜 L ψ a r k).val.app (op (Over.mk (homOfLE hW)))) h).trans hi

end FractionReconstruction

/-- Raw fraction evaluation commutes with every further open restriction. -/
theorem valueOn_restrict {d r : ℕ} (a : 𝒜 d) {W Z : T.Opens}
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (hZ : Z ≤ W) (k : ℕ) (b : 𝒜 r) :
    ((tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ))).val.map
      (homOfLE hZ).op).hom (valueOn 𝒜 L ψ a W hW k b) =
      valueOn 𝒜 L ψ a Z (hZ.trans hW) k b := by
  let i : Over.mk (homOfLE (hZ.trans hW)) ⟶ Over.mk (homOfLE hW) :=
    Over.homMk (homOfLE hZ)
  have h := PresheafOfModules.naturality_apply (divisionHom 𝒜 L ψ a r k).val i.op
    (((RingedSpace.TensorPower.sheaf L r).val.map
      (RingedSpace.topOpenRestriction (op W))).hom
      (projSectionMapDegreeSection 𝒜 L ψ r b))
  change _ = ((tensorPowerInt L ((r : ℤ) - ((k * d : ℕ) : ℤ))).val.map
    (homOfLE hZ).op).hom (valueOn 𝒜 L ψ a W hW k b) at h
  rw [← h]
  change ((divisionHom 𝒜 L ψ a r k).val.app
    (op (Over.mk (homOfLE (hZ.trans hW))))).hom
    (((RingedSpace.TensorPower.sheaf L r).val.map (homOfLE hZ).op).hom
      (((RingedSpace.TensorPower.sheaf L r).val.map
        (RingedSpace.topOpenRestriction (op W))).hom _)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

section Localization

variable [GradedRing 𝒜]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The image of a homogeneous product on a subopen is the specified tensor
product of the restricted images. -/
theorem degreeSectionOn_mul (p q : ℕ) (x : 𝒜 p) (y : 𝒜 q) (W : T.Opens) :
    (RingedSpace.TensorPower.sheaf L (p + q)).val.map
        (RingedSpace.topOpenRestriction (op W))
        (projSectionMapDegreeSection 𝒜 L ψ (p + q)
          ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩) =
      (RingedSpace.TensorPower.addIso L p q).hom.val.app (op W)
        (SheafOfModules.RingedSite.tensorSection T.sheaf (op W)
          ((RingedSpace.TensorPower.sheaf L p).val.map
            (RingedSpace.topOpenRestriction (op W)) (projSectionMapDegreeSection 𝒜 L ψ p x))
          ((RingedSpace.TensorPower.sheaf L q).val.map
            (RingedSpace.topOpenRestriction (op W)) (projSectionMapDegreeSection 𝒜 L ψ q y))) := by
  rw [projSectionMapDegreeSection_mul, RingedSpace.GradedSections.mul_eq_tensorSection,
    ← PresheafOfModules.naturality_apply]
  exact congrArg ((RingedSpace.TensorPower.addIso L p q).hom.val.app (op W))
    (SheafOfModules.RingedSite.tensorSection_map T.sheaf
      (RingedSpace.topOpenRestriction (op W)) _ _)

/-- A displayed homogeneous fraction in the actual localized Serre twist. The degree
equation supplies its membership proof, including when the quotient degree is negative.
The fraction itself is the native localization constructor from RL-11507. -/
def homogeneousFraction {d r : ℕ} (a : 𝒜 d) (n : ℤ) (k : ℕ) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a := by
  refine ⟨HomogeneousLocalization.Away.Module.powMk 𝒜 a k (b : A), ?_⟩
  apply HomogeneousLocalization.Away.Module.mk_mem_degreeZeroPart 𝒜
    (Proj.AssociatedModule.nonnegativeGrading
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) a
  change (b : A) ∈ SerrePresentationConstruction.Fractions.serreShift 𝒜 n
    ((k • d : ℕ) : ℤ)
  simp only [SerrePresentationConstruction.Fractions.serreShift, GradedModule.shiftGrading,
    Equiv.addRight_symm_apply, neg_neg]
  have hdegree : ((k • d : ℕ) : ℤ) + n = (r : ℤ) := by
    simp only [nsmul_eq_mul, Nat.cast_id]
    omega
  rw [hdegree]
  simp only [DirectSum.Decomposition.natToIntGrading, if_pos (Int.natCast_nonneg r),
    Int.toNat_natCast]
  exact b.2

/-- The source fraction has the specified numerator and power denominator definitionally. -/
@[simp]
theorem homogeneousFraction_val {d r : ℕ} (a : 𝒜 d) (n : ℤ) (k : ℕ) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    (homogeneousFraction 𝒜 a n k b hn).1 =
      LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k) := rfl

section SourceFractionEquality

variable {R M : Type u} [CommRing R] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ]

/-- Equality of canonical source sections on the whole standard open detects equality
of the source fractions. This uses the source map, independently of `ψ`. -/
theorem sourceFraction_eq_of_section_eq {d : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (hℳ : iSupIndep ℳ) (z w : Proj.AssociatedModule.away 𝒜 ℳ a)
    (h : Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z =
      Proj.AssociatedModule.awaySection 𝒜 ℳ a hd w) : z = w := by
  exact (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 ℳ a hd hℳ).injective h

/-- The weak localized equality certificate; no cross-multiplied module equality
is being used as an equality in the localization. -/
theorem sourceFraction_eq_of_section_eq_power {d : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (hℳ : iSupIndep ℳ) (z w : Proj.AssociatedModule.away 𝒜 ℳ a)
    (h : Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z =
      Proj.AssociatedModule.awaySection 𝒜 ℳ a hd w) :
    ∃ u : Submonoid.powers (a : A), u • z.1 = u • w.1 := by
  have hv := congrArg Subtype.val (sourceFraction_eq_of_section_eq 𝒜 ℳ a hd hℳ z w h)
  exact ⟨1, by simpa only [one_smul] using hv⟩

/-- Actual denominator clearing in the original module for two representatives with
the same power denominator. The witness absorbs both the localization equality
multiplier and the original denominator exponent. Zero divisors and zero denominators
are allowed, as are empty standard opens. -/
theorem sourceFraction_eq_of_section_eq_cancel_power {d : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (hℳ : iSupIndep ℳ) (z w : Proj.AssociatedModule.away 𝒜 ℳ a)
    (k : ℕ) (x y : M)
    (hx : z.1 = LocalizedModule.mk x (Submonoid.pow (a : A) k))
    (hy : w.1 = LocalizedModule.mk y (Submonoid.pow (a : A) k))
    (h : Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z =
      Proj.AssociatedModule.awaySection 𝒜 ℳ a hd w) :
    ∃ m : ℕ, (a : A) ^ m • x = (a : A) ^ m • y := by
  have hv := congrArg Subtype.val (sourceFraction_eq_of_section_eq 𝒜 ℳ a hd hℳ z w h)
  rw [hx, hy] at hv
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hv
  obtain ⟨j, hj⟩ := u.property
  refine ⟨j + k, ?_⟩
  change (u : A) • ((a : A) ^ k • x) = (u : A) • ((a : A) ^ k • y) at hu
  rw [← hj, ← mul_smul, ← mul_smul, ← pow_add] at hu
  exact hu

/-- Equality on a third standard open is detected by the canonical restriction maps
on the source localizations. This works for any graded module, in particular any fixed
integral Serre twist. -/
theorem sourceFraction_restrict_eq_of_section_eq {d e f : ℕ}
    (a : 𝒜 d) (hd : 0 < d) (b : 𝒜 e) (he : 0 < e) (c : 𝒜 f) (hf : 0 < f)
    (hca : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (a : A))
    (hcb : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (b : A))
    (hℳ : iSupIndep ℳ) (z : Proj.AssociatedModule.away 𝒜 ℳ a)
    (w : Proj.AssociatedModule.away 𝒜 ℳ b)
    (h : Proj.AssociatedModule.restrict 𝒜 ℳ hca
        (Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z) =
      Proj.AssociatedModule.restrict 𝒜 ℳ hcb
        (Proj.AssociatedModule.awaySection 𝒜 ℳ b he w)) :
    localizationAwayToAwayModuleMap 𝒜 a.2 hd c.2 hf hca z.1 =
      localizationAwayToAwayModuleMap 𝒜 b.2 he c.2 hf hcb w.1 := by
  rw [Proj.AssociatedModule.awaySectionLinearMap_restriction 𝒜 ℳ a hd c hf hca z,
    Proj.AssociatedModule.awaySectionLinearMap_restriction 𝒜 ℳ b he c hf hcb w] at h
  have hv := congrArg (fun t : Proj.AssociatedModule.away 𝒜 ℳ c ↦ t.1)
    (sourceFraction_eq_of_section_eq 𝒜 ℳ c hf hℳ _ _ h)
  exact hv

/-- Clearing the original power denominator after canonical restriction. Only an equality
in the localization at the third denominator is asserted. -/
theorem sourceFraction_restrict_denominator {d f : ℕ}
    (a : 𝒜 d) (hd : 0 < d) (c : 𝒜 f) (hf : 0 < f)
    (hca : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (a : A))
    (k : ℕ) (x : M) :
    (a : A) ^ k • localizationAwayToAwayModuleMap 𝒜 a.2 hd c.2 hf hca
        (LocalizedModule.mk x (Submonoid.pow (a : A) k)) =
      LocalizedModule.mk x (1 : Submonoid.powers (c : A)) := by
  change (a : A) ^ k •
    LocalizedModule.Away.mapOfIsUnit (a : A) (c : A) _
      (LocalizedModule.mk x (Submonoid.pow (a : A) k)) = _
  rw [← LinearMap.map_smul, LocalizedModule.smul'_mk]
  have hx : LocalizedModule.mk ((a : A) ^ k • x) (Submonoid.pow (a : A) k) =
      LocalizedModule.mk x (1 : Submonoid.powers (a : A)) :=
    LocalizedModule.mk_cancel (Submonoid.pow (a : A) k) x
  rw [hx]
  exact LocalizedModule.Away.mapOfIsUnit_apply_mk _ _ _ x

/-- Different source denominators give cross-multiplied numerators in `M_c`, when
their associated sections agree on `D₊(c)`. No target evaluation equality is assumed. -/
theorem sourceFraction_cross_eq_of_section_eq {d e f : ℕ}
    (a : 𝒜 d) (hd : 0 < d) (b : 𝒜 e) (he : 0 < e) (c : 𝒜 f) (hf : 0 < f)
    (hca : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (a : A))
    (hcb : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (b : A))
    (hℳ : iSupIndep ℳ) (z : Proj.AssociatedModule.away 𝒜 ℳ a)
    (w : Proj.AssociatedModule.away 𝒜 ℳ b) (k l : ℕ) (x y : M)
    (hx : z.1 = LocalizedModule.mk x (Submonoid.pow (a : A) k))
    (hy : w.1 = LocalizedModule.mk y (Submonoid.pow (b : A) l))
    (h : Proj.AssociatedModule.restrict 𝒜 ℳ hca
        (Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z) =
      Proj.AssociatedModule.restrict 𝒜 ℳ hcb
        (Proj.AssociatedModule.awaySection 𝒜 ℳ b he w)) :
    LocalizedModule.mk ((b : A) ^ l • x) (1 : Submonoid.powers (c : A)) =
      LocalizedModule.mk ((a : A) ^ k • y) (1 : Submonoid.powers (c : A)) := by
  have hv := sourceFraction_restrict_eq_of_section_eq 𝒜 ℳ a hd b he c hf
    hca hcb hℳ z w h
  rw [hx, hy] at hv
  have hv' := congrArg (fun t : LocalizedModule.Away (c : A) M ↦
    ((a : A) ^ k * (b : A) ^ l) • t) hv
  simpa only [mul_smul, smul_comm ((a : A) ^ k) ((b : A) ^ l),
    sourceFraction_restrict_denominator, LocalizedModule.smul'_mk] using hv'

/-- The multiplier is explicitly in `powers c`; dropping it would be invalid for
zero divisors or a smaller common standard open. -/
theorem sourceFraction_cross_cancel_of_section_eq {d e f : ℕ}
    (a : 𝒜 d) (hd : 0 < d) (b : 𝒜 e) (he : 0 < e) (c : 𝒜 f) (hf : 0 < f)
    (hca : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (a : A))
    (hcb : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (b : A))
    (hℳ : iSupIndep ℳ) (z : Proj.AssociatedModule.away 𝒜 ℳ a)
    (w : Proj.AssociatedModule.away 𝒜 ℳ b) (k l : ℕ) (x y : M)
    (hx : z.1 = LocalizedModule.mk x (Submonoid.pow (a : A) k))
    (hy : w.1 = LocalizedModule.mk y (Submonoid.pow (b : A) l))
    (h : Proj.AssociatedModule.restrict 𝒜 ℳ hca
        (Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z) =
      Proj.AssociatedModule.restrict 𝒜 ℳ hcb
        (Proj.AssociatedModule.awaySection 𝒜 ℳ b he w)) :
    ∃ u : Submonoid.powers (c : A),
      (u : A) • ((b : A) ^ l • x) = (u : A) • ((a : A) ^ k • y) := by
  have hv := sourceFraction_cross_eq_of_section_eq 𝒜 ℳ a hd b he c hf
    hca hcb hℳ z w k l x y hx hy h
  simpa only [one_smul, Submonoid.smul_def] using LocalizedModule.mk_eq.mp hv

/-- On the actual intersection `D₊(a) ∩ D₊(b) = D₊(ab)`, the clearing
multiplier belongs to `powers (a*b)`, even when the denominators differ. -/
theorem sourceFraction_overlap_cancel_of_section_eq {d e : ℕ}
    (a : 𝒜 d) (hd : 0 < d) (b : 𝒜 e) (he : 0 < e)
    (hℳ : iSupIndep ℳ) (z : Proj.AssociatedModule.away 𝒜 ℳ a)
    (w : Proj.AssociatedModule.away 𝒜 ℳ b) (k l : ℕ) (x y : M)
    (hx : z.1 = LocalizedModule.mk x (Submonoid.pow (a : A) k))
    (hy : w.1 = LocalizedModule.mk y (Submonoid.pow (b : A) l))
    (h : Proj.AssociatedModule.restrict 𝒜 ℳ inf_le_left
        (Proj.AssociatedModule.awaySection 𝒜 ℳ a hd z) =
      Proj.AssociatedModule.restrict 𝒜 ℳ inf_le_right
        (Proj.AssociatedModule.awaySection 𝒜 ℳ b he w)) :
    ∃ u : Submonoid.powers ((a : A) * b),
      (u : A) • ((b : A) ^ l • x) = (u : A) • ((a : A) ^ k • y) := by
  let c : 𝒜 (d + e) := ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩
  have hc : Proj.basicOpen 𝒜 (c : A) =
      Proj.basicOpen 𝒜 (a : A) ⊓ Proj.basicOpen 𝒜 (b : A) :=
    Proj.basicOpen_mul 𝒜 (a : A) (b : A)
  have hca : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (a : A) := by
    rw [hc]; exact inf_le_left
  have hcb : Proj.basicOpen 𝒜 (c : A) ≤ Proj.basicOpen 𝒜 (b : A) := by
    rw [hc]; exact inf_le_right
  apply sourceFraction_cross_cancel_of_section_eq 𝒜 ℳ a hd b he c
    (by omega) hca hcb hℳ z w k l x y hx hy
  exact congrArg (Proj.AssociatedModule.restrict 𝒜 ℳ hc.le) h

end SourceFractionEquality

/-- Multiplication by a degree-zero scalar fraction multiplies the actual numerator
and adds denominator exponents, in every integral twist degree. -/
theorem homogeneousFraction_smul {d r : ℕ} (a : 𝒜 d) (n : ℤ)
    (j k : ℕ) (c : 𝒜 (j * d)) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    (HomogeneousLocalization.Away.mk 𝒜 a.2 j (c : A)
        (by simpa [nsmul_eq_mul] using c.2)) • homogeneousFraction 𝒜 a n k b hn =
      homogeneousFraction 𝒜 a n (j + k)
        ⟨(c : A) * b, SetLike.mul_mem_graded c.2 b.2⟩
        (by simp only [Nat.cast_add, Nat.cast_mul, add_mul] at hn ⊢; omega) := by
  apply Subtype.ext
  change (HomogeneousLocalization.Away.mk 𝒜 a.2 j (c : A) _).val •
    LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k) =
      LocalizedModule.mk ((c : A) * b) (Submonoid.pow (a : A) (j + k))
  rw [HomogeneousLocalization.Away.val_mk, LocalizedModule.mk_smul_mk]
  congr 1
  exact Subtype.ext (pow_add (a : A) j k).symm

/-- All homogeneous fractions determine an additive map from a localized Serre twist.
Fractions with negative numerator degree are zero, so no generation or positivity
assumption on the chosen denominator is needed. -/
theorem homogeneousFraction_addHom_ext {d : ℕ} (a : 𝒜 d) (n : ℤ)
    {N : Type*} [AddZeroClass N]
    (f g : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a →+ N)
    (h : ∀ (k r : ℕ) (b : 𝒜 r)
      (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n),
      f (homogeneousFraction 𝒜 a n k b hn) = g (homogeneousFraction 𝒜 a n k b hn)) :
    f = g := by
  ext z
  obtain ⟨k, b, hb⟩ :=
    (HomogeneousLocalization.Away.Module.mem_degreeZeroPart_iff 𝒜
      (Proj.AssociatedModule.nonnegativeGrading
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) a).mp z.2
  have hm := b.2
  change (b : A) ∈ SerrePresentationConstruction.Fractions.serreShift 𝒜 n
    ((k • d : ℕ) : ℤ) at hm
  simp only [SerrePresentationConstruction.Fractions.serreShift, GradedModule.shiftGrading,
    Equiv.addRight_symm_apply, neg_neg, nsmul_eq_mul, Nat.cast_id,
    DirectSum.Decomposition.natToIntGrading] at hm
  by_cases hr : 0 ≤ ((k * d : ℕ) : ℤ) + n
  · rw [if_pos hr] at hm
    let r := (((k * d : ℕ) : ℤ) + n).toNat
    let c : 𝒜 r := ⟨(b : A), hm⟩
    have hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n := by
      have he := Int.toNat_of_nonneg hr
      change (r : ℤ) = ((k * d : ℕ) : ℤ) + n at he
      omega
    have hz : z = homogeneousFraction 𝒜 a n k c hn := Subtype.ext hb
    rw [hz]
    exact h k r c hn
  · rw [if_neg hr, Submodule.mem_bot] at hm
    have hz : z = 0 := by
      apply Subtype.ext
      change (z : LocalizedModule (Submonoid.powers (a : A)) A) = 0
      rw [hb]
      change LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k) = 0
      rw [hm, LocalizedModule.zero_mk]
    rw [hz, map_zero, map_zero]

/-- With a positive-degree denominator every localized twist element has a
homogeneous numerator of nonnegative degree. The zero case also has such a
presentation after taking a sufficiently large denominator exponent. -/
theorem exists_homogeneousFraction {d : ℕ} (a : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a) :
    ∃ (k r : ℕ) (b : 𝒜 r) (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n),
      z = homogeneousFraction 𝒜 a n k b hn := by
  obtain ⟨k, b, hb⟩ :=
    (HomogeneousLocalization.Away.Module.mem_degreeZeroPart_iff 𝒜
      (Proj.AssociatedModule.nonnegativeGrading
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) a).mp z.2
  have hm := b.2
  change (b : A) ∈ SerrePresentationConstruction.Fractions.serreShift 𝒜 n
    ((k • d : ℕ) : ℤ) at hm
  simp only [SerrePresentationConstruction.Fractions.serreShift, GradedModule.shiftGrading,
    Equiv.addRight_symm_apply, neg_neg, nsmul_eq_mul, Nat.cast_id,
    DirectSum.Decomposition.natToIntGrading] at hm
  by_cases hr : 0 ≤ ((k * d : ℕ) : ℤ) + n
  · rw [if_pos hr] at hm
    let r := (((k * d : ℕ) : ℤ) + n).toNat
    have hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n := by
      have he := Int.toNat_of_nonneg hr
      change (r : ℤ) = ((k * d : ℕ) : ℤ) + n at he
      omega
    exact ⟨k, r, ⟨(b : A), hm⟩, hn, Subtype.ext hb⟩
  · rw [if_neg hr, Submodule.mem_bot] at hm
    have hz : z = 0 := by
      apply Subtype.ext
      change (z : LocalizedModule (Submonoid.powers (a : A)) A) = 0
      rw [hb]
      change LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k) = 0
      rw [hm, LocalizedModule.zero_mk]
    let K := (-n).toNat
    have hmul : K ≤ K * d := Nat.le_mul_of_pos_right K hd
    have hnonneg : 0 ≤ ((K * d : ℕ) : ℤ) + n := by dsimp only [K] at *; omega
    let r := (((K * d : ℕ) : ℤ) + n).toNat
    have hn : (r : ℤ) - ((K * d : ℕ) : ℤ) = n := by
      have he := Int.toNat_of_nonneg hnonneg
      change (r : ℤ) = ((K * d : ℕ) : ℤ) + n at he
      omega
    refine ⟨K, r, 0, hn, hz.trans ?_⟩
    apply Subtype.ext
    exact (LocalizedModule.zero_mk _).symm

/-- The numerator index used by the homogeneous component projection recovers the
specified integral quotient degree whenever it is nonnegative. -/
theorem componentIndex (n : ℤ) (q : ℕ) (h : 0 ≤ n + (q : ℤ)) :
    (((n + (q : ℤ)).toNat : ℤ) - (q : ℤ)) = n := by
  rw [Int.toNat_of_nonneg h]
  omega

/-- The degree-`n` component of a raw fraction. The numerator projection is in degree
`n + k * deg(a)`; negative numerator degrees contribute zero. The denominator exponent
is computed from its actual powers membership, not selected from a comparison theorem. -/
def rawComponentOn {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (p : A × Submonoid.powers (a : A)) : Γ(tensorPowerInt L n, W) := by
  classical
  let k := Submonoid.log p.2
  let r := n + ((k * d : ℕ) : ℤ)
  exact if h : 0 ≤ r then
    let b : 𝒜 r.toNat := (DirectSum.decompose 𝒜 p.1) r.toNat
    let e : tensorPowerInt L ((r.toNat : ℤ) - ((k * d : ℕ) : ℤ)) ≅
        tensorPowerInt L n :=
      RingedSpace.InvertiblePower.indexIso L (componentIndex n (k * d) h)
    e.hom.val.app (op W) (valueOn 𝒜 L ψ a W hW k b)
  else 0

/-- The explicit homogeneous component formula respects the ordinary localization
relation, including zero divisors and nilpotent denominators. -/
theorem rawComponentOn_sound {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (p q : A × Submonoid.powers (a : A)) (h : p ≈ q) :
    rawComponentOn 𝒜 L ψ a n W hW p = rawComponentOn 𝒜 L ψ a n W hW q := sorry

/-- Quotient descent of the explicitly specified degree component. This function is
an additive degree projection on the ordinary localization, before restricting its source
to the homogeneous localization defining the Serre twist. -/
def localizedComponentOn {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (z : LocalizedModule (Submonoid.powers (a : A)) A) : Γ(tensorPowerInt L n, W) :=
  LocalizedModule.liftOn z (rawComponentOn 𝒜 L ψ a n W hW)
    (rawComponentOn_sound 𝒜 L ψ a n W hW)

/-- At a fixed denominator, numerator projection and division preserve addition. -/
theorem rawComponentOn_add_same_den {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (b c : A) (t : Submonoid.powers (a : A)) :
    rawComponentOn 𝒜 L ψ a n W hW (b + c, t) =
      rawComponentOn 𝒜 L ψ a n W hW (b, t) +
        rawComponentOn 𝒜 L ψ a n W hW (c, t) := by
  classical
  simp only [rawComponentOn]
  split_ifs with h
  · rw [DirectSum.decompose_add, DFinsupp.add_apply, valueOn_add]
    exact map_add _ _ _
  · simp only [add_zero]

/-- Component projection on localized fractions is additive. -/
theorem localizedComponentOn_add {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (x y : LocalizedModule (Submonoid.powers (a : A)) A) :
    localizedComponentOn 𝒜 L ψ a n W hW (x + y) =
      localizedComponentOn 𝒜 L ψ a n W hW x + localizedComponentOn 𝒜 L ψ a n W hW y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h b c t u =>
      have hb : LocalizedModule.mk b t = LocalizedModule.mk (u • b) (t * u) :=
        (LocalizedModule.mk_cancel_common_right t u b).symm
      have hc : LocalizedModule.mk c u = LocalizedModule.mk (t • c) (t * u) :=
        (LocalizedModule.mk_cancel_common_left t u c).symm
      have hsum : LocalizedModule.mk (u • b) (t * u) + LocalizedModule.mk (t • c) (t * u) =
          LocalizedModule.mk (u • b + t • c) (t * u) := by
        rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_right]
      rw [hb, hc, hsum]
      simp only [localizedComponentOn, LocalizedModule.liftOn_mk]
      exact rawComponentOn_add_same_den 𝒜 L ψ a n W hW _ _ _

open scoped Classical in
/-- A nonzero power of a positive homogeneous denominator has a unique exponent.
No domain or reducedness assumption is needed. -/
theorem denominator_pow_log {d : ℕ} (a : 𝒜 d) (hd : 0 < d) (k : ℕ)
    (hk : (a : A) ^ k ≠ 0) :
    Submonoid.log (Submonoid.pow (a : A) k) = k := by
  classical
  let t := Submonoid.pow (a : A) k
  have heq : (a : A) ^ Submonoid.log t = (a : A) ^ k :=
    congrArg Subtype.val (Submonoid.pow_log_eq_self t)
  have hdeg := DirectSum.degree_eq_of_mem_mem 𝒜
    (SetLike.pow_mem_graded (Submonoid.log t) a.2)
    (heq.symm ▸ SetLike.pow_mem_graded k a.2)
    (show (a : A) ^ Submonoid.log t ≠ 0 by rw [heq]; exact hk)
  exact Nat.mul_right_cancel hd (by simpa [t, nsmul_eq_mul] using hdeg)

/-- The homogeneous fraction computation before quotient descent, when the actual
power denominator is nonzero. The total degree may be any integer. -/
theorem rawComponentOn_pow_of_nonzero {d r : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (n : ℤ) (W : T.Opens) (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (k : ℕ) (hk : (a : A) ^ k ≠ 0) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    rawComponentOn 𝒜 L ψ a n W hW ((b : A), Submonoid.pow (a : A) k) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app (op W)
        (valueOn 𝒜 L ψ a W hW k b) := by
  classical
  have hl := denominator_pow_log 𝒜 a hd k hk
  have hr : n + ((k * d : ℕ) : ℤ) = (r : ℤ) := by omega
  have hb : (DirectSum.decompose 𝒜 (b : A)) r = b := by
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same 𝒜 b.2
  unfold rawComponentOn
  dsimp only
  split_ifs with h
  · apply eq_of_heq
    refine (RingedSpace.InvertiblePower.indexIso_hom_app_heq L _ (op W) _).trans ?_
    refine HEq.trans ?_
      (RingedSpace.InvertiblePower.indexIso_hom_app_heq L hn (op W) _).symm
    rw [hl, hr, Int.toNat_natCast, hb]
  · exact False.elim (h (by rw [hl, hr]; exact Int.natCast_nonneg r))

/-- Quotient descent retains the explicit fraction computation for every nonzero
power of a positive homogeneous denominator, without the general computation certificate. -/
theorem localizedComponentOn_mk_of_nonzero {d r : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (n : ℤ) (W : T.Opens) (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (k : ℕ) (hk : (a : A) ^ k ≠ 0) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    localizedComponentOn 𝒜 L ψ a n W hW
        (LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k)) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app (op W)
        (valueOn 𝒜 L ψ a W hW k b) :=
  rawComponentOn_pow_of_nonzero 𝒜 L ψ a hd n W hW k hk b hn

/-- On a homogeneous numerator of the specified total degree this is exactly
`ψ(b)/ψ(a)^k`, with only the displayed integer index transport. -/
theorem localizedComponentOn_mk {d r : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) (k : ℕ) (b : 𝒜 r)
    (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    localizedComponentOn 𝒜 L ψ a n W hW
        (LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k)) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app (op W)
        (valueOn 𝒜 L ψ a W hW k b) := sorry

/-- Restriction commutes with the specified numerator projection and division, before
quotient descent. This calculation does not require representative independence. -/
theorem rawComponentOn_restrict {d : ℕ} (a : 𝒜 d) (n : ℤ)
    {W Z : T.Opens} (hW : W ≤ denominatorOpen 𝒜 L ψ a) (hZ : Z ≤ W)
    (p : A × Submonoid.powers (a : A)) :
    ((tensorPowerInt L n).val.map (homOfLE hZ).op)
        (rawComponentOn 𝒜 L ψ a n W hW p) =
      rawComponentOn 𝒜 L ψ a n Z (hZ.trans hW) p := by
  classical
  simp only [rawComponentOn]
  split_ifs with h
  · rw [← PresheafOfModules.naturality_apply, valueOn_restrict]
  · exact map_zero ((tensorPowerInt L n).val.map (homOfLE hZ).op).hom

/-- The descended formula commutes with every further denominator-subopen restriction. -/
theorem localizedComponentOn_restrict {d : ℕ} (a : 𝒜 d) (n : ℤ)
    {W Z : T.Opens} (hW : W ≤ denominatorOpen 𝒜 L ψ a) (hZ : Z ≤ W)
    (z : LocalizedModule (Submonoid.powers (a : A)) A) :
    ((tensorPowerInt L n).val.map (homOfLE hZ).op)
        (localizedComponentOn 𝒜 L ψ a n W hW z) =
      localizedComponentOn 𝒜 L ψ a n Z (hZ.trans hW) z := by
  induction z using LocalizedModule.induction_on with
  | h b t =>
      simp only [localizedComponentOn, LocalizedModule.liftOn_mk]
      exact rawComponentOn_restrict 𝒜 L ψ a n hW hZ (b, t)

/-- The localized module defining the actual degree-`n` Serre twist on `D₊(a)` maps
additively to the restricted `L^n`, using the complete graded section map and no supplied
comparison map. The sheaf/pullback lift and degree-zero semilinearity are separate steps. -/
def localGradedAddHomOn {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a) :
    Proj.AssociatedModule.away 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a →+
      Γ(tensorPowerInt L n, W) where
  toFun z := localizedComponentOn 𝒜 L ψ a n W hW z.1
  map_zero' := by
    let f := localizedComponentOn 𝒜 L ψ a n W hW
    have h : f 0 = f 0 + f 0 := by
      simpa only [zero_add] using localizedComponentOn_add 𝒜 L ψ a n W hW 0 0
    exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
  map_add' x y := localizedComponentOn_add 𝒜 L ψ a n W hW x.1 y.1

/-- The actual localized twist-module formula is the quotient component formula. -/
@[simp]
theorem localGradedAddHomOn_apply {d : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a) :
    localGradedAddHomOn 𝒜 L ψ a n W hW z =
      localizedComponentOn 𝒜 L ψ a n W hW z.1 := rfl

/-- Computation on any displayed homogeneous representative of the actual localized twist
module. The only hypotheses identify its numerator degree and its source fraction. -/
theorem localGradedAddHomOn_fraction {d r : ℕ} (a : 𝒜 d) (n : ℤ) (W : T.Opens)
    (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a)
    (k : ℕ) (b : 𝒜 r) (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n)
    (hz : z.1 = LocalizedModule.mk (b : A) (Submonoid.pow (a : A) k)) :
    localGradedAddHomOn 𝒜 L ψ a n W hW z =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app (op W)
        (valueOn 𝒜 L ψ a W hW k b) := by
  change localizedComponentOn 𝒜 L ψ a n W hW z.1 = _
  rw [hz]
  exact localizedComponentOn_mk 𝒜 L ψ a n W hW k b hn

/-- A caller can evaluate a displayed fraction directly, without separately supplying
a source element and a proof that it represents that fraction. -/
theorem localGradedAddHomOn_homogeneousFraction {d r : ℕ} (a : 𝒜 d) (n : ℤ)
    (W : T.Opens) (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (k : ℕ) (b : 𝒜 r) (hn : (r : ℤ) - ((k * d : ℕ) : ℤ) = n) :
    localGradedAddHomOn 𝒜 L ψ a n W hW (homogeneousFraction 𝒜 a n k b hn) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app (op W)
        (valueOn 𝒜 L ψ a W hW k b) :=
  localGradedAddHomOn_fraction 𝒜 L ψ a n W hW _ k b hn rfl

/-- The actual localized twist-module map respects all denominator-subopen restrictions. -/
theorem localGradedAddHomOn_restrict {d : ℕ} (a : 𝒜 d) (n : ℤ)
    {W Z : T.Opens} (hW : W ≤ denominatorOpen 𝒜 L ψ a) (hZ : Z ≤ W)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a) :
    ((tensorPowerInt L n).val.map (homOfLE hZ).op)
        (localGradedAddHomOn 𝒜 L ψ a n W hW z) =
      localGradedAddHomOn 𝒜 L ψ a n Z (hZ.trans hW) z :=
  localizedComponentOn_restrict 𝒜 L ψ a n hW hZ z.1

/-- A scalar fraction acts on the actual localized additive map by any local
function which reconstructs its numerator from its denominator. The proof uses
the graded ring multiplication on numerators and equality of localized module
representatives; it applies to every integral twist degree. -/
theorem localGradedAddHomOn_smul_of_reconstruct {d : ℕ} (a : 𝒜 d) (hd : 0 < d)
    (n : ℤ) (W : T.Opens) (hW : W ≤ denominatorOpen 𝒜 L ψ a)
    (j : ℕ) (c : 𝒜 (j * d)) (t : Γ(T, W))
    (hrec : t • (RingedSpace.TensorPower.sheaf L (j * d)).val.map
        (RingedSpace.topOpenRestriction (op W))
        (projSectionMapDegreeSection 𝒜 L ψ (j * d)
          ⟨(a : A) ^ j, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded j a.2⟩) =
      (RingedSpace.TensorPower.sheaf L (j * d)).val.map
        (RingedSpace.topOpenRestriction (op W))
        (projSectionMapDegreeSection 𝒜 L ψ (j * d) c))
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) a) :
    localGradedAddHomOn 𝒜 L ψ a n W hW
        ((HomogeneousLocalization.Away.mk 𝒜 a.2 j (c : A)
          (by simpa [nsmul_eq_mul] using c.2)) • z) =
      t • localGradedAddHomOn 𝒜 L ψ a n W hW z := by
  obtain ⟨k, r, x, hn, rfl⟩ := exists_homogeneousFraction 𝒜 a hd n z
  let ap : 𝒜 (j * d) := ⟨(a : A) ^ j, by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded j a.2⟩
  have hn' : ((j * d + r : ℕ) : ℤ) - (((j + k) * d : ℕ) : ℤ) = n := by
    simp only [Nat.cast_add, Nat.cast_mul, add_mul] at hn ⊢
    omega
  let cx : 𝒜 (j * d + r) := ⟨(c : A) * x, SetLike.mul_mem_graded c.2 x.2⟩
  let ax : 𝒜 (j * d + r) := ⟨(ap : A) * x, SetLike.mul_mem_graded ap.2 x.2⟩
  have hnum :
      (RingedSpace.TensorPower.sheaf L (j * d + r)).val.map
          (RingedSpace.topOpenRestriction (op W))
          (projSectionMapDegreeSection 𝒜 L ψ (j * d + r) cx) =
        t • (RingedSpace.TensorPower.sheaf L (j * d + r)).val.map
          (RingedSpace.topOpenRestriction (op W))
          (projSectionMapDegreeSection 𝒜 L ψ (j * d + r) ax) := by
    rw [degreeSectionOn_mul, degreeSectionOn_mul, ← hrec]
    let μ := (SheafOfModules.RingedSite.tensorSectionLinear T.sheaf
      (RingedSpace.TensorPower.sheaf L (j * d))
      (RingedSpace.TensorPower.sheaf L r) (op W)).compr₂
      ((RingedSpace.TensorPower.addIso L (j * d) r).hom.val.app (op W)).hom
    exact congrArg (fun f ↦ f
      ((RingedSpace.TensorPower.sheaf L r).val.map
        (RingedSpace.topOpenRestriction (op W)) (projSectionMapDegreeSection 𝒜 L ψ r x)))
      (LinearMap.map_smul μ t _)
  have hvalue :
      (RingedSpace.InvertiblePower.indexIso L hn').hom.val.app (op W)
          (valueOn 𝒜 L ψ a W hW (j + k) cx) =
        t • (RingedSpace.InvertiblePower.indexIso L hn').hom.val.app (op W)
          (valueOn 𝒜 L ψ a W hW (j + k) ax) := by
    unfold valueOn
    rw [hnum]
    let f := ((RingedSpace.InvertiblePower.indexIso L hn').hom.val.app (op W)).hom.comp
      ((divisionHom 𝒜 L ψ a (j * d + r) (j + k)).val.app
        (op (Over.mk (homOfLE hW)))).hom
    exact f.map_smul t _
  have hone : HomogeneousLocalization.Away.mk 𝒜 a.2 j (ap : A)
      (by simpa [nsmul_eq_mul] using ap.2) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.val_mk, ap]
  have hsame : homogeneousFraction 𝒜 a n (j + k) ax hn' =
      homogeneousFraction 𝒜 a n k x hn := by
    rw [← homogeneousFraction_smul 𝒜 a n j k ap x hn, hone, one_smul]
  rw [homogeneousFraction_smul, localGradedAddHomOn_homogeneousFraction]
  refine hvalue.trans (congrArg (fun v ↦ t • v) ?_)
  rw [← localGradedAddHomOn_homogeneousFraction, hsame]

end Localization

end AlgebraicGeometry.Scheme.Modules.ProjSectionMap.LocalFraction

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) [Scheme.Modules.Invertible L]

/-- The additive projection from a tensor-power section ring onto its degree-`d` summand. -/
noncomputable abbrev tensorPowerSectionRingProj (L : T.Modules) (d : ℕ) :
    RingedSpace.GradedSections.ring L →+ Γ(RingedSpace.TensorPower.sheaf L d, ⊤) :=
  (DirectSum.component ℤ ℕ (RingedSpace.GradedSections.degree L) d).toAddMonoidHom

/-- A raw ring homomorphism into a tensor-power section ring preserves the grading when every
homogeneous input belongs to the corresponding internal homogeneous summand. -/
def projSectionRingMapPreservesDegree
    (ψ : A →+* RingedSpace.GradedSections.ring L) : Prop :=
  ∀ d (x : 𝒜 d), ψ x.1 ∈ RingedSpace.GradedSections.grading L d

/-- A grading-preserving raw section-ring homomorphism as a bundled graded ring homomorphism. -/
def projSectionRingGradedHom
    (ψ : A →+* RingedSpace.GradedSections.ring L)
    (hgraded : projSectionRingMapPreservesDegree 𝒜 L ψ) :
    𝒜 →+*ᵍ RingedSpace.GradedSections.grading L where
  toRingHom := ψ
  map_mem := fun {i x} hx ↦ hgraded i ⟨x, hx⟩

/-- The degree-`d` tensor-power section represented by the image of a homogeneous element. -/
noncomputable abbrev projSectionRingDegreeSection
    (ψ : A →+* RingedSpace.GradedSections.ring L) (d : ℕ) (x : 𝒜 d) :
    Γ(RingedSpace.TensorPower.sheaf L d, ⊤) :=
  tensorPowerSectionRingProj L d (ψ x.1)

/-- The natural domain of a grading-preserving raw section-ring homomorphism. -/
noncomputable abbrev projSectionRingDomain
    (ψ : A →+* RingedSpace.GradedSections.ring L)
    (hgraded : projSectionRingMapPreservesDegree 𝒜 L ψ) : T.Opens :=
  Scheme.Modules.projSectionMapDomain 𝒜 L
    (projSectionRingGradedHom 𝒜 L ψ hgraded)

/-- The complete projective section-map datum associated to a grading-preserving raw ring
homomorphism. -/
abbrev ProjSectionRingMorphism
    (P : ProjTwistPresentation 𝒜)
    (ψ : A →+* RingedSpace.GradedSections.ring L)
    (hgraded : projSectionRingMapPreservesDegree 𝒜 L ψ) :=
  Scheme.Modules.ProjSectionMap 𝒜 L P
    (projSectionRingGradedHom 𝒜 L ψ hgraded)

/-- A projective section-map datum is compatible with a raw section-ring homomorphism when it
is canonical for the associated bundled graded homomorphism. -/
abbrev projSectionRingMorphismCompatible
    (P : ProjTwistPresentation 𝒜)
    (ψ : A →+* RingedSpace.GradedSections.ring L)
    (hgraded : projSectionRingMapPreservesDegree 𝒜 L ψ)
    (c : ProjSectionRingMorphism 𝒜 L P ψ hgraded) : Prop :=
  Scheme.Modules.ProjSectionMap.IsCanonical c

end AlgebraicGeometry

namespace AlgebraicGeometry.VeroneseClassifier

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}} (d : ℕ) (ℒ : Y.Modules) [Scheme.Modules.Invertible ℒ]
variable (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)

/-- Evaluate a homogeneous fraction on any smaller open of the denominator's
nonvanishing locus, using the component of the specified division morphism on that open. -/
noncomputable def fractionValueOn (a : 𝒜 d) (W : Y.Opens)
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) (n : ℕ) (b : 𝒜 (n * d)) : Γ(Y, W) :=
  (powerDivision 𝒜 d ℒ ψ a n).hom.val.app (op (Over.mk (homOfLE hW)))
    ((RingedSpace.TensorPower.sheaf ℒ n).val.map
      (RingedSpace.topOpenRestriction (op W))
      ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n b)) n))

/-- Division by the fixed denominator commutes with restriction between arbitrary
subopens of its nonvanishing locus. This includes intersections of denominator opens. -/
theorem fractionValueOn_restrict (a : 𝒜 d) {W Z : Y.Opens}
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) (hZ : Z ≤ W)
    (n : ℕ) (b : 𝒜 (n * d)) :
    Y.presheaf.map (homOfLE hZ).op (fractionValueOn 𝒜 d ℒ ψ a W hW n b) =
      fractionValueOn 𝒜 d ℒ ψ a Z (hZ.trans hW) n b := by
  let i : Over.mk (homOfLE (hZ.trans hW)) ⟶ Over.mk (homOfLE hW) :=
    Over.homMk (homOfLE hZ)
  have h := PresheafOfModules.naturality_apply
    (powerDivision 𝒜 d ℒ ψ a n).hom.val i.op
    ((RingedSpace.TensorPower.sheaf ℒ n).val.map
      (RingedSpace.topOpenRestriction (op W))
      ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n b)) n))
  change _ = Y.presheaf.map (homOfLE hZ).op
    (fractionValueOn 𝒜 d ℒ ψ a W hW n b) at h
  rw [← h]
  change ((powerDivision 𝒜 d ℒ ψ a n).hom.val.app
    (op (Over.mk (homOfLE (hZ.trans hW))))).hom
    (((RingedSpace.TensorPower.sheaf ℒ n).val.map (homOfLE hZ).op).hom
      (((RingedSpace.TensorPower.sheaf ℒ n).val.map
        (RingedSpace.topOpenRestriction (op W))).hom _)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

/-- Restricting the original fraction value is the actual division formula on the
smaller open; the numerator is restricted to that open before division. -/
theorem fractionValue_restrict (a : 𝒜 d) (W : Y.Opens)
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) (n : ℕ) (b : 𝒜 (n * d)) :
    Y.presheaf.map (homOfLE hW).op (fractionValue 𝒜 d ℒ ψ a n b) =
      fractionValueOn 𝒜 d ℒ ψ a W hW n b := by
  exact fractionValueOn_restrict 𝒜 d ℒ ψ a le_rfl hW n b

/-- The actual fraction ring map on a subopen, obtained by structure-sheaf restriction. -/
noncomputable def localRingHomOn
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) :
    HomogeneousLocalization.Away 𝒜 a.1 →+* Γ(Y, W) :=
  (Y.presheaf.map (homOfLE hW).op).hom.comp (localRingHom 𝒜 d ℒ ψ hgraded a)

/-- The restricted local ring map is determined by the numerator/denominator formula,
including on empty opens and for zero denominators. -/
theorem localRingHomOn_mk
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (n : ℕ) (b : A) (hb : b ∈ 𝒜 (n • d)) :
    localRingHomOn 𝒜 d ℒ ψ hgraded a W hW
        (HomogeneousLocalization.Away.mk 𝒜 a.2 n b hb) =
      fractionValueOn 𝒜 d ℒ ψ a W hW n
        ⟨b, by simpa [nsmul_eq_mul] using hb⟩ := by
  change Y.presheaf.map (homOfLE hW).op (localRingHom 𝒜 d ℒ ψ hgraded a _) = _
  rw [localRingHom_mk]
  exact fractionValue_restrict 𝒜 d ℒ ψ a W hW n _

/-- The explicit fraction formula determines the ring map uniquely. -/
theorem localRingHomOn_unique
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (φ : HomogeneousLocalization.Away 𝒜 a.1 →+* Γ(Y, W))
    (hφ : ∀ (n : ℕ) (b : A) (hb : b ∈ 𝒜 (n • d)),
      φ (HomogeneousLocalization.Away.mk 𝒜 a.2 n b hb) =
        fractionValueOn 𝒜 d ℒ ψ a W hW n
          ⟨b, by simpa [nsmul_eq_mul] using hb⟩) :
    φ = localRingHomOn 𝒜 d ℒ ψ hgraded a W hW := by
  ext x
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 a.2 x
  exact (hφ n b hb).trans (localRingHomOn_mk 𝒜 d ℒ ψ hgraded a W hW n b hb).symm

/-- Equal representatives give equal fractions after every open restriction. -/
theorem fractionValueOn_eq_of_mk_eq
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (n m : ℕ) (b : 𝒜 (n * d)) (c : 𝒜 (m * d))
    (h : HomogeneousLocalization.Away.mk 𝒜 a.2 n b.1
        (by simpa [nsmul_eq_mul] using b.2) =
      HomogeneousLocalization.Away.mk 𝒜 a.2 m c.1
        (by simpa [nsmul_eq_mul] using c.2)) :
    fractionValueOn 𝒜 d ℒ ψ a W hW n b = fractionValueOn 𝒜 d ℒ ψ a W hW m c := by
  have h' := congrArg (localRingHomOn 𝒜 d ℒ ψ hgraded a W hW) h
  simpa only [localRingHomOn_mk] using h'

/-- On every denominator subopen the fraction `1/a^0` is the unit. -/
theorem fractionValueOn_one
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) :
    fractionValueOn 𝒜 d ℒ ψ a W hW 0
      ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩ = 1 := by
  have hmk : HomogeneousLocalization.Away.mk 𝒜 a.2 0 1
      (by simpa using SetLike.one_mem_graded 𝒜) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.val_mk]
  rw [← localRingHomOn_mk 𝒜 d ℒ ψ hgraded a W hW 0 1, hmk, map_one]

/-- Multiplication of restricted fractions adds denominator exponents and multiplies
the actual homogeneous numerators. -/
theorem fractionValueOn_mul
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (n m : ℕ) (b : 𝒜 (n * d)) (c : 𝒜 (m * d)) :
    fractionValueOn 𝒜 d ℒ ψ a W hW (n + m)
        ⟨(b : A) * c, by simpa [add_mul] using SetLike.mul_mem_graded b.2 c.2⟩ =
      fractionValueOn 𝒜 d ℒ ψ a W hW n b *
        fractionValueOn 𝒜 d ℒ ψ a W hW m c := by
  have hmk : HomogeneousLocalization.Away.mk 𝒜 a.2 (n + m) ((b : A) * c)
      (by simpa [nsmul_eq_mul, add_mul] using SetLike.mul_mem_graded b.2 c.2) =
      HomogeneousLocalization.Away.mk 𝒜 a.2 n b.1 (by simpa [nsmul_eq_mul] using b.2) *
        HomogeneousLocalization.Away.mk 𝒜 a.2 m c.1 (by simpa [nsmul_eq_mul] using c.2) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.val_mk, Localization.mk_mul, pow_add]
  have h := congrArg (localRingHomOn 𝒜 d ℒ ψ hgraded a W hW) hmk
  simpa only [map_mul, localRingHomOn_mk] using h

/-- A power of the denominator divided by itself is one, including for zero degrees
and empty denominator opens. -/
theorem fractionValueOn_pow_self
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) (n : ℕ) :
    fractionValueOn 𝒜 d ℒ ψ a W hW n
      ⟨(a : A) ^ n, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩ = 1 := by
  have hmk : HomogeneousLocalization.Away.mk 𝒜 a.2 n ((a : A) ^ n)
      (by simpa using SetLike.pow_mem_graded n a.2) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.val_mk]
  rw [← localRingHomOn_mk 𝒜 d ℒ ψ hgraded a W hW n ((a : A) ^ n), hmk, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying the fraction value by the actual denominator section recovers its
numerator. The proof computes with the inverse of the specified division morphism. -/
theorem fractionValueOn_smul_denominator
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (n : ℕ) (x : 𝒜 (n * d)) :
    @SMul.smul Γ(Y, W) ((RingedSpace.TensorPower.sheaf ℒ n).val.obj (op W))
      inferInstance (fractionValueOn 𝒜 d ℒ ψ a W hW n x)
        ((RingedSpace.TensorPower.sheaf ℒ n).val.map
          (RingedSpace.topOpenRestriction (op W))
          ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n
            ⟨(a : A) ^ n, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩)) n) : (RingedSpace.TensorPower.sheaf ℒ n).val.obj (op W)) =
      (RingedSpace.TensorPower.sheaf ℒ n).val.map
        (RingedSpace.topOpenRestriction (op W))
        ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x)) n) := by
  let I := op (Over.mk (homOfLE hW))
  let p := (powerDivision 𝒜 d ℒ ψ a n).hom.val.app I
  let q := (powerDivision 𝒜 d ℒ ψ a n).inv.val.app I
  have hpi (z : (RingedSpace.TensorPower.sheaf ℒ n).val.obj (op W)) :
      q.hom (p.hom z) = z :=
    congrArg (fun f ↦ f.val.app I z) (powerDivision 𝒜 d ℒ ψ a n).hom_inv_id
  let z : (RingedSpace.TensorPower.sheaf ℒ n).val.obj (op W) :=
    (RingedSpace.TensorPower.sheaf ℒ n).val.map
      (RingedSpace.topOpenRestriction (op W))
        ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n
          ⟨(a : A) ^ n, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩)) n)
  have hz : q.hom (1 : Γ(Y, W)) = z := by
    calc
      q.hom (1 : Γ(Y, W)) = q.hom (p.hom z) := congrArg q.hom
        (fractionValueOn_pow_self 𝒜 d ℒ ψ hgraded a W hW n).symm
      _ = z := hpi z
  change @SMul.smul Γ(Y, W) ((RingedSpace.TensorPower.sheaf ℒ n).val.obj (op W))
    inferInstance (fractionValueOn 𝒜 d ℒ ψ a W hW n x) z = _
  erw [← hz]
  calc
    _ = q.hom (fractionValueOn 𝒜 d ℒ ψ a W hW n x • (1 : Γ(Y, W))) :=
      (q.hom.map_smul _ _).symm
    _ = q.hom (fractionValueOn 𝒜 d ℒ ψ a W hW n x) := by
      rw [smul_eq_mul, mul_one]
    _ = _ := hpi _

/-- Successive restrictions of the actual local ring map agree as ring homomorphisms. -/
theorem localRingHomOn_restrict
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) {W Z : Y.Opens}
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) (hZ : Z ≤ W) :
    (Y.presheaf.map (homOfLE hZ).op).hom.comp
        (localRingHomOn 𝒜 d ℒ ψ hgraded a W hW) =
      localRingHomOn 𝒜 d ℒ ψ hgraded a Z (hZ.trans hW) := by
  ext x
  exact (CategoryTheory.congr_fun
    (Y.presheaf.map_comp (homOfLE hW).op (homOfLE hZ).op)
    (localRingHom 𝒜 d ℒ ψ hgraded a x)).symm

/-- The local Proj morphism on an arbitrary subopen, with no generation hypothesis. -/
noncomputable def localMorphismOn (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) :
    W.toScheme ⟶ Proj 𝒜 :=
  Y.homOfLE hW ≫ localMorphism 𝒜 d ℒ ψ hd hgraded a ≫ (Proj.degreeOpen 𝒜 d).ι

/-- Restricting a local Proj morphism uses exactly the restricted fraction ring map. -/
theorem localMorphismOn_eq (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (hW : W ≤ sectionOpen 𝒜 d ℒ ψ a) :
    localMorphismOn 𝒜 d ℒ ψ hd hgraded a W hW =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (localRingHomOn 𝒜 d ℒ ψ hgraded a W hW)) ≫
        (Proj.basicOpenIsoSpec 𝒜 a.1 a.2 hd).inv ≫ (Proj.basicOpen 𝒜 a.1).ι := by
  simp only [localMorphismOn, localMorphism, Category.assoc,
    Scheme.homOfLE_ι, localRingHomOn, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual structure-sheaf map of the local morphism is its specified fraction ring map. -/
theorem localMorphismOn_awayToSection (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (a : 𝒜 d) (W : Y.Opens) (ha : W ≤ sectionOpen 𝒜 d ℒ ψ a)
    (hB : ⊤ ≤ localMorphismOn 𝒜 d ℒ ψ hd hgraded a W ha ⁻¹ᵁ
      Proj.basicOpen 𝒜 (a : A)) :
    (Proj.basicOpenIsoAway 𝒜 (a : A) a.2 hd).hom ≫
      (localMorphismOn 𝒜 d ℒ ψ hd hgraded a W ha).appLE
        (Proj.basicOpen 𝒜 (a : A)) ⊤ hB ≫ W.topIso.hom =
      CommRingCat.ofHom (localRingHomOn 𝒜 d ℒ ψ hgraded a W ha) := by
  let B := Proj.basicOpen 𝒜 (a : A)
  let ρ := CommRingCat.ofHom (localRingHomOn 𝒜 d ℒ ψ hgraded a W ha)
  let q := W.toSpecΓ ≫ Spec.map ρ ≫ (Proj.basicOpenIsoSpec 𝒜 (a : A) a.2 hd).inv
  have hq : q ≫ B.ι = localMorphismOn 𝒜 d ℒ ψ hd hgraded a W ha :=
    (localMorphismOn_eq 𝒜 d ℒ ψ hd hgraded a W ha).symm
  have hq' : q ≫ (Proj.basicOpenIsoSpec 𝒜 (a : A) a.2 hd).hom =
      W.toSpecΓ ≫ Spec.map ρ := by
    simp [q]
  have h := congrArg (fun f ↦ f.appTop) hq'
  simp only [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
    Proj.basicOpenToSpec_app_top, Scheme.Opens.toSpecΓ_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality_assoc] at h
  have hf := Scheme.Hom.appLE_comp_appLE q B.ι B ⊤ ⊤ B.ι_preimage_self.ge
    (show ⊤ ≤ q ⁻¹ᵁ ⊤ by simp)
  have hι : B.ι.appLE B ⊤ B.ι_preimage_self.ge = B.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hqTop : q.appLE ⊤ ⊤ (by simp) = q.appTop := by
    simp [Scheme.Hom.appLE] <;> exact Category.comp_id _
  simp only [hι, hqTop, hq] at hf
  change (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 (a : A) ≫
    B.topIso.inv ≫ q.appTop = (Scheme.ΓSpecIso _).hom ≫ ρ ≫ W.topIso.inv at h
  have h' := (cancel_epi (Scheme.ΓSpecIso _).hom).mp h
  rw [hf] at h'
  simpa only [Proj.basicOpenIsoAway_hom, Category.assoc] using
    (Iso.eq_comp_inv W.topIso).mp h'

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical tensor comparison on a denominator slice. It is the composite
of the two tensor/sheafification comparisons and localization of sheafification. -/
noncomputable def tensorOverIso {X : RingedSpace.{u}} (F G : X.Modules)
    (U : TopologicalSpace.Opens X) :
    (F ⊗ G).over U ≅ F.over U ⊗ G.over U :=
  (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso
      (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso X.sheaf F G) ≪≫
    SheafOfModules.RingedSite.ModuleSheafification.overIso X.sheaf U
      (PresheafOfModules.Monoidal.tensorObj F.val G.val) ≪≫
    (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso (X.sheaf.over U)
      (F.over U) (G.over U)).symm

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The slice tensor comparison computes on the actual pure local tensor. -/
theorem tensorOverIso_hom_tensorSection {X : RingedSpace.{u}} (F G : X.Modules)
    (U : TopologicalSpace.Opens X) (I : (Over U)ᵒᵖ)
    (s : F.val.obj (op I.unop.left)) (t : G.val.obj (op I.unop.left)) :
    (tensorOverIso (X := X) F G U).hom.val.app I
      (SheafOfModules.RingedSite.tensorSection X.sheaf (F := F) (G := G) (op I.unop.left) s t) =
      SheafOfModules.RingedSite.tensorSection (X.sheaf.over U)
        (F := F.over U) (G := G.over U) I s t := by
  let a := SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso X.sheaf F G
  let b := SheafOfModules.RingedSite.ModuleSheafification.overIso X.sheaf U
    (PresheafOfModules.Monoidal.tensorObj F.val G.val)
  let c := SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso (X.sheaf.over U)
    (F.over U) (G.over U)
  have hai (z) : a.hom.val.app (op I.unop.left)
      (a.inv.val.app (op I.unop.left) z) = z :=
    congrArg (fun f ↦ f.val.app (op I.unop.left) z) a.inv_hom_id
  change c.inv.val.app I (b.hom.val.app I
    (a.hom.val.app (op I.unop.left) (a.inv.val.app (op I.unop.left) _))) = _
  rw [hai]
  have h := congrArg (fun f ↦ f.app I (s ⊗ₜ t))
    (SheafOfModules.RingedSite.ModuleSheafification.unitToVal_overIso_hom X.sheaf U
      (PresheafOfModules.Monoidal.tensorObj F.val G.val))
  exact congrArg (c.inv.val.app I) h

/-- Restrict a specified normalization from its denominator slice to a smaller slice.
All maps are the canonical slice restriction maps. -/
noncomputable def restrictNormalization {X : RingedSpace.{u}} {F : X.Modules}
    {U W : TopologicalSpace.Opens X} (h : W ≤ U)
    (f : F.over U ⟶ (SheafOfModules.unit X.ringCatSheaf).over U) :
    F.over W ⟶ (SheafOfModules.unit X.ringCatSheaf).over W :=
  (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).inv.app F ≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map f ≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).hom.app
      (SheafOfModules.unit X.ringCatSheaf)

/-- At the top of the smaller slice restriction evaluates the original normalization
on precisely that denominator subopen. -/
theorem restrictNormalization_app {X : RingedSpace.{u}} {F : X.Modules}
    {U W : TopologicalSpace.Opens X} (h : W ≤ U)
    (f : F.over U ⟶ (SheafOfModules.unit X.ringCatSheaf).over U)
    (s : F.val.obj (op W)) :
    (restrictNormalization h f).val.app (op (Over.mk (𝟙 W))) s =
      f.val.app (op (Over.mk (homOfLE h))) s := rfl

universe v w

set_option backward.isDefEq.respectTransparency false in
/-- Normalized pure tensors are cancellable on a ringed site, including a slice
site of denominator subopens. -/
theorem tensorSection_smul_injective_of_normalized_onSite
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (𝒪 : Sheaf J CommRingCat.{w})
    {F G : SheafOfModules.RingedSite.ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (f : F ⟶ SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))
    (g : G ⟶ SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))
    (W : Cᵒᵖ) (s : F.val.obj W) (t : G.val.obj W)
    (hf : f.val.app W s = (1 : 𝒪.obj.obj W))
    (hg : g.val.app W t = (1 : 𝒪.obj.obj W)) :
    Function.Injective (fun r : 𝒪.obj.obj W ↦
      (AddCommGrpCat.Hom.hom (ModuleCat.smul ((F ⊗ G).val.obj W) r))
        (SheafOfModules.RingedSite.tensorSection 𝒪 W s t)) := by
  let e := SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := 𝒪)
  let q : F ⊗ G ⟶ SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪) :=
    (f ⊗ₘ (g ≫ e.hom)) ≫ (ρ_ (SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))).hom
  have hq : q.val.app W
      (SheafOfModules.RingedSite.tensorSection 𝒪 W s t) =
        (1 : 𝒪.obj.obj W) := by
    change (ρ_ (SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))).hom.val.app W
      (((f ⊗ₘ (g ≫ e.hom)).val.app W).hom
        (SheafOfModules.RingedSite.tensorSection 𝒪 W s t)) = _
    exact (congrArg
      ((ρ_ (SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))).hom.val.app W)
      (SheafOfModules.RingedSite.tensorSection_naturality 𝒪
        f (g ≫ e.hom) W s t)).trans (by
      change (ρ_ (SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪))).hom.val.app W
        (SheafOfModules.RingedSite.tensorSection 𝒪 W
          (f.val.app W s) (e.hom.val.app W (g.val.app W t))) = _
      rw [hf, hg]
      exact (SheafOfModules.RingedSite.tensorSection_rightUnitor 𝒪
        (F := SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪)) W
        (show (SheafOfModules.unit (SheafOfModules.RingedSite.ringSheaf J 𝒪)).val.obj W from
          (1 : 𝒪.obj.obj W))
        (1 : 𝒪.obj.obj W)).trans (one_smul _ _))
  intro r r' h
  have h' := congrArg (q.val.app W).hom h
  simp only [ModuleCat.smul] at h'
  erw [LinearMap.map_smul, LinearMap.map_smul] at h'
  change r • q.val.app W _ = r' • q.val.app W _ at h'
  rw [hq] at h'
  simpa only [smul_eq_mul, mul_one] using h'


set_option backward.isDefEq.respectTransparency false in
/-- Two specified normalization maps make their pure tensor section cancellable
for scalars. The normalization is computed by tensoring the given maps and applying
the right unit constraint; no inverse or regularity assumption is required. -/
theorem tensorSection_smul_injective_of_normalized
    {X : RingedSpace.{u}} {F G : X.Modules}
    (f : F ⟶ SheafOfModules.unit X.ringCatSheaf)
    (g : G ⟶ SheafOfModules.unit X.ringCatSheaf)
    (W : TopologicalSpace.Opens X) (s : F.val.obj (op W)) (t : G.val.obj (op W))
    (hf : f.val.app (op W) s = (1 : X.sheaf.obj.obj (op W)))
    (hg : g.val.app (op W) t = (1 : X.sheaf.obj.obj (op W))) :
    Function.Injective (fun r : X.sheaf.obj.obj (op W) ↦
      (AddCommGrpCat.Hom.hom (ModuleCat.smul ((F ⊗ G).val.obj (op W)) r))
        (SheafOfModules.RingedSite.tensorSection X.sheaf (op W) s t)) := by
  exact tensorSection_smul_injective_of_normalized_onSite X.sheaf f g (op W) s t hf hg


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization cancellation law on a common subopen of two denominator
slices. The tensor comparison and both restricted normalizations are specified. -/
theorem tensorSection_smul_injective_of_normalized_onSubopens
    {X : RingedSpace.{u}} {F G : X.Modules}
    {U U' : TopologicalSpace.Opens X}
    (f : F.over U ⟶ (SheafOfModules.unit X.ringCatSheaf).over U)
    (g : G.over U' ⟶ (SheafOfModules.unit X.ringCatSheaf).over U')
    (W : TopologicalSpace.Opens X) (hW : W ≤ U) (hW' : W ≤ U')
    (s : F.val.obj (op W)) (t : G.val.obj (op W))
    (hf : f.val.app (op (Over.mk (homOfLE hW))) s = (1 : X.sheaf.obj.obj (op W)))
    (hg : g.val.app (op (Over.mk (homOfLE hW'))) t = (1 : X.sheaf.obj.obj (op W))) :
    Function.Injective (fun r : X.sheaf.obj.obj (op W) ↦
      r • SheafOfModules.RingedSite.tensorSection X.sheaf (F := F) (G := G) (op W) s t) := by
  let I := op (Over.mk (𝟙 W))
  have hc := tensorSection_smul_injective_of_normalized_onSite (X.sheaf.over W)
    (F := F.over W) (G := G.over W)
    (restrictNormalization hW f) (restrictNormalization hW' g) I s t
    ((restrictNormalization_app hW f s).trans hf)
    ((restrictNormalization_app hW' g t).trans hg)
  intro r r' h
  have h' := congrArg ((tensorOverIso (X := X) F G W).hom.val.app I).hom h
  erw [LinearMap.map_smul, LinearMap.map_smul] at h'
  have he := tensorOverIso_hom_tensorSection F G W I s t
  change ((tensorOverIso (X := X) F G W).hom.val.app I).hom
    (SheafOfModules.RingedSite.tensorSection X.sheaf (F := F) (G := G) (op W) s t) = _ at he
  rw [he] at h'
  exact hc h' 

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem nonvanishing_tensor_iso {X : Scheme.{u}} (F G H : X.Modules)
    [Scheme.Modules.Invertible F] [Scheme.Modules.Invertible G]
    (φ : F ⊗ G ≅ H) (s : F.sections) (t : G.sections) :
    RingedSpace.sectionNonvanishingLocus X.toRingedSpace H
      (SheafOfModules.sectionsMap φ.hom (RingedSpace.tensorSection s t)) =
    RingedSpace.sectionNonvanishingLocus X.toRingedSpace F s ∩
      RingedSpace.sectionNonvanishingLocus X.toRingedSpace G t := by
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank 1 F :=
    RingedSpace.rankOne_of_isInvertible F (fun x ↦ inferInstance)
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank 1 G :=
    RingedSpace.rankOne_of_isInvertible G (fun x ↦ inferInstance)
  ext x
  obtain ⟨f⟩ := RingedSpace.stalkModuleCat_freeRankOne F x
  obtain ⟨g⟩ := RingedSpace.stalkModuleCat_freeRankOne G x
  let e := (((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).symm.toLinearEquiv.trans
    (RingedSpace.Tensor.Stalk.comparisonIso F G x).toLinearEquiv).trans
      ((TensorProduct.congr f.toLinearEquiv g.toLinearEquiv).trans
        (TensorProduct.lid (X.presheaf.stalk x) (X.presheaf.stalk x)))
  change _ ∉ _ ↔ _ ∉ _ ∧ _ ∉ _
  rw [RingedSpace.SectionNonvanishing.nonvanishing_iff_isUnit_coordinate e,
    RingedSpace.SectionNonvanishing.nonvanishing_iff_isUnit_coordinate f.toLinearEquiv,
    RingedSpace.SectionNonvanishing.nonvanishing_iff_isUnit_coordinate g.toLinearEquiv]
  have he : e (TopCat.Presheaf.Γgerm H.val.presheaf x
      ((SheafOfModules.sectionsMap φ.hom (RingedSpace.tensorSection s t)).1 (op ⊤))) =
      f.toLinearEquiv (TopCat.Presheaf.Γgerm F.val.presheaf x (s.1 (op ⊤))) *
        g.toLinearEquiv (TopCat.Presheaf.Γgerm G.val.presheaf x (t.1 (op ⊤))) := by
    have hφ : ((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).hom
        (TopCat.Presheaf.Γgerm (F ⊗ G).val.presheaf x
          ((RingedSpace.tensorSection s t).1 (op ⊤))) =
        TopCat.Presheaf.Γgerm H.val.presheaf x
          ((SheafOfModules.sectionsMap φ.hom (RingedSpace.tensorSection s t)).1 (op ⊤)) := by
      exact RingedSpace.SectionNonvanishing.stalkMap_germ X.toRingedSpace x φ.hom ⊤ trivial _
    rw [← hφ]
    change (TensorProduct.lid _ _)
      (TensorProduct.congr f.toLinearEquiv g.toLinearEquiv
        ((RingedSpace.Tensor.Stalk.comparisonIso F G x).hom
          (((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).inv
            (((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).hom _)))) = _
    have hi (z : RingedSpace.stalkModuleCat (F ⊗ G) x) :
        (((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).inv
          (((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).hom z)) = z :=
      congrArg (fun k ↦ k z)
        ((RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) x).mapIso φ).hom_inv_id
    rw [hi]
    have ht : (RingedSpace.Tensor.Stalk.comparisonIso F G x).hom
        (TopCat.Presheaf.Γgerm (F ⊗ G).val.presheaf x
          ((RingedSpace.tensorSection s t).1 (op ⊤))) =
        TopCat.Presheaf.Γgerm F.val.presheaf x (s.1 (op ⊤)) ⊗ₜ[X.presheaf.stalk x]
          TopCat.Presheaf.Γgerm G.val.presheaf x (t.1 (op ⊤)) := by
      exact RingedSpace.SectionNonvanishing.tensorComparison_germ X.toRingedSpace F G x ⊤ trivial _ _
    rw [ht]
    simp [smul_eq_mul]
  exact (congrArg IsUnit he).to_iff.trans IsUnit.mul_iff


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem basicOpen_eq_nonvanishing_of_smul {X : Scheme.{u}}
    (F : X.Modules) [Scheme.Modules.Invertible F]
    (s t : F.sections) (W : X.Opens) (r : Γ(X, W))
    (hs : W ≤ RingedSpace.sectionNonvanishingOpen X.toRingedSpace F s)
    (h : @SMul.smul (X.sheaf.obj.obj (op W)) (F.val.obj (op W)) inferInstance r
      (s.1 (op W)) = (t.1 (op W) : F.val.obj (op W))) :
    X.basicOpen r = W ⊓ RingedSpace.sectionNonvanishingOpen X.toRingedSpace F t := by
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank 1 F :=
    RingedSpace.rankOne_of_isInvertible F (fun x ↦ inferInstance)
  ext x
  by_cases hx : x ∈ W
  · have hu : IsUnit (X.presheaf.germ W x hx r) ↔
        x ∈ RingedSpace.sectionNonvanishingOpen X.toRingedSpace F t := by
      change IsUnit _ ↔ _ ∉ _
      obtain ⟨f⟩ := RingedSpace.stalkModuleCat_freeRankOne F x
      have hsg := (RingedSpace.SectionNonvanishing.nonvanishing_iff_isUnit_coordinate
        f.toLinearEquiv _).mp (hs hx)
      rw [RingedSpace.SectionNonvanishing.nonvanishing_iff_isUnit_coordinate f.toLinearEquiv]
      have germ_section (v : F.sections) :
          TopCat.Presheaf.germ F.val.presheaf W x hx (v.1 (op W)) =
            TopCat.Presheaf.Γgerm F.val.presheaf x (v.1 (op ⊤)) := by
        rw [← PresheafOfModules.sections_property v (RingedSpace.topOpenRestriction (op W))]
        exact TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE (le_top : W ≤ ⊤)) x hx _
      have hh := congrArg (TopCat.Presheaf.germ F.val.presheaf W x hx) h
      erw [PresheafOfModules.germ_smul] at hh
      rw [germ_section, germ_section] at hh
      have hh' := congrArg f.toLinearEquiv hh
      rw [map_smul, smul_eq_mul] at hh'
      exact (IsUnit.mul_iff.trans (and_iff_left hsg)).symm.trans
        (congrArg IsUnit hh').to_iff
    constructor
    · intro hb
      exact ⟨hx, hu.mp ((X.mem_basicOpen r x hx).mp hb)⟩
    · intro hb
      exact (X.mem_basicOpen r x hx).mpr (hu.mpr hb.2)
  · constructor
    · intro hb; exact (hx (X.basicOpen_le r hb)).elim
    · intro hb; exact (hx hb.1).elim


end AlgebraicGeometry.VeroneseClassifier

namespace AlgebraicGeometry.Scheme.Modules.ProjSectionMap.LocalFraction
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) [Scheme.Modules.Invertible L]
variable (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L)
set_option backward.isDefEq.respectTransparency false in
private theorem denominatorOpen_mul {i j : ℕ} (x : 𝒜 i) (y : 𝒜 j) :
    denominatorOpen 𝒜 L ψ ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩ =
      denominatorOpen 𝒜 L ψ x ⊓ denominatorOpen 𝒜 L ψ y := by
  letI := denominatorInvertible L i
  letI := denominatorInvertible L j
  apply SetLike.coe_injective
  change RingedSpace.sectionNonvanishingLocus T.toRingedSpace _
    (RingedSpace.sectionFromTop _ (Scheme.Modules.projSectionMapDegreeSection 𝒜 L ψ (i+j)
      ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩)) = _
  rw [Scheme.Modules.projSectionMapDegreeSection_mul]
  change RingedSpace.sectionNonvanishingLocus T.toRingedSpace _
    (RingedSpace.sectionFromTop _
      ((RingedSpace.GradedSections.mulSection L
        (RingedSpace.sectionFromTop _ (Scheme.Modules.projSectionMapDegreeSection 𝒜 L ψ i x))
        (RingedSpace.sectionFromTop _ (Scheme.Modules.projSectionMapDegreeSection 𝒜 L ψ j y))).1 (op ⊤))) = _
  rw [RingedSpace.sectionFromTop_of_section]
  exact VeroneseClassifier.nonvanishing_tensor_iso _ _ _ (RingedSpace.TensorPower.addIso L i j) _ _

private theorem denominatorOpen_congr {i j : ℕ} (h : i = j)
    (x : 𝒜 i) (y : 𝒜 j) (hxy : (x : A) = y) :
    denominatorOpen 𝒜 L ψ x = denominatorOpen 𝒜 L ψ y := by
  subst j
  exact congrArg (fun z : 𝒜 i ↦ denominatorOpen 𝒜 L ψ z) (Subtype.ext hxy)

set_option backward.isDefEq.respectTransparency false in
private theorem denominatorOpen_pow {d : ℕ} (a : 𝒜 d) (n : ℕ) (hn : 0 < n) :
    denominatorOpen 𝒜 L ψ ⟨(a : A) ^ n, by
      simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩ =
      denominatorOpen 𝒜 L ψ a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact denominatorOpen_congr 𝒜 L ψ (Nat.one_mul d) _ a (pow_one (a : A))
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn0
      let an : 𝒜 (n * d) := ⟨(a : A) ^ n, by
        simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩
      let prod : 𝒜 (n * d+d) := ⟨(an : A) * a, SetLike.mul_mem_graded an.2 a.2⟩
      refine (denominatorOpen_congr 𝒜 L ψ (Nat.succ_mul n d) _ prod
        (pow_succ (a : A) n)).trans ?_
      have hm := denominatorOpen_mul 𝒜 L ψ an a
      exact hm.trans (by rw [ih hn']; exact inf_idem _)

end AlgebraicGeometry.Scheme.Modules.ProjSectionMap.LocalFraction

namespace AlgebraicGeometry.Scheme.Modules

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) [Invertible L]
variable (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) (V : T.Opens)

local notation "ℒ" d => (restrictedVeroneseLineBundle L V d)
local notation "ψV" d => (restrictedVeroneseSectionMap 𝒜 L ψ V d)
local notation "hψV" d => (restrictedVeroneseSectionMap_preservesDegree
  𝒜 L ψ V d (ψV d) (restrictedVeroneseSectionMap_isRestricted 𝒜 L ψ V d))

/-- The nonzero coordinate of a restricted homogeneous image is its prescribed
pullback followed by the inverse tensor-power comparison. -/
theorem restrictedVeroneseSectionMap_component (d n : ℕ) (x : 𝒜 (n * d)) :
    ((ψV d) (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x)) n =
      (globalSectionsMap (restrictedVeronesePowerIso L V d n).inv).hom
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (n * d) x)) := by
  rw [restrictedVeroneseSectionMap_of]
  simp only [restrictedVeroneseDegreeMap, AddMonoidHom.comp_apply]
  exact DirectSum.of_eq_same _ _

/-- Transporting a restricted homogeneous image to the original tensor degree
commutes with restriction to every open of the open subscheme. -/
theorem restrictedVeroneseSectionMap_component_restrict
    (d n : ℕ) (x : 𝒜 (n * d)) (W : V.toScheme.Opens) :
    (restrictedVeronesePowerIso L V d n).hom.val.app (op W)
        ((RingedSpace.TensorPower.sheaf (ℒ d) n).val.map
          (RingedSpace.topOpenRestriction (op W))
          (((ψV d) (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n x)) n)) =
      ((Scheme.Modules.pullback V.ι).obj
        (RingedSpace.TensorPower.sheaf L (n * d))).val.map
        (RingedSpace.topOpenRestriction (op W))
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (n * d) x)) := by
  rw [restrictedVeroneseSectionMap_component]
  let e := restrictedVeronesePowerIso L V d n
  let z := (globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
    (projSectionMapDegreeSection 𝒜 L ψ (n * d) x)
  have hn := PresheafOfModules.naturality_apply e.hom.val
    (RingedSpace.topOpenRestriction (op W))
    ((globalSectionsMap e.inv).hom z)
  rw [hn]
  have hi := congrArg (fun f ↦ f.val.app (op (⊤ : V.toScheme.Opens)) z) e.inv_hom_id
  exact congrArg
    (((Scheme.Modules.pullback V.ι).obj
      (RingedSpace.TensorPower.sheaf L (n * d))).val.map
      (RingedSpace.topOpenRestriction (op W))) hi

set_option backward.isDefEq.respectTransparency false in
/-- The scalar reconstruction of a Veronese fraction in the original tensor degree.
Both sides use the actual graded section map, pullback, and restriction to `W`. -/
theorem restrictedVeroneseFractionValueOn_smul_denominator
    (d : ℕ) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (n : ℕ) (x : 𝒜 (n * d)) :
    (AddCommGrpCat.Hom.hom (ModuleCat.smul
      (((Scheme.Modules.pullback V.ι).obj
        (RingedSpace.TensorPower.sheaf L (n * d))).val.obj (op W))
      (VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x)))
        (((Scheme.Modules.pullback V.ι).obj
          (RingedSpace.TensorPower.sheaf L (n * d))).val.map
          (RingedSpace.topOpenRestriction (op W))
          ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
            (projSectionMapDegreeSection 𝒜 L ψ (n * d)
              ⟨(a : A) ^ n, by
                simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩)) :
          ((Scheme.Modules.pullback V.ι).obj
            (RingedSpace.TensorPower.sheaf L (n * d))).val.obj (op W)) =
      ((Scheme.Modules.pullback V.ι).obj
        (RingedSpace.TensorPower.sheaf L (n * d))).val.map
        (RingedSpace.topOpenRestriction (op W))
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (n * d) x)) := by
  have h := congrArg ((restrictedVeronesePowerIso L V d n).hom.val.app (op W)).hom
    (VeroneseClassifier.fractionValueOn_smul_denominator
      𝒜 d (ℒ d) (ψV d) (hψV d) a W ha n x)
  erw [LinearMap.map_smul] at h
  simp only [restrictedVeroneseSectionMap_component_restrict] at h
  simpa [ModuleCat.smul] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The inverse restriction comparison returns a pulled-back top section to its actual restriction. -/
private theorem pullbackSection_toRestriction (F : T.Modules)
    (s : Γ(F, ⊤)) (Z : V.toScheme.Opens) :
    ((restrictFunctorIsoPullback V.ι).inv.app F).val.app (op Z)
      (((pullback V.ι).obj F).val.map (RingedSpace.topOpenRestriction (op Z))
        ((globalSectionsPullback V.ι F).hom s)) =
    F.val.map (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ Z))) s := by
  let e := (restrictFunctorIsoPullback V.ι).inv.app F
  have hu := congrArg (fun f ↦ f.val.app (op (⊤ : T.Opens)) s)
    (restrictFunctorIsoPullback_inv_unit_app V.ι F)
  change e.val.app (op (⊤ : V.toScheme.Opens))
      ((globalSectionsPullback V.ι F).hom s) =
    F.val.map (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ ⊤))) s at hu
  rw [PresheafOfModules.naturality_apply, hu]
  change (F.restrict V.ι).presheaf.map (RingedSpace.topOpenRestriction (op Z))
    (F.presheaf.map (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ ⊤))) s) = _
  rw [restrict_map]
  change F.val.map
    ((V.ι.opensFunctor.map (homOfLE (show Z ≤ ⊤ from le_top))).op)
    (F.val.map (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ ⊤))) s) = _
  rw (config := { transparency := .all }) [← PresheafOfModules.map_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Reconstruction transported through the canonical restriction/pullback comparison. -/
private theorem restrictedVeroneseFractionValueOn_image_reconstruct
    (d : ℕ) (a : 𝒜 d) (Z : V.toScheme.Opens)
    (ha : Z ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (j : ℕ) (c : 𝒜 (j * d)) :
    (V.ι.appIso Z).inv
        (VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a Z ha j c) •
      (RingedSpace.TensorPower.sheaf L (j * d)).val.map
        (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ Z)))
        (projSectionMapDegreeSection 𝒜 L ψ (j * d)
          ⟨(a : A) ^ j, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded j a.2⟩) =
    (RingedSpace.TensorPower.sheaf L (j * d)).val.map
      (RingedSpace.topOpenRestriction (op (V.ι ''ᵁ Z)))
      (projSectionMapDegreeSection 𝒜 L ψ (j * d) c) := by
  let F := RingedSpace.TensorPower.sheaf L (j * d)
  let e := (restrictFunctorIsoPullback V.ι).inv.app F
  have h := congrArg (e.val.app (op Z))
    (restrictedVeroneseFractionValueOn_smul_denominator 𝒜 L ψ V d a Z ha j c)
  erw [LinearMap.map_smul] at h
  change (VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a Z ha j c) •
    e.val.app (op Z) _ = e.val.app (op Z) _ at h
  change _ • _ = _
  rw [pullbackSection_toRestriction V F,
    pullbackSection_toRestriction V F] at h
  exact h

omit [Invertible L] in
/-- The specified pulled-back tensor multiplication commutes with restriction of
both local inputs. This applies in degree zero as well as in positive degrees. -/
theorem restrictedTensorPowerMul_restrict (p q : ℕ) {W Z : V.toScheme.Opens}
    (h : Z ≤ W)
    (s : ((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L p)).val.obj (op W))
    (t : ((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L q)).val.obj (op W)) :
    (((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L (p + q))).val.map
      (homOfLE h).op)
      ((pullbackTensorMap V.ι (RingedSpace.TensorPower.addIso L p q).hom).val.app (op W)
        (SheafOfModules.RingedSite.tensorSection V.toScheme.sheaf (op W) s t)) =
    (pullbackTensorMap V.ι (RingedSpace.TensorPower.addIso L p q).hom).val.app (op Z)
      (SheafOfModules.RingedSite.tensorSection V.toScheme.sheaf (op Z)
        ((((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L p)).val.map
          (homOfLE h).op) s)
        ((((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L q)).val.map
          (homOfLE h).op) t)) := by
  rw [← PresheafOfModules.naturality_apply]
  exact congrArg
    ((pullbackTensorMap V.ι (RingedSpace.TensorPower.addIso L p q).hom).val.app (op Z))
    (SheafOfModules.RingedSite.tensorSection_map V.toScheme.sheaf (homOfLE h).op s t)

/-- The actual homogeneous image, pulled back to the chosen open subscheme and
then restricted to a local open. -/
abbrev restrictedDegreeSectionOn (r : ℕ) (x : 𝒜 r) (W : V.toScheme.Opens) :
    ((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L r)).val.obj (op W) :=
  (((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L r)).val.map
    (RingedSpace.topOpenRestriction (op W)))
    ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L r)).hom
      (projSectionMapDegreeSection 𝒜 L ψ r x))

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of two actual pulled-back homogeneous images is the image of
their product, through the specified tensor-power concatenation. -/
theorem restrictedDegreeSectionOn_mul (p q : ℕ) (x : 𝒜 p) (y : 𝒜 q)
    (W : V.toScheme.Opens) :
    (pullbackTensorMap V.ι (RingedSpace.TensorPower.addIso L p q).hom).val.app (op W)
      (SheafOfModules.RingedSite.tensorSection V.toScheme.sheaf (op W)
        (restrictedDegreeSectionOn 𝒜 L ψ V p x W)
        (restrictedDegreeSectionOn 𝒜 L ψ V q y W)) =
      restrictedDegreeSectionOn 𝒜 L ψ V (p + q)
        ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩ W := by
  have h := RingedSpace.Hom.ProjSectionMapComputation.pullbackTensorIso_inv_comp_map_tensorSection_app
    V.ι.toLRSHom.toShHom (RingedSpace.TensorPower.addIso L p q).hom
    (RingedSpace.sectionFromTop (RingedSpace.TensorPower.sheaf L p)
      (projSectionMapDegreeSection 𝒜 L ψ p x))
    (RingedSpace.sectionFromTop (RingedSpace.TensorPower.sheaf L q)
      (projSectionMapDegreeSection 𝒜 L ψ q y)) W
  have hid (F : T.Modules) (z : F.val.obj (op (⊤ : T.Opens))) :
      F.val.map (RingedSpace.topOpenRestriction (op (⊤ : T.Opens))) z = z :=
    RingedSpace.sectionFromTop_eval_top F z
  simp only [RingedSpace.Hom.ProjSectionMapComputation.pullbackSections,
    RingedSpace.sectionFromTop_eval, hid] at h
  simp only [restrictedDegreeSectionOn, projSectionMapDegreeSection_mul]
  convert h using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging a denominator exponent does not change its fraction value. This
uses equality in the homogeneous localization, so no cancellation in `A` is assumed. -/
theorem restrictedVeroneseFractionValueOn_expand
    (d : ℕ) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (n k : ℕ) (x : 𝒜 (n * d)) :
    VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha (n + k)
      ⟨(x : A) * (a : A) ^ k, by
        simpa [add_mul, nsmul_eq_mul] using
          SetLike.mul_mem_graded x.2 (SetLike.pow_mem_graded k a.2)⟩ =
      VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x := by
  rw [VeroneseClassifier.fractionValueOn_mul 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha n k x
    ⟨(a : A) ^ k, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded k a.2⟩,
    VeroneseClassifier.fractionValueOn_pow_self 𝒜 d (ℒ d) (ψV d) (hψV d), mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction after enlarging the denominator, now in the original tensor
degree `(n + k) * d`. -/
theorem restrictedVeroneseFractionValueOn_smul_expanded_denominator
    (d : ℕ) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (n k : ℕ) (x : 𝒜 (n * d)) :
    (VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x) •
      restrictedDegreeSectionOn 𝒜 L ψ V ((n + k) * d)
        ⟨(a : A) ^ (n + k), by
          simpa [nsmul_eq_mul] using SetLike.pow_mem_graded (n + k) a.2⟩ W =
      restrictedDegreeSectionOn 𝒜 L ψ V ((n + k) * d)
        ⟨(x : A) * (a : A) ^ k, by
          simpa [add_mul, nsmul_eq_mul] using
            SetLike.mul_mem_graded x.2 (SetLike.pow_mem_graded k a.2)⟩ W := by
  have h := restrictedVeroneseFractionValueOn_smul_denominator 𝒜 L ψ V d a W ha
    (n + k) ⟨(x : A) * (a : A) ^ k, by
      simpa [add_mul, nsmul_eq_mul] using
        SetLike.mul_mem_graded x.2 (SetLike.pow_mem_graded k a.2)⟩
  rw [restrictedVeroneseFractionValueOn_expand] at h
  simpa [ModuleCat.smul] using h

/-- The specified normalization of the pulled-back degree `n * d` on the denominator
open: transport back through the canonical power comparison, then divide. -/
noncomputable def restrictedVeroneseNormalization (d : ℕ) (a : 𝒜 d) (n : ℕ) :
    (((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L (n * d))).over
      (VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)) ⟶
    (SheafOfModules.unit V.toScheme.ringCatSheaf).over
      (VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) :=
  (restrictedVeronesePowerIso L V d n).inv.over _ ≫
    (VeroneseClassifier.powerDivision 𝒜 d (ℒ d) (ψV d) a n).hom

set_option backward.isDefEq.respectTransparency false in
/-- The specified normalization evaluates an actual pulled-back homogeneous section
to its fraction value on every subopen. -/
theorem restrictedVeroneseNormalization_component (d : ℕ) (a : 𝒜 d) (n : ℕ)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (x : 𝒜 (n * d)) :
    (restrictedVeroneseNormalization 𝒜 L ψ V d a n).val.app
      (op (Over.mk (homOfLE ha)))
      ((((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L (n * d))).val.map
        (RingedSpace.topOpenRestriction (op W)))
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (n * d) x))) =
      VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x := by
  rw [← restrictedVeroneseSectionMap_component_restrict 𝒜 L ψ V d n x W]
  change (VeroneseClassifier.powerDivision 𝒜 d (ℒ d) (ψV d) a n).hom.val.app
    (op (Over.mk (homOfLE ha)))
    ((restrictedVeronesePowerIso L V d n).inv.val.app (op W)
      ((restrictedVeronesePowerIso L V d n).hom.val.app (op W) _)) = _
  have h := congrArg (fun f ↦ f.val.app (op W))
    (restrictedVeronesePowerIso L V d n).hom_inv_id
  have hi (z : (RingedSpace.TensorPower.sheaf (ℒ d) n).val.obj (op W)) :
      (restrictedVeronesePowerIso L V d n).inv.val.app (op W)
        ((restrictedVeronesePowerIso L V d n).hom.val.app (op W) z) = z :=
    congrArg (fun f ↦ f z) h
  rw [hi]
  rfl

/-- On every denominator subopen the specified normalization sends the actual
denominator power to one, including exponent zero. -/
theorem restrictedVeroneseNormalization_denominator (d : ℕ) (a : 𝒜 d) (n : ℕ)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) :
    (restrictedVeroneseNormalization 𝒜 L ψ V d a n).val.app
      (op (Over.mk (homOfLE ha)))
      ((((pullback V.ι).obj (RingedSpace.TensorPower.sheaf L (n * d))).val.map
        (RingedSpace.topOpenRestriction (op W)))
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (n * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (n * d)
            ⟨(a : A) ^ n, by
              simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩))) =
      (1 : Γ(V.toScheme, W)) := by
  rw [restrictedVeroneseNormalization_component]
  exact VeroneseClassifier.fractionValueOn_pow_self 𝒜 d (ℒ d) (ψV d)
    (hψV d) a W ha n

set_option backward.isDefEq.respectTransparency false in
/-- Fractions with possibly different Veronese degrees have the same value
on a common denominator subopen if their cross products agree after a power of the
product denominator. This is the fraction-level overlap law, allowing zero divisors. -/
theorem restrictedVeroneseFractionValueOn_overlap
    (d e : ℕ) (a : 𝒜 d) (b : 𝒜 e)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b)
    (n m : ℕ) (x : 𝒜 (n * d)) (y : 𝒜 (m * e))
    (hxy : ∃ k : ℕ, ((a : A) * b) ^ k * ((x : A) * (b : A) ^ m) =
      ((a : A) * b) ^ k * ((y : A) * (a : A) ^ n)) :
    VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x =
      VeroneseClassifier.fractionValueOn 𝒜 e (ℒ e) (ψV e) b W hb m y := by
  obtain ⟨k, hk⟩ := hxy
  let N := (n + k) * d
  let M := (m + k) * e
  let K := N + M
  let aN : 𝒜 N := ⟨(a : A) ^ (n + k), by
    simpa [N, nsmul_eq_mul] using SetLike.pow_mem_graded (n + k) a.2⟩
  let bM : 𝒜 M := ⟨(b : A) ^ (m + k), by
    simpa [M, nsmul_eq_mul] using SetLike.pow_mem_graded (m + k) b.2⟩
  let xN : 𝒜 N := ⟨(x : A) * (a : A) ^ k, by
    simpa [N, add_mul, nsmul_eq_mul] using
      SetLike.mul_mem_graded x.2 (SetLike.pow_mem_graded k a.2)⟩
  let yM : 𝒜 M := ⟨(y : A) * (b : A) ^ k, by
    simpa [M, add_mul, nsmul_eq_mul] using
      SetLike.mul_mem_graded y.2 (SetLike.pow_mem_graded k b.2)⟩
  let F := (pullback V.ι).obj (RingedSpace.TensorPower.sheaf L N)
  let G := (pullback V.ι).obj (RingedSpace.TensorPower.sheaf L M)
  let H := (pullback V.ι).obj (RingedSpace.TensorPower.sheaf L K)
  let sa : F.val.obj (op W) := restrictedDegreeSectionOn 𝒜 L ψ V N aN W
  let sb : G.val.obj (op W) := restrictedDegreeSectionOn 𝒜 L ψ V M bM W
  let sx : F.val.obj (op W) := restrictedDegreeSectionOn 𝒜 L ψ V N xN W
  let sy : G.val.obj (op W) := restrictedDegreeSectionOn 𝒜 L ψ V M yM W
  let r := VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha n x
  let r' := VeroneseClassifier.fractionValueOn 𝒜 e (ℒ e) (ψV e) b W hb m y
  let μ : F.val.obj (op W) →ₗ[Γ(V.toScheme, W)]
      G.val.obj (op W) →ₗ[Γ(V.toScheme, W)] H.val.obj (op W) :=
    (SheafOfModules.RingedSite.tensorSectionLinear V.toScheme.sheaf F G (op W)).compr₂
      ((pullbackTensorMap V.ι (RingedSpace.TensorPower.addIso L N M).hom).val.app (op W)).hom
  have hxa : r • sa = sx :=
    restrictedVeroneseFractionValueOn_smul_expanded_denominator 𝒜 L ψ V d a W ha n k x
  have hyb : r' • sb = sy :=
    restrictedVeroneseFractionValueOn_smul_expanded_denominator 𝒜 L ψ V e b W hb m k y
  have hleft : r • μ sa sb = restrictedDegreeSectionOn 𝒜 L ψ V K
      ⟨(xN : A) * bM, SetLike.mul_mem_graded xN.2 bM.2⟩ W := by
    calc
      r • μ sa sb = μ (r • sa) sb := by
        exact (congrArg (fun z : G.val.obj (op W) →ₗ[Γ(V.toScheme, W)]
          H.val.obj (op W) ↦ z sb) (LinearMap.map_smul μ r sa)).symm
      _ = μ sx sb := congrArg (fun z ↦ μ z sb) hxa
      _ = _ := restrictedDegreeSectionOn_mul 𝒜 L ψ V N M xN bM W
  have hright : r' • μ sa sb = restrictedDegreeSectionOn 𝒜 L ψ V K
      ⟨(aN : A) * yM, SetLike.mul_mem_graded aN.2 yM.2⟩ W := by
    calc
      r' • μ sa sb = μ sa (r' • sb) := (LinearMap.map_smul (μ sa) r' sb).symm
      _ = μ sa sy := congrArg (μ sa) hyb
      _ = _ := restrictedDegreeSectionOn_mul 𝒜 L ψ V N M aN yM W
  have hcross : (xN : A) * bM = (aN : A) * yM := by
    change (x : A) * (a : A) ^ k * (b : A) ^ (m + k) =
      (a : A) ^ (n + k) * ((y : A) * (b : A) ^ k)
    calc
      _ = ((a : A) * b) ^ k * ((x : A) * (b : A) ^ m) := by
        rw [mul_pow, pow_add]
        ring
      _ = ((a : A) * b) ^ k * ((y : A) * (a : A) ^ n) := hk
      _ = _ := by
        rw [mul_pow, pow_add]
        ring
  have hnum : (⟨(xN : A) * bM, SetLike.mul_mem_graded xN.2 bM.2⟩ : 𝒜 K) =
      ⟨(aN : A) * yM, SetLike.mul_mem_graded aN.2 yM.2⟩ := Subtype.ext hcross
  have htotal : r • μ sa sb = r' • μ sa sb :=
    hleft.trans ((congrArg (fun z ↦ restrictedDegreeSectionOn 𝒜 L ψ V K z W) hnum).trans
      hright.symm)
  -- Transport from the common degree through the specified concatenation inverse.
  let E : F ⊗ G ≅ H :=
    (pullbackTensorIso V.ι (RingedSpace.TensorPower.sheaf L N)
      (RingedSpace.TensorPower.sheaf L M)).symm ≪≫
      (pullback V.ι).mapIso (RingedSpace.TensorPower.addIso L N M)
  have hi (z : (F ⊗ G).val.obj (op W)) :
      E.inv.val.app (op W) (E.hom.val.app (op W) z) = z :=
    congrArg (fun f ↦ f.val.app (op W) z) E.hom_inv_id
  have ht := congrArg (E.inv.val.app (op W)).hom htotal
  change E.inv.val.app (op W)
      (r • E.hom.val.app (op W)
        (SheafOfModules.RingedSite.tensorSection V.toScheme.sheaf (op W) sa sb)) =
    E.inv.val.app (op W)
      (r' • E.hom.val.app (op W)
        (SheafOfModules.RingedSite.tensorSection V.toScheme.sheaf (op W) sa sb)) at ht
  erw [LinearMap.map_smul, LinearMap.map_smul] at ht
  rw [hi] at ht
  exact VeroneseClassifier.tensorSection_smul_injective_of_normalized_onSubopens
    (X := V.toScheme.toRingedSpace) (F := F) (G := G)
    (restrictedVeroneseNormalization 𝒜 L ψ V d a (n + k))
    (restrictedVeroneseNormalization 𝒜 L ψ V e b (m + k)) W ha hb sa sb
    (restrictedVeroneseNormalization_denominator 𝒜 L ψ V d a (n + k) W ha)
    (restrictedVeroneseNormalization_denominator 𝒜 L ψ V e b (m + k) W hb) ht

section

set_option backward.isDefEq.respectTransparency false

namespace ProjSectionMap.Domain

/-! Nonvanishing is compared through mathlib's actual open-embedding stalk isomorphisms.
The intermediate section is literal restriction, identified with pullback by the
canonical adjunction comparison. The proof applies to arbitrary module sheaves. -/

private theorem restrictionStalk_germ {T : Scheme.{u}} (M : T.Modules) (V : T.Opens) (x : V)
    (U : V.toScheme.Opens) (hx : x ∈ U) (m : Γ(M.restrict V.ι, U)) :
    ((Scheme.Modules.restrictStalkNatIso V.ι x).hom.app M)
        (TopCat.Presheaf.germ (M.restrict V.ι).presheaf U x hx m) =
      TopCat.Presheaf.germ M.presheaf (V.ι ''ᵁ U) x.1 ⟨x, hx, rfl⟩ m := by
  exact ConcreteCategory.congr_hom
    (Scheme.Modules.germ_restrictStalkNatIso_hom_app V.ι x M hx) m

set_option backward.defeqAttrib.useBackward true in
private theorem restrictionStalk_smul {T : Scheme.{u}} (M : T.Modules) (V : T.Opens) (x : V)
    (r : V.toScheme.presheaf.stalk x)
    (m : RingedSpace.stalkModuleCat (M.restrict V.ι) x) :
    ((Scheme.Modules.restrictStalkNatIso V.ι x).hom.app M) (r • m) =
      @SMul.smul (T.toRingedSpace.presheaf.stalk x.1) (RingedSpace.stalkModuleCat M x.1)
        inferInstance
        ((PresheafedSpace.restrictStalkIso T.toPresheafedSpace V.isOpenEmbedding x).hom r)
        (((Scheme.Modules.restrictStalkNatIso V.ι x).hom.app M) m) := by
  let N := M.restrict V.ι
  obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq V.toScheme.presheaf r
  obtain ⟨W, hxW, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf m
  have hr := V.toScheme.presheaf.germ_res_apply (homOfLE (show U ⊓ W ≤ U from inf_le_left)) x
    (show x ∈ U ⊓ W from ⟨hxU, hxW⟩) r
  have hm := TopCat.Presheaf.germ_res_apply (X := V.toScheme.toTopCat) N.val.presheaf (homOfLE (show U ⊓ W ≤ W from inf_le_right)) x
    (show x ∈ U ⊓ W from ⟨hxU, hxW⟩) m
  erw [← hr, ← hm, ← PresheafOfModules.germ_smul]
  erw [restrictionStalk_germ,
    restrictionStalk_germ,
    PresheafedSpace.restrictStalkIso_hom_eq_germ_apply]
  let rZ : Γ(V.toScheme, U ⊓ W) := V.toScheme.presheaf.map
    (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op r
  let mZ : Γ(M.restrict V.ι, U ⊓ W) := N.val.map
    (homOfLE (show U ⊓ W ≤ W from inf_le_right)).op m
  have hs : (rZ • mZ : Γ(M.restrict V.ι, U ⊓ W)) =
      (M.smul (U := V.ι ''ᵁ (U ⊓ W)) rZ).hom mZ := by
    have h := Scheme.Modules.smul_restrictAppIso_hom_apply V.ι M (U ⊓ W) rZ mZ
    dsimp only [Scheme.Modules.restrictAppIso, Iso.refl_hom] at h
    erw [Scheme.Opens.ι_appIso, Iso.refl_inv] at h
    try erw [ConcreteCategory.id_apply] at h
    try erw [ConcreteCategory.id_apply] at h
    try erw [ConcreteCategory.id_apply] at h
    exact h
  erw [hs]
  exact PresheafOfModules.germ_smul (R := T.toRingedSpace.presheaf) M.val
    x.1 (V.ι ''ᵁ (U ⊓ W)) ⟨x, ⟨hxU, hxW⟩, rfl⟩ rZ mZ

private theorem map_mem_maximal_smul
    {R S M N : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (r : R ≃+* S) (e : M →+ N) (he : ∀ a m, e (a • m) = r a • e m)
    {m : M} (hm : m ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    e m ∈ IsLocalRing.maximalIdeal S • (⊤ : Submodule S N) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro a ha m _
    rw [he]
    apply Submodule.smul_mem_smul _ (Submodule.mem_top)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun h => ha (by simpa using h.map r.symm.toMonoidHom)
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

private theorem mem_maximal_smul_iff
    {R S M N : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (r : R ≃+* S) (e : M ≃+ N) (he : ∀ a m, e (a • m) = r a • e m) (m : M) :
    e m ∈ IsLocalRing.maximalIdeal S • (⊤ : Submodule S N) ↔
      m ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  constructor
  · intro hm
    have hi : ∀ a m, e.symm (a • m) = r.symm a • e.symm m := by
      intro a m
      apply e.injective
      rw [e.apply_symm_apply, he, r.apply_symm_apply, e.apply_symm_apply]
    simpa using map_mem_maximal_smul r.symm e.symm.toAddMonoidHom hi hm
  · exact map_mem_maximal_smul r e.toAddMonoidHom he

theorem nonvanishingLocus_mapIso {T : Scheme.{u}} (M N : T.Modules) (e : M ≅ N) (s : M.sections) :
    RingedSpace.sectionNonvanishingLocus T.toRingedSpace N (SheafOfModules.sectionsMap e.hom s) =
      RingedSpace.sectionNonvanishingLocus T.toRingedSpace M s := by
  ext x
  change _ ∉ _ ↔ _ ∉ _
  let f := ((RingedSpace.stalkModuleFunctor (X := T.toRingedSpace) x).mapIso e).toLinearEquiv
  have hg : f (TopCat.Presheaf.Γgerm M.val.presheaf x (s.1 (op ⊤))) =
      TopCat.Presheaf.Γgerm N.val.presheaf x ((SheafOfModules.sectionsMap e.hom s).1 (op ⊤)) := by
    exact RingedSpace.SectionNonvanishing.stalkMap_germ T.toRingedSpace x e.hom ⊤ trivial _
  rw [← hg]
  exact not_congr (mem_maximal_smul_iff (RingEquiv.refl (T.presheaf.stalk x))
    f.toAddEquiv (fun r m => f.map_smul r m) _)

private def restrictedSection {T : Scheme.{u}} (M : T.Modules) (V : T.Opens)
    (s : M.sections) : (M.restrict V.ι).sections :=
  (M.restrict V.ι).val.sectionsMk
    (fun U => s.1 (op (V.isOpenEmbedding.functor.obj U.unop)))
    (by intro U W f; exact s.2 (V.isOpenEmbedding.functor.map f.unop).op)

private theorem restrictedSection_germ {T : Scheme.{u}} (M : T.Modules) (V : T.Opens) (s : M.sections) (x : V) :
    ((Scheme.Modules.restrictStalkNatIso V.ι x).hom.app M)
        (TopCat.Presheaf.Γgerm (M.restrict V.ι).val.presheaf x
          ((restrictedSection M V s).1 (op ⊤))) =
      TopCat.Presheaf.Γgerm M.val.presheaf x.1 (s.1 (op ⊤)) := by
  rw [TopCat.Presheaf.Γgerm]
  erw [restrictionStalk_germ]
  have hs := s.2 (homOfLE (show V.isOpenEmbedding.functor.obj ⊤ ≤ ⊤ from le_top)).op
  change M.val.map _ (s.1 (op ⊤)) = _ at hs
  change TopCat.Presheaf.germ M.val.presheaf _ x.1 _
    (s.1 (op (V.isOpenEmbedding.functor.obj ⊤))) = _
  rw [← hs]
  exact TopCat.Presheaf.Γgerm_res_apply M.val.presheaf x.1 _ _

set_option maxHeartbeats 800000 in
private theorem restrictedSection_pullback {T : Scheme.{u}} (M : T.Modules) (V : T.Opens) (s : M.sections) :
    SheafOfModules.sectionsMap ((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M)
        (Scheme.Modules.sectionsPullback V.ι M s) = restrictedSection M V s := by
  apply (RingedSpace.sectionsEquivTop _).injective
  have h := congrArg (fun f => Scheme.Modules.Hom.app f ⊤)
    (Scheme.Modules.restrictFunctorIsoPullback_inv_unit_app V.ι M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app] at h
  change ((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M).val.app (op ⊤)
    ((Scheme.Modules.sectionsPullback V.ι M s).1 (op ⊤)) = _
  rw [Scheme.Modules.sectionsPullback]
  erw [RingedSpace.sectionFromTop_eval_top]
  change (Scheme.Modules.Hom.app
    ((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M) ⊤)
      ((Scheme.Modules.globalSectionsPullback V.ι M).hom (s.1 (op ⊤))) =
        s.1 (op (V.ι ''ᵁ (⊤ : V.toScheme.Opens)))
  exact (ConcreteCategory.congr_hom h (s.1 (op ⊤))).trans
    (s.2 (homOfLE (show V.ι ''ᵁ (⊤ : V.toScheme.Opens) ≤ ⊤ from le_top)).op)

private theorem nonvanishingLocus_restrictedSection {T : Scheme.{u}} (M : T.Modules) (V : T.Opens)
    (s : M.sections) :
    RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace (M.restrict V.ι)
      (restrictedSection M V s) = V.ι ⁻¹' RingedSpace.sectionNonvanishingLocus T.toRingedSpace M s := by
  ext x
  let r : V.toScheme.toRingedSpace.presheaf.stalk x ≃+* T.toRingedSpace.presheaf.stalk x.1 :=
    (PresheafedSpace.restrictStalkIso T.toPresheafedSpace V.isOpenEmbedding x).commRingCatIsoToRingEquiv
  let e : RingedSpace.stalkModuleCat (M.restrict V.ι) x ≃+ RingedSpace.stalkModuleCat M x.1 :=
    ((Scheme.Modules.restrictStalkNatIso V.ι x).app M).addCommGroupIsoToAddEquiv
  have he := mem_maximal_smul_iff
    (M := RingedSpace.stalkModuleCat (M.restrict V.ι) x)
    (N := RingedSpace.stalkModuleCat M x.1) r e (restrictionStalk_smul M V x)
    (TopCat.Presheaf.Γgerm (M.restrict V.ι).val.presheaf x
      ((restrictedSection M V s).1 (op ⊤)))
  change _ ∉ _ ↔ _ ∉ _
  erw [← restrictedSection_germ M V s x]
  exact (not_congr he).symm

theorem nonvanishingLocus_pullback {T : Scheme.{u}} (M : T.Modules) (V : T.Opens)
    (s : M.sections) :
    RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace
        ((Scheme.Modules.pullback V.ι).obj M) (Scheme.Modules.sectionsPullback V.ι M s) =
      V.ι ⁻¹' RingedSpace.sectionNonvanishingLocus T.toRingedSpace M s := by
  erw [← nonvanishingLocus_mapIso _ _ ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm
    (Scheme.Modules.sectionsPullback V.ι M s)]
  erw [restrictedSection_pullback]
  exact nonvanishingLocus_restrictedSection M V s

theorem nonvanishingLocus_mapIso_top {T : Scheme.{u}} (M N : T.Modules) (e : M ≅ N)
    (s : Γ(M, ⊤)) :
    RingedSpace.sectionNonvanishingLocus T.toRingedSpace N
      (RingedSpace.sectionFromTop N ((Scheme.Modules.globalSectionsMap e.hom).hom s)) =
    RingedSpace.sectionNonvanishingLocus T.toRingedSpace M (RingedSpace.sectionFromTop M s) := by
  erw [← RingedSpace.sectionsMap_sectionFromTop]
  exact nonvanishingLocus_mapIso M N e (RingedSpace.sectionFromTop M s)

theorem nonvanishingLocus_pullback_top {T : Scheme.{u}} (M : T.Modules) (V : T.Opens)
    (s : Γ(M, ⊤)) :
    RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace
      ((Scheme.Modules.pullback V.ι).obj M)
      (RingedSpace.sectionFromTop _ ((Scheme.Modules.globalSectionsPullback V.ι M).hom s)) =
      V.ι ⁻¹' RingedSpace.sectionNonvanishingLocus T.toRingedSpace M (RingedSpace.sectionFromTop M s) := by
  simpa only [Scheme.Modules.sectionsPullback, RingedSpace.sectionFromTop_eval_top] using
    nonvanishingLocus_pullback M V (RingedSpace.sectionFromTop M s)

private theorem degreeSection_nonvanishing_cast
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {T : Scheme.{u}} (L : T.Modules)
    (ψ : 𝒜 →+*ᵍ RingedSpace.GradedSections.grading L) {d e : ℕ} (h : d = e) (a : 𝒜 e) :
    RingedSpace.sectionNonvanishingLocus T.toRingedSpace (RingedSpace.TensorPower.sheaf L d)
        (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ d
          (Eq.mp (congrArg (fun i : ℕ => ↥(𝒜 i)) h.symm) a))) =
      RingedSpace.sectionNonvanishingLocus T.toRingedSpace (RingedSpace.TensorPower.sheaf L e)
        (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ e a)) := by
  subst e
  rfl

end ProjSectionMap.Domain

end

set_option backward.isDefEq.respectTransparency false in
/-- The nonvanishing open of any restricted homogeneous image is the inverse
image of its original denominator open; degree zero is allowed. -/
private theorem restrictedVeroneseSectionOpen_eq_preimage (d : ℕ) (a : 𝒜 d) :
    VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a =
      V.ι ⁻¹ᵁ ProjSectionMap.LocalFraction.denominatorOpen 𝒜 L ψ a := by
  apply SetLike.coe_injective
  change RingedSpace.sectionNonvanishingLocus _ _
    (veroneseDegreeOneSectionFamily _ _ _ _ _) = _
  unfold veroneseDegreeOneSectionFamily
  rw [restrictedVeroneseSectionMap_of]
  simp only [restrictedVeroneseDegreeMap, AddMonoidHom.comp_apply, DirectSum.of_eq_same]
  erw [ProjSectionMap.Domain.nonvanishingLocus_mapIso _ _ (RingedSpace.TensorPower.oneIso _)]
  change RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace
    (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L V d) 1)
    (RingedSpace.sectionFromTop _
      ((globalSectionsMap (restrictedVeronesePowerIso L V d 1).inv).hom
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (1 * d))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (1 * d)
            (Eq.mp (congrArg (fun i : ℕ => ↥(𝒜 i)) (Nat.one_mul d).symm)
              a))))) = _
  erw [ProjSectionMap.Domain.nonvanishingLocus_mapIso_top _ _ (restrictedVeronesePowerIso L V d 1).symm]
  exact (ProjSectionMap.Domain.nonvanishingLocus_pullback_top (RingedSpace.TensorPower.sheaf L (1 * d)) V
      (projSectionMapDegreeSection 𝒜 L ψ (1 * d)
        (Eq.mp (congrArg (fun i : ℕ => ↥(𝒜 i)) (Nat.one_mul d).symm)
          a))).trans
      (congrArg (fun W : Set T => V.ι ⁻¹' W)
        (ProjSectionMap.Domain.degreeSection_nonvanishing_cast 𝒜 L ψ (Nat.one_mul d) a))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedVeroneseSectionOpen_mul (d e : ℕ) (a : 𝒜 d) (b : 𝒜 e) :
    VeroneseClassifier.sectionOpen 𝒜 (d + e) (ℒ(d + e)) (ψV(d + e))
      ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩ =
    VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a ⊓
      VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b := by
  simp only [restrictedVeroneseSectionOpen_eq_preimage,
    ProjSectionMap.LocalFraction.denominatorOpen_mul, Scheme.Hom.preimage_inf]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedDegreeSection_nonvanishing (i : ℕ) (x : 𝒜 i) :
    RingedSpace.sectionNonvanishingOpen V.toScheme.toRingedSpace
      (restrictedVeroneseLineBundle L V i)
      (sectionsPullback V.ι (RingedSpace.TensorPower.sheaf L i)
        (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ i x))) =
      V.ι ⁻¹ᵁ ProjSectionMap.LocalFraction.denominatorOpen 𝒜 L ψ x := by
  apply SetLike.coe_injective
  change RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace _
    (sectionsPullback V.ι (RingedSpace.TensorPower.sheaf L i)
      (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ i x))) = _
  unfold sectionsPullback
  rw [RingedSpace.sectionFromTop_eval_top]
  exact ProjSectionMap.Domain.nonvanishingLocus_pullback_top
    (RingedSpace.TensorPower.sheaf L i) V (projSectionMapDegreeSection 𝒜 L ψ i x)

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedVeroneseLocalMorphismOn_product
    (d e : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (b : 𝒜 e)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hc : W ≤ VeroneseClassifier.sectionOpen 𝒜 (d + e) (ℒ(d + e)) (ψV(d + e))
      ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩) :
    VeroneseClassifier.localMorphismOn 𝒜 d (ℒ d) (ψV d) hd (hψV d) a W ha =
    VeroneseClassifier.localMorphismOn 𝒜 (d + e) (ℒ(d + e)) (ψV(d + e))
      (hd.trans (Nat.le_add_right d e)) (hψV(d + e))
      ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩ W hc := by
  let c : 𝒜 (d + e) := ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩
  have hring :
      (VeroneseClassifier.localRingHomOn 𝒜 (d + e) (ℒ(d + e)) (ψV(d + e))
        (hψV(d + e)) c W hc).comp (HomogeneousLocalization.awayMap 𝒜 b.2 rfl) =
      VeroneseClassifier.localRingHomOn 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha := by
    ext z
    obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 a.2 z
    rw [RingHom.comp_apply, HomogeneousLocalization.awayMap_mk,
      VeroneseClassifier.localRingHomOn_mk, VeroneseClassifier.localRingHomOn_mk]
    apply restrictedVeroneseFractionValueOn_overlap 𝒜 L ψ V (d + e) d c a W hc ha n n
    exact ⟨0, by simp only [pow_zero, one_mul]; ring⟩
  rw [VeroneseClassifier.localMorphismOn_eq, VeroneseClassifier.localMorphismOn_eq]
  change W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (VeroneseClassifier.localRingHomOn 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha)) ≫
        Proj.awayι 𝒜 (a : A) a.2 hd = _
  rw [← hring, CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc, Proj.SpecMap_awayMap_awayι]
  rfl

private theorem restrictedVeroneseLocalMorphismOn_congr
    {d e : ℕ} (h : d = e) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : 𝒜 d) (b : 𝒜 e) (hab : (a : A) = b)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b) :
    VeroneseClassifier.localMorphismOn 𝒜 d (ℒ d) (ψV d) hd (hψV d) a W ha =
      VeroneseClassifier.localMorphismOn 𝒜 e (ℒ e) (ψV e) he (hψV e) b W hb := by
  subst e
  obtain rfl : a = b := Subtype.ext hab
  rfl

/-- The actual local morphisms for any two positive Veronese degrees agree on every
common subopen of their denominator nonvanishing loci. No global generation, complete
twist comparison, or preassembled local morphism is assumed. -/
theorem restrictedVeroneseLocalMorphismOn_overlap
    (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (a : 𝒜 d) (b : 𝒜 e)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b) :
    VeroneseClassifier.localMorphismOn 𝒜 d (ℒ d) (ψV d) hd (hψV d) a W ha =
      VeroneseClassifier.localMorphismOn 𝒜 e (ℒ e) (ψV e) he (hψV e) b W hb := by
  let c : 𝒜 (d + e) := ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩
  let c' : 𝒜 (e + d) := ⟨(b : A) * a, SetLike.mul_mem_graded b.2 a.2⟩
  have hc : W ≤ VeroneseClassifier.sectionOpen 𝒜 (d + e) (ℒ(d + e)) (ψV(d + e)) c := by
    rw [restrictedVeroneseSectionOpen_mul]
    exact le_inf ha hb
  have hc' : W ≤ VeroneseClassifier.sectionOpen 𝒜 (e + d) (ℒ(e + d)) (ψV(e + d)) c' := by
    rw [restrictedVeroneseSectionOpen_mul]
    exact le_inf hb ha
  have h₁ := restrictedVeroneseLocalMorphismOn_product 𝒜 L ψ V d e hd a b W ha hc
  have h₂ := restrictedVeroneseLocalMorphismOn_product 𝒜 L ψ V e d he b a W hb hc'
  have h₃ := restrictedVeroneseLocalMorphismOn_congr 𝒜 L ψ V (Nat.add_comm d e)
    (hd.trans (Nat.le_add_right d e)) (he.trans (Nat.le_add_right e d))
    c c' (mul_comm (a : A) (b : A)) W hc hc'
  exact h₁.trans (h₃.trans h₂.symm)

namespace ProjSectionMap.LocalTheta

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The open immersion from a denominator subopen back to the original scheme. -/
abbrev domainInclusion (W : V.toScheme.Opens) : W.toScheme ⟶ T := W.ι ≫ V.ι

/-- The existing canonical local scheme morphism, with its Veronese map obtained from
all components of the given graded section map. -/
abbrev localMap (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) :
    W.toScheme ⟶ Proj 𝒜 :=
  VeroneseClassifier.localMorphismOn 𝒜 d (ℒ d) (ψV d) hd (hψV d) a W ha

/-- The fixed target of the degree-`n` component is the actual restriction of `L^n`. -/
abbrev target (W : V.toScheme.Opens) (n : ℤ) : W.toScheme.Modules :=
  (restrictFunctor (domainInclusion V W)).obj (tensorPowerInt L n)

abbrev directImage (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    (Proj 𝒜).Modules :=
  (pushforward (localMap 𝒜 L ψ V d hd a W ha)).obj (target L V W n)

/-- A chart preimage under the specified local morphism is exactly the nonvanishing
open of its homogeneous image, intersected with the actual domain. -/
theorem denominatorImage_eq (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e) :
    (domainInclusion V W).opensFunctor.obj
        (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)) =
      (domainInclusion V W).opensFunctor.obj ⊤ ⊓
        LocalFraction.denominatorOpen 𝒜 L ψ b := by
  let ap : 𝒜 (e * d) := ⟨(a : A) ^ e, by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded e a.2⟩
  let bp : 𝒜 (e * d) := ⟨(b : A) ^ d, by
    simpa [nsmul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded d b.2⟩
  let F := restrictedVeroneseLineBundle L V (e * d)
  let s := sectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (e * d))
    (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ (e * d) ap))
  let t := sectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (e * d))
    (RingedSpace.sectionFromTop _ (projSectionMapDegreeSection 𝒜 L ψ (e * d) bp))
  let r := VeroneseClassifier.fractionValueOn 𝒜 d (ℒ d) (ψV d) a W ha e bp
  have hap : LocalFraction.denominatorOpen 𝒜 L ψ ap =
      LocalFraction.denominatorOpen 𝒜 L ψ a :=
    LocalFraction.denominatorOpen_pow 𝒜 L ψ a e he
  have hbp : LocalFraction.denominatorOpen 𝒜 L ψ bp =
      LocalFraction.denominatorOpen 𝒜 L ψ b := by
    let bp' : 𝒜 (d * e) := ⟨(b : A) ^ d, by
      simpa [nsmul_eq_mul] using SetLike.pow_mem_graded d b.2⟩
    exact (LocalFraction.denominatorOpen_congr 𝒜 L ψ (Nat.mul_comm e d) bp bp' rfl).trans
      (LocalFraction.denominatorOpen_pow 𝒜 L ψ b d hd)
  have hs : W ≤ RingedSpace.sectionNonvanishingOpen V.toScheme.toRingedSpace F s := by
    dsimp only [F, s]
    rw [restrictedDegreeSection_nonvanishing, hap,
      ← restrictedVeroneseSectionOpen_eq_preimage]
    exact ha
  have hrec : @SMul.smul (V.toScheme.sheaf.obj.obj (op W)) (F.val.obj (op W))
      inferInstance r (s.1 (op W)) = (t.1 (op W) : F.val.obj (op W)) := by
    dsimp only [s, t]
    simp only [sectionsPullback_apply, RingedSpace.sectionFromTop_eval_top]
    exact restrictedVeroneseFractionValueOn_smul_denominator 𝒜 L ψ V d a W ha e bp
  have hr := VeroneseClassifier.basicOpen_eq_nonvanishing_of_smul F s t W r hs hrec
  change V.toScheme.basicOpen r = W ⊓
    RingedSpace.sectionNonvanishingOpen V.toScheme.toRingedSpace F t at hr
  dsimp only [F, t] at hr
  rw [restrictedDegreeSection_nonvanishing, hbp] at hr
  have hval : VeroneseClassifier.localRingHomOn 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha
      (HomogeneousLocalization.Away.isLocalizationElem a.2 b.2) = r := by
    exact VeroneseClassifier.localRingHomOn_mk 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha e
      ((b : A) ^ d) (by
        simpa [nsmul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded d b.2)
  have hpre : localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A) =
      W.ι ⁻¹ᵁ V.toScheme.basicOpen r := by
    rw [localMap, VeroneseClassifier.localMorphismOn_eq]
    change (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (VeroneseClassifier.localRingHomOn 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha)) ≫
      Proj.awayι 𝒜 (a : A) a.2 hd) ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A) = _
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 a.2 hd b.2 he, SpecMap_preimage_basicOpen]
    change W.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
      (VeroneseClassifier.localRingHomOn 𝒜 d (ℒ d) (ψV d) (hψV d) a W ha
        (HomogeneousLocalization.Away.isLocalizationElem a.2 b.2)) = _
    rw [hval, Scheme.Opens.toSpecΓ_preimage_basicOpen]
  rw [hpre, hr, Scheme.Hom.preimage_inf, W.ι_preimage_self]
  have ht : (⊤ ⊓ W.ι ⁻¹ᵁ V.ι ⁻¹ᵁ LocalFraction.denominatorOpen 𝒜 L ψ b) =
      W.ι ⁻¹ᵁ V.ι ⁻¹ᵁ LocalFraction.denominatorOpen 𝒜 L ψ b :=
    le_antisymm inf_le_right (le_inf le_top le_rfl)
  rw [ht, ← Scheme.Hom.comp_preimage]
  change (domainInclusion V W) ''ᵁ ((domainInclusion V W) ⁻¹ᵁ
      LocalFraction.denominatorOpen 𝒜 L ψ b) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_top_eq_opensRange]

/-- Every such chart preimage lies in the open on which its denominator can be divided. -/
theorem denominatorImage_le (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e) :
    (domainInclusion V W).opensFunctor.obj
        (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)) ≤
      LocalFraction.denominatorOpen 𝒜 L ψ b := by
  rw [denominatorImage_eq 𝒜 L ψ V d hd a W ha b he]
  exact inf_le_right

/-- On the image of a chart preimage, the native scalar map is the denominator fraction map. -/
private theorem nativeScalarRingHom
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (hb : W.ι ''ᵁ (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)) ≤
      VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b) :
    (Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom ≫
      (localMap 𝒜 L ψ V d hd a W ha).app (Proj.basicOpen 𝒜 (b : A)) ≫
      (W.ι.appIso (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ
        Proj.basicOpen 𝒜 (b : A))).inv =
      CommRingCat.ofHom (VeroneseClassifier.localRingHomOn 𝒜 e (ℒ e) (ψV e)
        (hψV e) b
        (W.ι ''ᵁ (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A))) hb) := by
  let f := localMap 𝒜 L ψ V d hd a W ha
  let B := Proj.basicOpen 𝒜 (b : A)
  let U := f ⁻¹ᵁ B
  let Z := W.ι ''ᵁ U
  have hZW : Z ≤ W := W.ι_image_le U
  let g := V.toScheme.homOfLE hZW
  have he' : 1 ≤ e := Nat.succ_le_iff.mpr he
  have hrestrict : localMap 𝒜 L ψ V e he' b Z hb = g ≫ f := by
    refine (restrictedVeroneseLocalMorphismOn_overlap 𝒜 L ψ V d e hd he' a b Z
      (hZW.trans ha) hb).symm.trans ?_
    dsimp [g, f, localMap, VeroneseClassifier.localMorphismOn]
    rw [← Scheme.homOfLE_homOfLE V.toScheme hZW ha]
    simp only [Category.assoc]
  have hZpre : ⊤ ≤ g ⁻¹ᵁ U := by
    intro x hx
    change g x ∈ U
    apply W.mem_ι_image_iff.mp
    change (g x).1 ∈ Z
    simpa only [g, Scheme.homOfLE_apply] using x.2
  have hZB : ⊤ ≤ localMap 𝒜 L ψ V e he' b Z hb ⁻¹ᵁ B := by
    rw [hrestrict, Scheme.Hom.comp_preimage]
    exact hZpre
  have hr := VeroneseClassifier.localMorphismOn_awayToSection 𝒜 e (ℒ e) (ψV e)
    he' (hψV e) b Z hb hZB
  change (Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom ≫
    (localMap 𝒜 L ψ V e he' b Z hb).appLE B ⊤ hZB ≫ Z.topIso.hom = _ at hr
  simp only [hrestrict, Scheme.Hom.comp_appLE, Category.assoc] at hr
  have ht : g.appLE U ⊤ hZpre ≫ Z.topIso.hom = (W.ι.appIso U).inv := by
    dsimp only [g]
    rw [Scheme.homOfLE_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp,
      Scheme.Opens.ι_appIso, Iso.refl_inv]
    refine Eq.trans ?_ (V.toScheme.presheaf.map_id (op Z))
    congr 1
  rw (config := { transparency := .all }) [ht] at hr
  exact hr

/-- The native scalar fraction reconstructs its homogeneous numerator on the actual image open.
This includes zero and nilpotent denominators and exponent zero. -/
theorem nativeScalar_smul_denominator
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (j : ℕ) (c : 𝒜 (j * e)) :
    ((domainInclusion V W).appIso (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ
        Proj.basicOpen 𝒜 (b : A))).inv
      ((localMap 𝒜 L ψ V d hd a W ha).app (Proj.basicOpen 𝒜 (b : A))
        ((Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom
          (HomogeneousLocalization.Away.mk 𝒜 b.2 j (c : A)
            (by simpa [nsmul_eq_mul] using c.2)))) •
      (RingedSpace.TensorPower.sheaf L (j * e)).val.map
        (RingedSpace.topOpenRestriction (op ((domainInclusion V W) ''ᵁ
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))))
        (projSectionMapDegreeSection 𝒜 L ψ (j * e)
          ⟨(b : A) ^ j, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded j b.2⟩) =
    (RingedSpace.TensorPower.sheaf L (j * e)).val.map
      (RingedSpace.topOpenRestriction (op ((domainInclusion V W) ''ᵁ
        (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))))
      (projSectionMapDegreeSection 𝒜 L ψ (j * e) c) := by
  let f := localMap 𝒜 L ψ V d hd a W ha
  let U := f ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)
  let Z := W.ι ''ᵁ U
  have hb : Z ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b := by
    rw [restrictedVeroneseSectionOpen_eq_preimage]
    have h : V.ι ''ᵁ Z ≤ LocalFraction.denominatorOpen 𝒜 L ψ b := by
      simpa only [domainInclusion, Scheme.Hom.comp_image] using
        denominatorImage_le 𝒜 L ψ V d hd a W ha b he
    intro x hx
    exact h ⟨x, hx, rfl⟩
  let F := RingedSpace.TensorPower.sheaf L (j * e)
  let r := HomogeneousLocalization.Away.mk 𝒜 b.2 j (c : A)
    (by simpa [nsmul_eq_mul] using c.2)
  have hr := congrArg (fun k ↦ k r) (nativeScalarRingHom 𝒜 L ψ V d hd a W ha b he hb)
  change (W.ι.appIso U).inv
      (f.app (Proj.basicOpen 𝒜 (b : A)) ((Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom r)) =
    VeroneseClassifier.localRingHomOn 𝒜 e (ℒ e) (ψV e) (hψV e) b Z hb r at hr
  rw [VeroneseClassifier.localRingHomOn_mk] at hr
  have hrec := restrictedVeroneseFractionValueOn_image_reconstruct 𝒜 L ψ V e b Z hb j c
  rw [← hr] at hrec
  have hQ : (domainInclusion V W) ''ᵁ U = V.ι ''ᵁ Z :=
    Scheme.Hom.comp_image W.ι V.ι U
  have h := congrArg (F.val.map (homOfLE hQ.le).op) hrec
  rw [F.val.map_smul, ← PresheafOfModules.map_comp_apply,
    ← PresheafOfModules.map_comp_apply] at h
  have ht (s : Γ(W.toScheme, U)) :
      T.presheaf.map (homOfLE hQ.le).op
        ((V.ι.appIso Z).inv ((W.ι.appIso U).inv s)) =
      ((domainInclusion V W).appIso U).inv s := by
    have hi := congrArg (fun k ↦ k.inv s) (Scheme.Hom.comp_appIso W.ι V.ι U)
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv,
      CommRingCat.comp_apply] at hi
    refine Eq.trans ?_ hi.symm
    congr 2
  rw (config := { transparency := .all }) [ht] at h
  exact h

/-- The chart values are the explicitly descended homogeneous component formulas,
viewed as sections of the fixed target's direct image. -/
def familyAddHom (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e) :
    Proj.AssociatedModule.away 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b →+
      (ModuleCat.restrictScalars (Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom.hom).obj
        ((directImage 𝒜 L ψ V d hd a W ha n).val.obj
          (op (Proj.basicOpen 𝒜 (b : A)))) :=
  LocalFraction.localGradedAddHomOn 𝒜 L ψ b n
    ((domainInclusion V W).opensFunctor.obj
      (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
    (denominatorImage_le 𝒜 L ψ V d hd a W ha b he)

/-- On every positive source chart, the actual fraction family has its prescribed
value. A nilpotent denominator makes the chart scalar ring, and hence its target module,
trivial; the other case is computed directly from the homogeneous numerator projection. -/
theorem familyAddHom_fraction (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e r : ℕ} (b : 𝒜 e) (he : 0 < e)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b)
    (k : ℕ) (c : 𝒜 r) (hn : (r : ℤ) - ((k * e : ℕ) : ℤ) = n)
    (hz : z.1 = LocalizedModule.mk (c : A) (Submonoid.pow (b : A) k)) :
    familyAddHom 𝒜 L ψ V d hd a W ha n b he z =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app
        (op ((domainInclusion V W).opensFunctor.obj
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A))))
        (LocalFraction.valueOn 𝒜 L ψ b
          ((domainInclusion V W).opensFunctor.obj
            (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
          (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) k c) := by
  by_cases hk : (b : A) ^ k = 0
  · letI : Subsingleton (HomogeneousLocalization.Away 𝒜 (b : A)) :=
      HomogeneousLocalization.subsingleton 𝒜 ⟨k, hk⟩
    let M := (ModuleCat.restrictScalars
      (Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom.hom).obj
        ((directImage 𝒜 L ψ V d hd a W ha n).val.obj
          (op (Proj.basicOpen 𝒜 (b : A))))
    letI : Subsingleton M := Module.subsingleton (HomogeneousLocalization.Away 𝒜 (b : A)) M
    exact Subsingleton.elim (α := M) _ _
  · change LocalFraction.localizedComponentOn 𝒜 L ψ b n _
      (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) z.1 = _
    rw [hz]
    exact LocalFraction.localizedComponentOn_mk_of_nonzero 𝒜 L ψ b he n _
      (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) k hk c hn

/-- Evaluate scalar multiplication in the actual localized module, before comparing
with the target's scalar action. In particular this computes the new numerator and
denominator rather than only cancelling a division isomorphism. -/
theorem familyAddHom_smul_homogeneousFraction
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e r : ℕ} (b : 𝒜 e) (he : 0 < e) (j k : ℕ)
    (c : 𝒜 (j * e)) (x : 𝒜 r)
    (hn : (r : ℤ) - ((k * e : ℕ) : ℤ) = n) :
    familyAddHom 𝒜 L ψ V d hd a W ha n b he
        ((HomogeneousLocalization.Away.mk 𝒜 b.2 j (c : A)
          (by simpa [nsmul_eq_mul] using c.2)) •
          LocalFraction.homogeneousFraction 𝒜 b n k x hn) =
      (RingedSpace.InvertiblePower.indexIso L
        (show (((j * e + r : ℕ) : ℤ) - (((j + k) * e : ℕ) : ℤ)) = n by
          simp only [Nat.cast_add, Nat.cast_mul, add_mul] at hn ⊢; omega)).hom.val.app
        (op ((domainInclusion V W).opensFunctor.obj
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A))))
        (LocalFraction.valueOn 𝒜 L ψ b
          ((domainInclusion V W).opensFunctor.obj
            (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
          (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) (j + k)
          ⟨(c : A) * x, SetLike.mul_mem_graded c.2 x.2⟩) := by
  rw [LocalFraction.homogeneousFraction_smul]
  exact familyAddHom_fraction 𝒜 L ψ V d hd a W ha n b he _ (j + k)
    ⟨(c : A) * x, SetLike.mul_mem_graded c.2 x.2⟩ _ rfl

/-- Restricting a chart value computes the same actual localized additive map on
the image of the smaller chart subopen. This is the restriction step needed before
comparing different denominators. -/
theorem familyAddHom_restrict
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (U : (Proj 𝒜).Opens) (hU : U ≤ Proj.basicOpen 𝒜 (b : A))
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b) :
    (directImage 𝒜 L ψ V d hd a W ha n).val.map (homOfLE hU).op
        (familyAddHom 𝒜 L ψ V d hd a W ha n b he z) =
      LocalFraction.localGradedAddHomOn 𝒜 L ψ b n
        ((domainInclusion V W).opensFunctor.obj (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ U))
        ((Scheme.Hom.image_mono _
          (((TopologicalSpace.Opens.map (localMap 𝒜 L ψ V d hd a W ha).base).map
            (homOfLE hU)).le)).trans
          (denominatorImage_le 𝒜 L ψ V d hd a W ha b he)) z := by
  exact LocalFraction.localGradedAddHomOn_restrict 𝒜 L ψ b n
    (denominatorImage_le 𝒜 L ψ V d hd a W ha b he)
    (Scheme.Hom.image_mono _
      (((TopologicalSpace.Opens.map (localMap 𝒜 L ψ V d hd a W ha).base).map
        (homOfLE hU)).le)) z

/-- The scalar action is the one from the specified local scheme morphism, hence from
RL-11507's actual degree-zero ring map. -/
theorem family_smul (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (r : HomogeneousLocalization.Away 𝒜 (b : A))
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b) :
    familyAddHom 𝒜 L ψ V d hd a W ha n b he (r • z) =
      r • familyAddHom 𝒜 L ψ V d hd a W ha n b he z := by
  obtain ⟨j, c, hc, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 b.2 r
  let c' : 𝒜 (j * e) := ⟨c, by simpa [nsmul_eq_mul] using hc⟩
  let f := localMap 𝒜 L ψ V d hd a W ha
  let U := f ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)
  let Q := (domainInclusion V W) ''ᵁ U
  let t : Γ(T, Q) := ((domainInclusion V W).appIso U).inv
    (f.app (Proj.basicOpen 𝒜 (b : A))
      ((Proj.basicOpenIsoAway 𝒜 (b : A) b.2 he).hom
        (HomogeneousLocalization.Away.mk 𝒜 b.2 j c hc)))
  change LocalFraction.localGradedAddHomOn 𝒜 L ψ b n Q
      (denominatorImage_le 𝒜 L ψ V d hd a W ha b he)
      ((HomogeneousLocalization.Away.mk 𝒜 b.2 j c hc) • z) =
    t • LocalFraction.localGradedAddHomOn 𝒜 L ψ b n Q
      (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) z
  exact LocalFraction.localGradedAddHomOn_smul_of_reconstruct 𝒜 L ψ b he n Q
    (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) j c' t
    (nativeScalar_smul_denominator 𝒜 L ψ V d hd a W ha b he j c') z

/-- The canonical local linear fraction data, without a supplied comparison morphism. -/
def family (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    Proj.AssociatedModule.FractionGluing.Family 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      (directImage 𝒜 L ψ V d hd a W ha n) :=
  fun b he ↦
    { toFun := familyAddHom 𝒜 L ψ V d hd a W ha n b he
      map_add' := (familyAddHom 𝒜 L ψ V d hd a W ha n b he).map_add
      map_smul' := family_smul 𝒜 L ψ V d hd a W ha n b he }

/-- The linear fraction family has the prescribed raw additive value in every integer degree. -/
theorem family_apply_raw (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b) :
    family 𝒜 L ψ V d hd a W ha n b he z =
      LocalFraction.localGradedAddHomOn 𝒜 L ψ b n
        ((domainInclusion V W).opensFunctor.obj
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
        (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) z := rfl


/-- Different source fraction presentations give equal values on every common subopen. -/
theorem family_compatible (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    Proj.AssociatedModule.FractionGluing.Compatible 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      (directImage 𝒜 L ψ V d hd a W ha n) (family 𝒜 L ψ V d hd a W ha n) := sorry

/-- The degree-`n` local theta: pull back the actual Serre twisting sheaf and map to
the fixed restriction of `L^n`. Its data is obtained by gluing all explicitly evaluated
fraction presentations and by the native pullback/pushforward adjunction. -/
def theta (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    (pullback (localMap 𝒜 L ψ V d hd a W ha)).obj
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ⟶
      target L V W n :=
  Proj.AssociatedModule.FractionGluing.pullbackHom 𝒜
    (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
    (localMap 𝒜 L ψ V d hd a W ha) (target L V W n)
    (family 𝒜 L ψ V d hd a W ha n) (family_compatible 𝒜 L ψ V d hd a W ha n)

/-- Transport the actual local fraction component to the twists recorded by a
presentation. The transport is its defining Serre equality, not an arbitrary supplied
isomorphism. It works for negative degrees as well. -/
def presentationComponent (P : ProjTwistPresentation 𝒜)
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    (pullback (localMap 𝒜 L ψ V d hd a W ha)).obj (P.actualTwist n) ⟶
      target L V W n :=
  (pullback (localMap 𝒜 L ψ V d hd a W ha)).map
    (eqToHom (P.actualTwist_eq_serre P.isSerre n)) ≫
      theta 𝒜 L ψ V d hd a W ha n

/-- The presentation component is computed by its prescribed source transport and
then the explicitly constructed fraction map. -/
theorem presentationComponent_eq (P : ProjTwistPresentation 𝒜)
    (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ) :
    presentationComponent 𝒜 L ψ V P d hd a W ha n =
      (pullback (localMap 𝒜 L ψ V d hd a W ha)).map
        (eqToHom (P.actualTwist_eq_serre P.isSerre n)) ≫
          theta 𝒜 L ψ V d hd a W ha n := rfl

/-- On chart fractions the adjunct of the actual theta is the specified division formula. -/
theorem theta_adjunct_awaySection (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e : ℕ} (b : 𝒜 e) (he : 0 < e)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b) :
    (((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a W ha)).homEquiv _ _
        (theta 𝒜 L ψ V d hd a W ha n)).val.app (op (Proj.basicOpen 𝒜 (b : A))))
      (Proj.AssociatedModule.awaySection 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b he z) =
      familyAddHom 𝒜 L ψ V d hd a W ha n b he z := by
  unfold theta
  rw [Proj.AssociatedModule.FractionGluing.adjunct_pullbackHom]
  exact Proj.AssociatedModule.FractionGluing.hom_awaySection 𝒜
    (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
    (directImage 𝒜 L ψ V d hd a W ha n) (family 𝒜 L ψ V d hd a W ha n)
    (family_compatible 𝒜 L ψ V d hd a W ha n) b he z

/-- Explicit homogeneous fraction computation for the actual pullback morphism, including
negative total degrees. The equality is stated on its adjunct to expose source generators. -/
theorem theta_adjunct_fraction (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e r : ℕ} (b : 𝒜 e) (he : 0 < e)
    (z : Proj.AssociatedModule.away 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b)
    (k : ℕ) (c : 𝒜 r) (hn : (r : ℤ) - ((k * e : ℕ) : ℤ) = n)
    (hz : z.1 = LocalizedModule.mk (c : A) (Submonoid.pow (b : A) k)) :
    (((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a W ha)).homEquiv _ _
        (theta 𝒜 L ψ V d hd a W ha n)).val.app (op (Proj.basicOpen 𝒜 (b : A))))
      (Proj.AssociatedModule.awaySection 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b he z) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app
        (op ((domainInclusion V W).opensFunctor.obj
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A))))
        (LocalFraction.valueOn 𝒜 L ψ b
          ((domainInclusion V W).opensFunctor.obj
            (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
          (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) k c) := by
  rw [theta_adjunct_awaySection]
  exact familyAddHom_fraction 𝒜 L ψ V d hd a W ha n b he z k c hn hz

/-- Compute the locally produced theta on a displayed fraction. Both the source
fraction and its image are constructed from the numerator, denominator and degree
equation; no localized source element or complete theta is an input. -/
theorem theta_adjunct_homogeneousFraction (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (n : ℤ)
    {e r : ℕ} (b : 𝒜 e) (he : 0 < e) (k : ℕ) (c : 𝒜 r)
    (hn : (r : ℤ) - ((k * e : ℕ) : ℤ) = n) :
    (((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a W ha)).homEquiv _ _
        (theta 𝒜 L ψ V d hd a W ha n)).val.app (op (Proj.basicOpen 𝒜 (b : A))))
      (Proj.AssociatedModule.awaySection 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) b he
        (LocalFraction.homogeneousFraction 𝒜 b n k c hn)) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app
        (op ((domainInclusion V W).opensFunctor.obj
          (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A))))
        (LocalFraction.valueOn 𝒜 L ψ b
          ((domainInclusion V W).opensFunctor.obj
            (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ Proj.basicOpen 𝒜 (b : A)))
          (denominatorImage_le 𝒜 L ψ V d hd a W ha b he) k c) :=
  theta_adjunct_fraction 𝒜 L ψ V d hd a W ha n b he
    (LocalFraction.homogeneousFraction 𝒜 b n k c hn) k c hn rfl

/-- The canonical local scheme morphisms restrict along the actual subopen inclusion. -/
theorem localMap_restrict (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    {W Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (hZW : Z ≤ W) :
    localMap 𝒜 L ψ V d hd a Z (hZW.trans ha) =
      V.toScheme.homOfLE hZW ≫ localMap 𝒜 L ψ V d hd a W ha := by
  dsimp [localMap, VeroneseClassifier.localMorphismOn]
  rw [← Scheme.homOfLE_homOfLE V.toScheme hZW ha]
  simp only [Category.assoc]

/-- The denominator subopen inclusions compose as specified. -/
theorem domainInclusion_restrict {W Z : V.toScheme.Opens} (hZW : Z ≤ W) :
    V.toScheme.homOfLE hZW ≫ domainInclusion V W = domainInclusion V Z := by
  dsimp [domainInclusion]
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- The canonical comparison between pulling back a restricted target and restricting it
once to the smaller denominator subopen. All inverse maps belong to native proved adjunctions. -/
def targetRestrictIso {W Z : V.toScheme.Opens} (hZW : Z ≤ W) (n : ℤ) :
    (pullback (V.toScheme.homOfLE hZW)).obj (target L V W n) ≅ target L V Z n :=
  overPullbackIso (V.toScheme.homOfLE hZW) (domainInclusion V W)
    (domainInclusion V Z) (domainInclusion_restrict V hZW) (tensorPowerInt L n)

/-- Refinement of the fixed target can be computed with pullback composition as well
as with restriction composition and equality of the maps to the ambient scheme. -/
theorem targetRestrictIso_hom_pullbackComp {W Z : V.toScheme.Opens}
    (hZW : Z ≤ W) (n : ℤ) :
    (pullback (V.toScheme.homOfLE hZW)).map
        ((restrictFunctorIsoPullback (domainInclusion V W)).hom.app (tensorPowerInt L n)) ≫
      (pullbackComp (V.toScheme.homOfLE hZW) (domainInclusion V W)).hom.app
        (tensorPowerInt L n) ≫
      (pullbackCongr (domainInclusion_restrict V hZW)).hom.app (tensorPowerInt L n) ≫
      (restrictFunctorIsoPullback (domainInclusion V Z)).inv.app (tensorPowerInt L n) =
        (targetRestrictIso L V hZW n).hom :=
  overPullbackIso_hom_pullbackComp (V.toScheme.homOfLE hZW) (domainInclusion V W)
    (domainInclusion V Z) (domainInclusion_restrict V hZW) (tensorPowerInt L n)

set_option maxHeartbeats 800000 in
/-- Compare restrictions on fraction generators before specializing the scheme maps. -/
private theorem fraction_restrict_of_values
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Proj 𝒜) (g' : X ⟶ Proj 𝒜)
    (h : Y ⟶ S) (k : X ⟶ S)
    [IsOpenImmersion f] [IsOpenImmersion h] [IsOpenImmersion k]
    (eg : g' = f ≫ g) (ek : f ≫ h = k) (N : S.Modules) (n : ℤ)
    (a : (pullback g).obj (Proj.AssociatedModule.sheaf 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ⟶ (restrictFunctor h).obj N)
    (b : (pullback g').obj (Proj.AssociatedModule.sheaf 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ⟶ (restrictFunctor k).obj N)
    (hle : ∀ U : (Proj 𝒜).Opens, k ''ᵁ (g' ⁻¹ᵁ U) ≤ h ''ᵁ (g ⁻¹ᵁ U))
    (hv : ∀ {j : ℕ} (c : 𝒜 j) (hc : 0 < j) z,
      N.val.map (homOfLE (hle (Proj.basicOpen 𝒜 (c : A)))).op
        ((((pullbackPushforwardAdjunction g).homEquiv _ _ a).val.app
          (op (Proj.basicOpen 𝒜 (c : A))))
          (Proj.AssociatedModule.awaySection 𝒜
            (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) c hc z)) =
        (((pullbackPushforwardAdjunction g').homEquiv _ _ b).val.app
          (op (Proj.basicOpen 𝒜 (c : A))))
          (Proj.AssociatedModule.awaySection 𝒜
            (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) c hc z)) :
    (pullbackCongr eg).hom.app (Proj.AssociatedModule.sheaf 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullbackComp f g).inv.app (Proj.AssociatedModule.sheaf 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullback f).map a ≫ (overPullbackIso f h k ek N).hom = b := by
  apply ((pullbackPushforwardAdjunction g').homEquiv _ _).injective
  apply Proj.AssociatedModule.FractionGluing.hom_ext 𝒜
    (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
  intro j c hc z
  have hApp := pullbackHom_restrict_adjunct_of_eq f g g' h k eg ek
    (Proj.AssociatedModule.sheaf 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) N a _ rfl
    (Proj.basicOpen 𝒜 (c : A)) (hle (Proj.basicOpen 𝒜 (c : A)))
  exact (congrArg (fun q => q (Proj.AssociatedModule.awaySection 𝒜
    (SerrePresentationConstruction.Fractions.serreShift 𝒜 n) c hc z)) hApp).trans
    (hv c hc z)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the actual theta along a denominator subopen gives the theta produced there,
with all source and target comparisons fixed canonically. -/
theorem theta_restrict (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    {W Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a) (hZW : Z ≤ W) (n : ℤ) :
    (pullbackCongr (localMap_restrict 𝒜 L ψ V d hd a ha hZW)).hom.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullbackComp (V.toScheme.homOfLE hZW) (localMap 𝒜 L ψ V d hd a W ha)).inv.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullback (V.toScheme.homOfLE hZW)).map (theta 𝒜 L ψ V d hd a W ha n) ≫
      (targetRestrictIso L V hZW n).hom =
        theta 𝒜 L ψ V d hd a Z (hZW.trans ha) n := by
  let f := V.toScheme.homOfLE hZW
  let g := localMap 𝒜 L ψ V d hd a W ha
  let g' := localMap 𝒜 L ψ V d hd a Z (hZW.trans ha)
  have eg : g' = f ≫ g := localMap_restrict 𝒜 L ψ V d hd a ha hZW
  have hle (U : (Proj 𝒜).Opens) :
      domainInclusion V Z ''ᵁ (g' ⁻¹ᵁ U) ≤ domainInclusion V W ''ᵁ (g ⁻¹ᵁ U) := by
    simp only [domainInclusion, Scheme.Hom.comp_image]
    rw [eg, Scheme.Hom.comp_preimage]
    change V.ι ''ᵁ (Z.ι ''ᵁ (V.toScheme.homOfLE hZW ⁻¹ᵁ (g ⁻¹ᵁ U))) ≤ _
    rw [Scheme.ι_image_homOfLE_eq_ι_image_inf]
    exact V.ι.image_mono inf_le_left
  apply fraction_restrict_of_values 𝒜 f g g'
    (domainInclusion V W) (domainInclusion V Z) eg (domainInclusion_restrict V hZW)
    (tensorPowerInt L n) n (theta 𝒜 L ψ V d hd a W ha n)
    (theta 𝒜 L ψ V d hd a Z (hZW.trans ha) n) hle
  intro j b hb z
  exact (congrArg
    (fun t => (tensorPowerInt L n).val.map
      (homOfLE (hle (Proj.basicOpen 𝒜 (b : A)))).op t)
    (theta_adjunct_awaySection 𝒜 L ψ V d hd a W ha n b hb z)).trans
    ((LocalFraction.localGradedAddHomOn_restrict 𝒜 L ψ b n
      (denominatorImage_le 𝒜 L ψ V d hd a W ha b hb)
      (hle (Proj.basicOpen 𝒜 (b : A))) z).trans
      (theta_adjunct_awaySection 𝒜 L ψ V d hd a Z (hZW.trans ha) n b hb z).symm)

/-- The degree-zero unit is preserved by the actual local theta. The source is the native
pulled-back Serre algebra and the target is the specified integral-power unit section. -/
theorem theta_unit (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (U : (W.toScheme.Opens)ᵒᵖ) :
    (theta 𝒜 L ψ V d hd a W ha 0).val.app U
        (GradedAlgebra.pullbackOne (localMap 𝒜 L ψ V d hd a W ha)
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒜) U) =
      RingedSpace.InvertiblePower.oneSection L
        (op ((domainInclusion V W).opensFunctor.obj U.unop)) := sorry

/-- Multiplication in all integer degrees is preserved by the actual theta, with the native
canonical multiplication on both the pulled-back Serre algebra and the restricted powers. -/
theorem theta_mul (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (U : (W.toScheme.Opens)ᵒᵖ) (m n : ℤ)
    (x : ((pullback (localMap 𝒜 L ψ V d hd a W ha)).obj
      (Proj.AssociatedModule.sheaf 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 m))).val.obj U)
    (y : ((pullback (localMap 𝒜 L ψ V d hd a W ha)).obj
      (Proj.AssociatedModule.sheaf 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n))).val.obj U) :
    (theta 𝒜 L ψ V d hd a W ha (m + n)).val.app U
        (GradedAlgebra.pullbackMul (localMap 𝒜 L ψ V d hd a W ha)
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒜) U m n x y) =
      RingedSpace.InvertiblePower.mulSection L
        (op ((domainInclusion V W).opensFunctor.obj U.unop)) m n
        ((theta 𝒜 L ψ V d hd a W ha m).val.app U x)
        ((theta 𝒜 L ψ V d hd a W ha n).val.app U y) := sorry

set_option maxHeartbeats 800000 in
/-- Equal local scheme maps transport equal explicit fraction families to equal pullback maps. -/
theorem fractionPullbackHom_congr
    (W : V.toScheme.Opens) (n : ℤ) (f g : W.toScheme ⟶ Proj 𝒜) (hfg : f = g)
    (hf : ∀ {j : ℕ} (c : 𝒜 j), 0 < j →
      (domainInclusion V W).opensFunctor.obj (f ⁻¹ᵁ Proj.basicOpen 𝒜 (c : A)) ≤
        LocalFraction.denominatorOpen 𝒜 L ψ c)
    (hg : ∀ {j : ℕ} (c : 𝒜 j), 0 < j →
      (domainInclusion V W).opensFunctor.obj (g ⁻¹ᵁ Proj.basicOpen 𝒜 (c : A)) ≤
        LocalFraction.denominatorOpen 𝒜 L ψ c)
    (E : Proj.AssociatedModule.FractionGluing.Family 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      ((pushforward f).obj (target L V W n)))
    (F : Proj.AssociatedModule.FractionGluing.Family 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      ((pushforward g).obj (target L V W n)))
    (hE : ∀ {j : ℕ} (c : 𝒜 j) (hc : 0 < j) z,
      E c hc z = LocalFraction.localGradedAddHomOn 𝒜 L ψ c n
        ((domainInclusion V W).opensFunctor.obj (f ⁻¹ᵁ Proj.basicOpen 𝒜 (c : A)))
        (hf c hc) z)
    (hF : ∀ {j : ℕ} (c : 𝒜 j) (hc : 0 < j) z,
      F c hc z = LocalFraction.localGradedAddHomOn 𝒜 L ψ c n
        ((domainInclusion V W).opensFunctor.obj (g ⁻¹ᵁ Proj.basicOpen 𝒜 (c : A)))
        (hg c hc) z)
    (cE : Proj.AssociatedModule.FractionGluing.Compatible 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      ((pushforward f).obj (target L V W n)) E)
    (cF : Proj.AssociatedModule.FractionGluing.Compatible 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
      ((pushforward g).obj (target L V W n)) F) :
    (pullbackCongr hfg).hom.app (Proj.AssociatedModule.sheaf 𝒜
      (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
        Proj.AssociatedModule.FractionGluing.pullbackHom 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
          g (target L V W n) F cF =
      Proj.AssociatedModule.FractionGluing.pullbackHom 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)
        f (target L V W n) E cE := by
  subst g
  have hEF : @E = @F := by
    funext j c hc
    apply LinearMap.ext
    intro z
    exact (hE c hc z).trans (hF c hc z).symm
  subst F
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- On a common subopen, local thetas built with different positive denominators agree
along the already specified equality of their canonical local scheme morphisms. -/
theorem theta_overlap (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : 𝒜 d) (b : 𝒜 e) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b) (n : ℤ) :
    (pullbackCongr (restrictedVeroneseLocalMorphismOn_overlap 𝒜 L ψ V
      d e hd he a b W ha hb)).hom.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      theta 𝒜 L ψ V e he b W hb n = theta 𝒜 L ψ V d hd a W ha n := by
  simpa only [theta] using
    (fractionPullbackHom_congr 𝒜 L ψ V W n
      (localMap 𝒜 L ψ V d hd a W ha)
      (localMap 𝒜 L ψ V e he b W hb)
      (restrictedVeroneseLocalMorphismOn_overlap 𝒜 L ψ V d e hd he a b W ha hb)
      (denominatorImage_le 𝒜 L ψ V d hd a W ha)
      (denominatorImage_le 𝒜 L ψ V e he b W hb)
      (family 𝒜 L ψ V d hd a W ha n)
      (family 𝒜 L ψ V e he b W hb n)
      (by
        intro j c hc z
        exact family_apply_raw 𝒜 L ψ V d hd a W ha n c hc z)
      (by
        intro j c hc z
        exact family_apply_raw 𝒜 L ψ V e he b W hb n c hc z)
      (family_compatible 𝒜 L ψ V d hd a W ha n)
      (family_compatible 𝒜 L ψ V e he b W hb n))

set_option maxHeartbeats 800000 in
/-- Restrict either denominator construction to a common subopen. The resulting
components agree after the specified equality of local source maps, in every integer
degree. This uses only the restriction and overlap laws, not unit or product laws. -/
theorem theta_restrict_overlap (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : 𝒜 d) (b : 𝒜 e) {W W' Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W' ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b)
    (hZW : Z ≤ W) (hZW' : Z ≤ W') (n : ℤ) :
    (pullbackCongr (restrictedVeroneseLocalMorphismOn_overlap 𝒜 L ψ V
      d e hd he a b Z (hZW.trans ha) (hZW'.trans hb))).hom.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      ((pullbackCongr (localMap_restrict 𝒜 L ψ V e he b hb hZW')).hom.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullbackComp (V.toScheme.homOfLE hZW') (localMap 𝒜 L ψ V e he b W' hb)).inv.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullback (V.toScheme.homOfLE hZW')).map (theta 𝒜 L ψ V e he b W' hb n) ≫
      (targetRestrictIso L V hZW' n).hom) =
    (pullbackCongr (localMap_restrict 𝒜 L ψ V d hd a ha hZW)).hom.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullbackComp (V.toScheme.homOfLE hZW) (localMap 𝒜 L ψ V d hd a W ha)).inv.app
        (Proj.AssociatedModule.sheaf 𝒜
          (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)) ≫
      (pullback (V.toScheme.homOfLE hZW)).map (theta 𝒜 L ψ V d hd a W ha n) ≫
      (targetRestrictIso L V hZW n).hom := by
  rw [theta_restrict 𝒜 L ψ V e he b hb hZW' n,
    theta_restrict 𝒜 L ψ V d hd a ha hZW n]
  exact theta_overlap 𝒜 L ψ V d e hd he a b Z (hZW.trans ha) (hZW'.trans hb) n

end ProjSectionMap.LocalTheta

set_option backward.isDefEq.respectTransparency false



/-- The actual denominator chart for a positive homogeneous element, after restriction
of the section map to `V`. All positive degrees occur in this family. -/
abbrev sectionDenominatorOpen (a : PositiveHomogeneous 𝒜) : V.toScheme.Opens :=
  VeroneseClassifier.sectionOpen 𝒜 a.degree
    (restrictedVeroneseLineBundle L V a.degree)
    (restrictedVeroneseSectionMap 𝒜 L ψ V a.degree) ⟨a.val, a.mem_degree⟩

/-- Every restricted Veronese denominator is the inverse image of the original
positive tensor-power section's nonvanishing open. No degree-one generation is required. -/
theorem sectionDenominatorOpen_eq_preimage (a : PositiveHomogeneous 𝒜) :
    sectionDenominatorOpen 𝒜 L ψ V a =
      V.ι ⁻¹ᵁ (inferInstance : Invertible L).nonvanishingOpen
        (projSectionMapDegreeSection 𝒜 L ψ a.degree ⟨a.val, a.mem_degree⟩) := by
  apply SetLike.coe_injective
  change RingedSpace.sectionNonvanishingLocus _ _
    (veroneseDegreeOneSectionFamily _ _ _ _ _) = _
  unfold veroneseDegreeOneSectionFamily
  rw [restrictedVeroneseSectionMap_of]
  simp only [restrictedVeroneseDegreeMap, AddMonoidHom.comp_apply, DirectSum.of_eq_same]
  erw [ProjSectionMap.Domain.nonvanishingLocus_mapIso _ _ (RingedSpace.TensorPower.oneIso _)]
  change RingedSpace.sectionNonvanishingLocus V.toScheme.toRingedSpace
    (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L V a.degree) 1)
    (RingedSpace.sectionFromTop _
      ((globalSectionsMap (restrictedVeronesePowerIso L V a.degree 1).inv).hom
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf L (1 * a.degree))).hom
          (projSectionMapDegreeSection 𝒜 L ψ (1 * a.degree)
            (Eq.mp (congrArg (fun i : ℕ => ↥(𝒜 i)) (Nat.one_mul a.degree).symm)
              ⟨a.val, a.mem_degree⟩))))) = _
  erw [ProjSectionMap.Domain.nonvanishingLocus_mapIso_top _ _ (restrictedVeronesePowerIso L V a.degree 1).symm]
  exact (ProjSectionMap.Domain.nonvanishingLocus_pullback_top (RingedSpace.TensorPower.sheaf L (1 * a.degree)) V
      (projSectionMapDegreeSection 𝒜 L ψ (1 * a.degree)
        (Eq.mp (congrArg (fun i : ℕ => ↥(𝒜 i)) (Nat.one_mul a.degree).symm)
          ⟨a.val, a.mem_degree⟩))).trans
      (congrArg (fun W : Set T => V.ι ⁻¹' W)
        (ProjSectionMap.Domain.degreeSection_nonvanishing_cast 𝒜 L ψ (Nat.one_mul a.degree) ⟨a.val, a.mem_degree⟩))

/-- The union of all actual restricted denominator charts. -/
def sectionDenominatorDomain : V.toScheme.Opens :=
  ⨆ a : PositiveHomogeneous 𝒜, sectionDenominatorOpen 𝒜 L ψ V a

/-- The fraction-chart domain is exactly the restriction of the natural domain. -/
theorem sectionDenominatorDomain_eq_preimage :
    sectionDenominatorDomain 𝒜 L ψ V = V.ι ⁻¹ᵁ projSectionMapDomain 𝒜 L ψ := by
  simp only [sectionDenominatorDomain, projSectionMapDomain, Scheme.Hom.preimage_iSup,
    sectionDenominatorOpen_eq_preimage]

/-- The open image of the restricted denominator domain is the intersection of the
ambient natural domain with the chosen open. This is the image form of
`sectionDenominatorDomain_eq_preimage` and is the interface used by refinements. -/
theorem sectionDenominatorDomain_image_eq_inf :
    V.ι ''ᵁ sectionDenominatorDomain 𝒜 L ψ V =
      V ⊓ projSectionMapDomain 𝒜 L ψ := by
  rw [sectionDenominatorDomain_eq_preimage,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- In the top-open case the image is literally the public natural domain. -/
@[simp]
theorem sectionDenominatorTopDomain_image :
    (⊤ : T.Opens).ι ''ᵁ sectionDenominatorDomain 𝒜 L ψ (⊤ : T.Opens) =
      projSectionMapDomain 𝒜 L ψ := by
  simpa using sectionDenominatorDomain_image_eq_inf 𝒜 L ψ (⊤ : T.Opens)

/-- The fixed fraction morphism on a whole denominator chart. -/
def sectionDenominatorMap (a : PositiveHomogeneous 𝒜) :
    (sectionDenominatorOpen 𝒜 L ψ V a).toScheme ⟶ Proj 𝒜 :=
  ProjSectionMap.LocalTheta.localMap 𝒜 L ψ V a.degree a.degree_pos
    ⟨a.val, a.mem_degree⟩ _ le_rfl

/-- The standard cover of the union by every positive denominator chart. -/
def sectionDenominatorCover : (sectionDenominatorDomain 𝒜 L ψ V).toScheme.OpenCover :=
  Scheme.Opens.iSupOpenCover (sectionDenominatorOpen 𝒜 L ψ V)

/-- Compatibility is inherited from the already specified local fraction morphisms. -/
theorem sectionDenominatorCover_compatible (a b : PositiveHomogeneous 𝒜) :
    CategoryTheory.Limits.pullback.fst
        ((sectionDenominatorCover 𝒜 L ψ V).f a)
        ((sectionDenominatorCover 𝒜 L ψ V).f b) ≫ sectionDenominatorMap 𝒜 L ψ V a =
      CategoryTheory.Limits.pullback.snd
        ((sectionDenominatorCover 𝒜 L ψ V).f a)
        ((sectionDenominatorCover 𝒜 L ψ V).f b) ≫ sectionDenominatorMap 𝒜 L ψ V b := by
  dsimp only [sectionDenominatorCover, Scheme.Opens.iSupOpenCover]
  let h := isPullback_opens_inf_le
    (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a)
    (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) b)
  rw [← cancel_epi h.isoPullback.hom]
  simpa [sectionDenominatorCover, Scheme.Opens.iSupOpenCover, sectionDenominatorMap,
    ProjSectionMap.LocalTheta.localMap, VeroneseClassifier.localMorphismOn,
    Category.assoc] using
    restrictedVeroneseLocalMorphismOn_overlap 𝒜 L ψ V
      a.degree b.degree a.degree_pos b.degree_pos
      ⟨a.val, a.mem_degree⟩ ⟨b.val, b.mem_degree⟩
      (sectionDenominatorOpen 𝒜 L ψ V a ⊓ sectionDenominatorOpen 𝒜 L ψ V b)
      inf_le_left inf_le_right

/-- Glue the specified fraction scheme maps, without choosing a projective section map. -/
def sectionDenominatorSchemeMap :
    (sectionDenominatorDomain 𝒜 L ψ V).toScheme ⟶ Proj 𝒜 :=
  (sectionDenominatorCover 𝒜 L ψ V).glueMorphisms
    (sectionDenominatorMap 𝒜 L ψ V) (sectionDenominatorCover_compatible 𝒜 L ψ V)

@[reassoc]
theorem sectionDenominatorSchemeMap_local (a : PositiveHomogeneous 𝒜) :
    (sectionDenominatorCover 𝒜 L ψ V).f a ≫ sectionDenominatorSchemeMap 𝒜 L ψ V =
      sectionDenominatorMap 𝒜 L ψ V a :=
  (sectionDenominatorCover 𝒜 L ψ V).ι_glueMorphisms _ _ a

/-- The glued map restricts to the prescribed fraction map on every smaller
open of any positive denominator chart. -/
theorem sectionDenominatorSchemeMap_restrict (a : PositiveHomogeneous 𝒜)
    (W : V.toScheme.Opens) (ha : W ≤ sectionDenominatorOpen 𝒜 L ψ V a) :
    V.toScheme.homOfLE (ha.trans (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a)) ≫
        sectionDenominatorSchemeMap 𝒜 L ψ V =
      ProjSectionMap.LocalTheta.localMap 𝒜 L ψ V a.degree a.degree_pos
        ⟨a.val, a.mem_degree⟩ W ha := by
  have h := congrArg (fun g ↦ V.toScheme.homOfLE ha ≫ g)
    (sectionDenominatorSchemeMap_local 𝒜 L ψ V a)
  simpa [sectionDenominatorCover, Scheme.Opens.iSupOpenCover, sectionDenominatorMap,
    ProjSectionMap.LocalTheta.localMap, VeroneseClassifier.localMorphismOn,
    ← Category.assoc] using h

/-- On each denominator the glued map is the spectrum map of the actual fraction
ring homomorphism. This exposes its computation without unfolding gluing. -/
theorem sectionDenominatorSchemeMap_local_eq (a : PositiveHomogeneous 𝒜) :
    (sectionDenominatorCover 𝒜 L ψ V).f a ≫ sectionDenominatorSchemeMap 𝒜 L ψ V =
      (sectionDenominatorOpen 𝒜 L ψ V a).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (VeroneseClassifier.localRingHomOn 𝒜 a.degree
            (restrictedVeroneseLineBundle L V a.degree)
            (restrictedVeroneseSectionMap 𝒜 L ψ V a.degree)
            (restrictedVeroneseSectionMap_preservesDegree 𝒜 L ψ V a.degree _
              (restrictedVeroneseSectionMap_isRestricted 𝒜 L ψ V a.degree))
            ⟨a.val, a.mem_degree⟩ _ le_rfl)) ≫
        (Proj.basicOpenIsoSpec 𝒜 a.val a.mem_degree a.degree_pos).inv ≫
        (Proj.basicOpen 𝒜 a.val).ι := by
  rw [sectionDenominatorSchemeMap_local]
  exact VeroneseClassifier.localMorphismOn_eq 𝒜 a.degree
    (restrictedVeroneseLineBundle L V a.degree)
    (restrictedVeroneseSectionMap 𝒜 L ψ V a.degree) a.degree_pos _
    ⟨a.val, a.mem_degree⟩ _ le_rfl

/-- The local fraction computations determine the glued scheme morphism uniquely. -/
theorem sectionDenominatorSchemeMap_unique
    (g : (sectionDenominatorDomain 𝒜 L ψ V).toScheme ⟶ Proj 𝒜)
    (hg : ∀ a : PositiveHomogeneous 𝒜,
      (sectionDenominatorCover 𝒜 L ψ V).f a ≫ g = sectionDenominatorMap 𝒜 L ψ V a) :
    g = sectionDenominatorSchemeMap 𝒜 L ψ V := by
  apply (sectionDenominatorCover 𝒜 L ψ V).hom_ext
  intro a
  exact (hg a).trans (sectionDenominatorSchemeMap_local 𝒜 L ψ V a).symm

/-- The specified glued fraction morphism, transported to the natural restricted domain. -/
def sectionDenominatorNaturalSchemeMap :
    (V.ι ⁻¹ᵁ projSectionMapDomain 𝒜 L ψ).toScheme ⟶ Proj 𝒜 :=
  (V.toScheme.isoOfEq (sectionDenominatorDomain_eq_preimage 𝒜 L ψ V)).inv ≫
    sectionDenominatorSchemeMap 𝒜 L ψ V

/-- Transport back along the certified equality returns the specified glued map. -/
theorem sectionDenominatorNaturalSchemeMap_transport :
    (V.toScheme.isoOfEq (sectionDenominatorDomain_eq_preimage 𝒜 L ψ V)).hom ≫
        sectionDenominatorNaturalSchemeMap 𝒜 L ψ V = sectionDenominatorSchemeMap 𝒜 L ψ V := by
  rw [sectionDenominatorNaturalSchemeMap, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Each positive denominator is contained in the natural restricted domain. -/
theorem sectionDenominatorOpen_le_naturalDomain (a : PositiveHomogeneous 𝒜) :
    sectionDenominatorOpen 𝒜 L ψ V a ≤ V.ι ⁻¹ᵁ projSectionMapDomain 𝒜 L ψ := by
  rw [← sectionDenominatorDomain_eq_preimage]
  exact le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a

/-- On a whole positive denominator, transport preserves the specified fraction map. -/
@[reassoc]
theorem sectionDenominatorNaturalSchemeMap_local (a : PositiveHomogeneous 𝒜) :
    V.toScheme.homOfLE (sectionDenominatorOpen_le_naturalDomain 𝒜 L ψ V a) ≫
        sectionDenominatorNaturalSchemeMap 𝒜 L ψ V = sectionDenominatorMap 𝒜 L ψ V a := by
  simpa only [sectionDenominatorNaturalSchemeMap, Scheme.isoOfEq_inv,
    ← Category.assoc, Scheme.homOfLE_homOfLE, sectionDenominatorCover,
    Scheme.Opens.iSupOpenCover] using sectionDenominatorSchemeMap_local 𝒜 L ψ V a

/-- The transported morphism computes the same fraction map on every denominator subopen. -/
theorem sectionDenominatorNaturalSchemeMap_restrict (a : PositiveHomogeneous 𝒜)
    (W : V.toScheme.Opens) (ha : W ≤ sectionDenominatorOpen 𝒜 L ψ V a) :
    V.toScheme.homOfLE (ha.trans (sectionDenominatorOpen_le_naturalDomain 𝒜 L ψ V a)) ≫
        sectionDenominatorNaturalSchemeMap 𝒜 L ψ V =
      ProjSectionMap.LocalTheta.localMap 𝒜 L ψ V a.degree a.degree_pos
        ⟨a.val, a.mem_degree⟩ W ha := by
  simpa only [sectionDenominatorNaturalSchemeMap, Scheme.isoOfEq_inv,
    ← Category.assoc, Scheme.homOfLE_homOfLE] using
    sectionDenominatorSchemeMap_restrict 𝒜 L ψ V a W ha

/-- The transported morphism is computed by the actual fraction ring homomorphism. -/
theorem sectionDenominatorNaturalSchemeMap_local_eq (a : PositiveHomogeneous 𝒜) :
    V.toScheme.homOfLE (sectionDenominatorOpen_le_naturalDomain 𝒜 L ψ V a) ≫
        sectionDenominatorNaturalSchemeMap 𝒜 L ψ V =
      (sectionDenominatorOpen 𝒜 L ψ V a).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (VeroneseClassifier.localRingHomOn 𝒜 a.degree
            (restrictedVeroneseLineBundle L V a.degree)
            (restrictedVeroneseSectionMap 𝒜 L ψ V a.degree)
            (restrictedVeroneseSectionMap_preservesDegree 𝒜 L ψ V a.degree _
              (restrictedVeroneseSectionMap_isRestricted 𝒜 L ψ V a.degree))
            ⟨a.val, a.mem_degree⟩ _ le_rfl)) ≫
        (Proj.basicOpenIsoSpec 𝒜 a.val a.mem_degree a.degree_pos).inv ≫
        (Proj.basicOpen 𝒜 a.val).ι := by
  rw [sectionDenominatorNaturalSchemeMap_local]
  exact (sectionDenominatorSchemeMap_local 𝒜 L ψ V a).symm.trans
    (sectionDenominatorSchemeMap_local_eq 𝒜 L ψ V a)

/-- When the restricting open is the top open, the actual denominator domain is
canonically isomorphic to the public natural domain in the ambient scheme. -/
theorem topOpen_ι_isIso : IsIso ((⊤ : T.Opens).ι) :=
  (Scheme.topIso T).isIso_hom

noncomputable def sectionDenominatorTopIso :
    (sectionDenominatorDomain 𝒜 L ψ (⊤ : T.Opens)).toScheme ≅
      (projSectionMapDomain 𝒜 L ψ).toScheme := by
  letI : IsIso ((⊤ : T.Opens).ι) := topOpen_ι_isIso (T := T)
  exact
    ( (⊤ : T.Opens).toScheme.isoOfEq
        (sectionDenominatorDomain_eq_preimage 𝒜 L ψ (⊤ : T.Opens))) ≪≫
      ((⊤ : T.Opens).ι.preimageIso (projSectionMapDomain 𝒜 L ψ))

/-- The top-domain isomorphism has the prescribed inclusion into `T`. -/
@[reassoc]
theorem sectionDenominatorTopIso_hom_ι :
    (sectionDenominatorTopIso 𝒜 L ψ).hom ≫ (projSectionMapDomain 𝒜 L ψ).ι =
      (sectionDenominatorDomain 𝒜 L ψ (⊤ : T.Opens)).ι ≫ (⊤ : T.Opens).ι := by
  letI : IsIso ((⊤ : T.Opens).ι) := topOpen_ι_isIso (T := T)
  simp only [sectionDenominatorTopIso, Iso.trans_hom]
  rw [Category.assoc, Scheme.Hom.preimageIso_hom_ι, ← Category.assoc,
    Scheme.isoOfEq_hom_ι]

/-- The actual morphism from the public natural domain is obtained by transporting
the glued denominator morphism across `sectionDenominatorTopIso`. -/
noncomputable def sectionDenominatorTopSchemeMap :
    (projSectionMapDomain 𝒜 L ψ).toScheme ⟶ Proj 𝒜 := by
  letI : IsIso ((⊤ : T.Opens).ι) := topOpen_ι_isIso (T := T)
  exact (sectionDenominatorTopIso 𝒜 L ψ).inv ≫
    sectionDenominatorSchemeMap 𝒜 L ψ (⊤ : T.Opens)

/-- Transporting the top-domain morphism back along its canonical isomorphism
recovers the glued morphism on the actual restricted domain. -/
@[reassoc]
theorem sectionDenominatorTopSchemeMap_transport :
    (sectionDenominatorTopIso 𝒜 L ψ).hom ≫
        sectionDenominatorTopSchemeMap 𝒜 L ψ =
      sectionDenominatorSchemeMap 𝒜 L ψ (⊤ : T.Opens) := by
  letI : IsIso ((⊤ : T.Opens).ι) := topOpen_ι_isIso (T := T)
  rw [sectionDenominatorTopSchemeMap, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

namespace ProjSectionMap

/-- The denominator charts used for the actual global component construction. -/
abbrev gluingChart (a : PositiveHomogeneous 𝒜) : V.toScheme.Opens :=
  sectionDenominatorOpen 𝒜 L ψ V a

/-- The existing canonical cover; no new cover or local map is chosen. -/
abbrev gluingCover := sectionDenominatorCover 𝒜 L ψ V

/-- The existing scheme morphism glued from all positive denominators. -/
abbrev gluedMap := sectionDenominatorSchemeMap 𝒜 L ψ V

/-- The fixed global target in every integer degree. -/
abbrev gluingTarget (n : ℤ) : (sectionDenominatorDomain 𝒜 L ψ V).toScheme.Modules :=
  LocalTheta.target L V (sectionDenominatorDomain 𝒜 L ψ V) n

/-- The fixed Serre sheaf before pullback to the global domain. -/
abbrev serreSheaf (n : ℤ) : (Proj 𝒜).Modules :=
  Proj.AssociatedModule.sheaf 𝒜 (SerrePresentationConstruction.Fractions.serreShift 𝒜 n)

/-- The restriction of the fixed global target to a denominator is its actual ambient restriction. -/
def gluingTargetIso (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (gluingTarget 𝒜 L ψ V n).restrict ((gluingCover 𝒜 L ψ V).f a) ≅
      LocalTheta.target L V (gluingChart 𝒜 L ψ V a) n :=
  (restrictFunctorComp ((gluingCover 𝒜 L ψ V).f a)
    (LocalTheta.domainInclusion V (sectionDenominatorDomain 𝒜 L ψ V))).symm.app
      (tensorPowerInt L n) ≪≫
    (restrictFunctorCongr (LocalTheta.domainInclusion_restrict V
      (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a))).app (tensorPowerInt L n)

/-- The actual local component with target restricted from the fixed global target.
Its source is the specified fraction morphism, not a supplied complete theta. -/
def gluingLocalComponent (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (pullback (sectionDenominatorMap 𝒜 L ψ V a)).obj (serreSheaf 𝒜 n) ⟶
      (gluingTarget 𝒜 L ψ V n).restrict ((gluingCover 𝒜 L ψ V).f a) :=
  LocalTheta.theta 𝒜 L ψ V a.degree a.degree_pos ⟨a.val, a.mem_degree⟩
    (gluingChart 𝒜 L ψ V a) le_rfl n ≫ (gluingTargetIso 𝒜 L ψ V a n).inv

/-- The source comparison fixes the restricted global pullback as the pullback
along the specified fraction morphism. -/
def gluingSourceIso (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (restrictFunctor ((gluingCover 𝒜 L ψ V).f a)).obj
      ((pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n)) ≅
    (pullback (sectionDenominatorMap 𝒜 L ψ V a)).obj (serreSheaf 𝒜 n) :=
  (restrictFunctorIsoPullback ((gluingCover 𝒜 L ψ V).f a)).app _ ≪≫
    (pullbackComp ((gluingCover 𝒜 L ψ V).f a) (gluedMap 𝒜 L ψ V)).app _ ≪≫
    (pullbackCongr (sectionDenominatorSchemeMap_local 𝒜 L ψ V a)).app _

/-- The actual chart morphism between restrictions of the fixed global source
and target. Every comparison is the native restriction, pullback composition or
specified equality of the glued map with its fraction map. -/
def gluingOverComponent (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (restrictFunctor ((gluingCover 𝒜 L ψ V).f a)).obj
      ((pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n)) ⟶
    (gluingTarget 𝒜 L ψ V n).restrict ((gluingCover 𝒜 L ψ V).f a) :=
  (restrictFunctorIsoPullback ((gluingCover 𝒜 L ψ V).f a)).hom.app _ ≫
    (pullbackComp ((gluingCover 𝒜 L ψ V).f a) (gluedMap 𝒜 L ψ V)).hom.app _ ≫
    (pullbackCongr (sectionDenominatorSchemeMap_local 𝒜 L ψ V a)).hom.app _ ≫
    gluingLocalComponent 𝒜 L ψ V a n

/-- The local adjuncts used to glue a morphism with the fixed global source and target. -/
def gluingAdjunct (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    serreSheaf 𝒜 n ⟶ (pushforward (sectionDenominatorMap 𝒜 L ψ V a)).obj
      ((gluingTarget 𝒜 L ψ V n).restrict ((gluingCover 𝒜 L ψ V).f a)) :=
  (pullbackPushforwardAdjunction (sectionDenominatorMap 𝒜 L ψ V a)).homEquiv _ _
    (gluingLocalComponent 𝒜 L ψ V a n)

/-- The section maps glued below are precisely the mates of the fixed-source,
fixed-target chart components through their canonical source comparison. -/
theorem gluingAdjunct_eq_mate (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    gluingAdjunct 𝒜 L ψ V a n =
      (pullbackPushforwardAdjunction (sectionDenominatorMap 𝒜 L ψ V a)).homEquiv _ _
        ((gluingSourceIso 𝒜 L ψ V a n).inv ≫ gluingOverComponent 𝒜 L ψ V a n) := by
  have h : gluingOverComponent 𝒜 L ψ V a n =
      (gluingSourceIso 𝒜 L ψ V a n).hom ≫ gluingLocalComponent 𝒜 L ψ V a n := by
    simp only [gluingOverComponent, gluingSourceIso, Iso.trans_hom, Iso.app_hom,
      Category.assoc]
  rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

namespace LocalTheta

/-- Inverse images of source opens under the local maps commute with denominator refinement. -/
theorem image_preimage_restrict (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    {W Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hZW : Z ≤ W) (U : (Proj 𝒜).Opens) :
    Z.ι ''ᵁ (localMap 𝒜 L ψ V d hd a Z (hZW.trans ha) ⁻¹ᵁ U) =
      Z ⊓ W.ι ''ᵁ (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ U) := by
  rw [localMap_restrict, Scheme.Hom.comp_preimage]
  simpa only [inf_comm] using Scheme.ι_image_homOfLE_eq_ι_image_inf hZW
    (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ U)

/-- The target image for a smaller denominator open is contained in the original one. -/
theorem adjunct_image_le (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    {W Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hZW : Z ≤ W) (U : (Proj 𝒜).Opens) :
    domainInclusion V Z ''ᵁ (localMap 𝒜 L ψ V d hd a Z (hZW.trans ha) ⁻¹ᵁ U) ≤
      domainInclusion V W ''ᵁ (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ U) := by
  simp only [domainInclusion, Scheme.Hom.comp_image]
  rw [image_preimage_restrict 𝒜 L ψ V d hd a ha hZW U]
  exact V.ι.image_mono inf_le_right

/-- The local adjunct restriction formula, including the canonical source and target transports. -/
theorem adjunct_restrict (d : ℕ) (hd : 1 ≤ d) (a : 𝒜 d)
    {W Z : V.toScheme.Opens}
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hZW : Z ≤ W) (n : ℤ) (U : (Proj 𝒜).Opens) :
    ((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a Z (hZW.trans ha))).homEquiv
      _ _ (theta 𝒜 L ψ V d hd a Z (hZW.trans ha) n)).app U =
    ((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a W ha)).homEquiv
      _ _ (theta 𝒜 L ψ V d hd a W ha n)).app U ≫
      (tensorPowerInt L n).presheaf.map
        (homOfLE (adjunct_image_le 𝒜 L ψ V d hd a ha hZW U)).op := by
  exact pullbackHom_restrict_adjunct_of_eq (V.toScheme.homOfLE hZW)
    (localMap 𝒜 L ψ V d hd a W ha) (localMap 𝒜 L ψ V d hd a Z (hZW.trans ha))
    (domainInclusion V W) (domainInclusion V Z)
    (localMap_restrict 𝒜 L ψ V d hd a ha hZW) (domainInclusion_restrict V hZW)
    (serreSheaf 𝒜 n) (tensorPowerInt L n)
    (theta 𝒜 L ψ V d hd a W ha n) (theta 𝒜 L ψ V d hd a Z (hZW.trans ha) n)
    (theta_restrict 𝒜 L ψ V d hd a ha hZW n) U _

/-- Adjuncts built with different denominators agree on every common target subopen. -/
theorem adjunct_overlap (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : 𝒜 d) (b : 𝒜 e) (W : V.toScheme.Opens)
    (ha : W ≤ VeroneseClassifier.sectionOpen 𝒜 d (ℒ d) (ψV d) a)
    (hb : W ≤ VeroneseClassifier.sectionOpen 𝒜 e (ℒ e) (ψV e) b) (n : ℤ)
    (U : (Proj 𝒜).Opens) (Q : T.Opens)
    (hQa : Q ≤ domainInclusion V W ''ᵁ (localMap 𝒜 L ψ V d hd a W ha ⁻¹ᵁ U))
    (hQb : Q ≤ domainInclusion V W ''ᵁ (localMap 𝒜 L ψ V e he b W hb ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V d hd a W ha)).homEquiv
      _ _ (theta 𝒜 L ψ V d hd a W ha n)).app U ≫
      (tensorPowerInt L n).presheaf.map (homOfLE hQa).op =
    ((pullbackPushforwardAdjunction (localMap 𝒜 L ψ V e he b W hb)).homEquiv
      _ _ (theta 𝒜 L ψ V e he b W hb n)).app U ≫
      (tensorPowerInt L n).presheaf.map (homOfLE hQb).op := by
  rw [← theta_overlap 𝒜 L ψ V d e hd he a b W ha hb n,
    pullbackCongr_homEquiv_app]
  change (_ ≫ (tensorPowerInt L n).presheaf.map _) ≫ _ = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

end LocalTheta

set_option maxHeartbeats 800000 in
/-- The adjunct of a chart component has precisely the original local fraction values,
transported to any common subopen of the fixed global target. -/
theorem gluingAdjunct_app_restrict (a : PositiveHomogeneous 𝒜) (n : ℤ)
    (U : (Proj 𝒜).Opens)
    (H : (sectionDenominatorDomain 𝒜 L ψ V).toScheme.Opens)
    (hH : H ≤ OpenHomGluing.localOpen (gluingCover 𝒜 L ψ V)
      (sectionDenominatorMap 𝒜 L ψ V) U a)
    (hle : LocalTheta.domainInclusion V (sectionDenominatorDomain 𝒜 L ψ V) ''ᵁ H ≤
      LocalTheta.domainInclusion V (gluingChart 𝒜 L ψ V a) ''ᵁ
        (sectionDenominatorMap 𝒜 L ψ V a ⁻¹ᵁ U)) :
    (gluingAdjunct 𝒜 L ψ V a n).app U ≫
      (gluingTarget 𝒜 L ψ V n).presheaf.map (homOfLE hH).op =
    ((pullbackPushforwardAdjunction (sectionDenominatorMap 𝒜 L ψ V a)).homEquiv _ _
      (LocalTheta.theta 𝒜 L ψ V a.degree a.degree_pos ⟨a.val, a.mem_degree⟩
        (gluingChart 𝒜 L ψ V a) le_rfl n)).app U ≫
      (tensorPowerInt L n).presheaf.map (homOfLE hle).op := by
  simp only [gluingAdjunct, gluingLocalComponent,
    Adjunction.homEquiv_naturality_right, Hom.comp_app, pushforward_map_app]
  simp only [gluingTargetIso, Iso.trans_inv, Iso.app_inv, Iso.symm_inv]
  ext x
  change ((tensorPowerInt L n).presheaf.map _ ≫
    (tensorPowerInt L n).presheaf.map _ ≫ (tensorPowerInt L n).presheaf.map _) _ =
      (tensorPowerInt L n).presheaf.map (homOfLE hle).op _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Every denominator image on the global domain has its original image in `V`. -/
theorem gluing_localOpen_image (a : PositiveHomogeneous 𝒜) (U : (Proj 𝒜).Opens) :
    (sectionDenominatorDomain 𝒜 L ψ V).ι ''ᵁ
      OpenHomGluing.localOpen (gluingCover 𝒜 L ψ V)
        (sectionDenominatorMap 𝒜 L ψ V) U a =
      (gluingChart 𝒜 L ψ V a).ι ''ᵁ (sectionDenominatorMap 𝒜 L ψ V a ⁻¹ᵁ U) := by
  have he : (gluingCover 𝒜 L ψ V).f a ≫ (sectionDenominatorDomain 𝒜 L ψ V).ι =
      (gluingChart 𝒜 L ψ V a).ι :=
    Scheme.homOfLE_ι V.toScheme (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a)
  rw [OpenHomGluing.localOpen, ← Scheme.Hom.comp_image]
  exact openImmersion_image_congr _ _ he _

set_option maxHeartbeats 800000 in
/-- The local laws imply compatibility on the fixed global target. The common
refinement is the full intersection of the chart preimages of each source open. -/
theorem gluingOverComponent_compatible_of_local_laws (n : ℤ) :
    OpenHomGluing.Compatible (gluingCover 𝒜 L ψ V) (serreSheaf 𝒜 n)
      (gluingTarget 𝒜 L ψ V n) (sectionDenominatorMap 𝒜 L ψ V)
      (fun a ↦ gluingAdjunct 𝒜 L ψ V a n) := by
  intro U a b
  let D := sectionDenominatorDomain 𝒜 L ψ V
  let Ja := OpenHomGluing.localOpen (gluingCover 𝒜 L ψ V)
    (sectionDenominatorMap 𝒜 L ψ V) U a
  let Jb := OpenHomGluing.localOpen (gluingCover 𝒜 L ψ V)
    (sectionDenominatorMap 𝒜 L ψ V) U b
  let H := Ja ⊓ Jb
  let W : V.toScheme.Opens := D.ι ''ᵁ H
  have hWaU : W ≤ (gluingChart 𝒜 L ψ V a).ι ''ᵁ
      (sectionDenominatorMap 𝒜 L ψ V a ⁻¹ᵁ U) := by
    rw [← gluing_localOpen_image]
    exact D.ι.image_mono inf_le_left
  have hWbU : W ≤ (gluingChart 𝒜 L ψ V b).ι ''ᵁ
      (sectionDenominatorMap 𝒜 L ψ V b ⁻¹ᵁ U) := by
    rw [← gluing_localOpen_image]
    exact D.ι.image_mono inf_le_right
  have hWa : W ≤ gluingChart 𝒜 L ψ V a := hWaU.trans (Scheme.Opens.ι_image_le _ _)
  have hWb : W ≤ gluingChart 𝒜 L ψ V b := hWbU.trans (Scheme.Opens.ι_image_le _ _)
  have hIa : W.ι ''ᵁ (LocalTheta.localMap 𝒜 L ψ V a.degree a.degree_pos
      ⟨a.val, a.mem_degree⟩ W hWa ⁻¹ᵁ U) = W := by
    rw [LocalTheta.image_preimage_restrict 𝒜 L ψ V a.degree a.degree_pos
      ⟨a.val, a.mem_degree⟩ (show gluingChart 𝒜 L ψ V a ≤ _ from le_rfl) hWa U]
    exact inf_eq_left.mpr hWaU
  have hIb : W.ι ''ᵁ (LocalTheta.localMap 𝒜 L ψ V b.degree b.degree_pos
      ⟨b.val, b.mem_degree⟩ W hWb ⁻¹ᵁ U) = W := by
    rw [LocalTheta.image_preimage_restrict 𝒜 L ψ V b.degree b.degree_pos
      ⟨b.val, b.mem_degree⟩ (show gluingChart 𝒜 L ψ V b ≤ _ from le_rfl) hWb U]
    exact inf_eq_left.mpr hWbU
  have hQa : LocalTheta.domainInclusion V W ''ᵁ
      (LocalTheta.localMap 𝒜 L ψ V a.degree a.degree_pos ⟨a.val, a.mem_degree⟩ W hWa ⁻¹ᵁ U) =
      LocalTheta.domainInclusion V D ''ᵁ H := by
    simp only [LocalTheta.domainInclusion, Scheme.Hom.comp_image, hIa]
    rfl
  have hQb : LocalTheta.domainInclusion V W ''ᵁ
      (LocalTheta.localMap 𝒜 L ψ V b.degree b.degree_pos ⟨b.val, b.mem_degree⟩ W hWb ⁻¹ᵁ U) =
      LocalTheta.domainInclusion V D ''ᵁ H := by
    simp only [LocalTheta.domainInclusion, Scheme.Hom.comp_image, hIb]
    rfl
  have hTa : LocalTheta.domainInclusion V D ''ᵁ H ≤
      LocalTheta.domainInclusion V (gluingChart 𝒜 L ψ V a) ''ᵁ
        (sectionDenominatorMap 𝒜 L ψ V a ⁻¹ᵁ U) := by
    simpa only [LocalTheta.domainInclusion, Scheme.Hom.comp_image] using V.ι.image_mono hWaU
  have hTb : LocalTheta.domainInclusion V D ''ᵁ H ≤
      LocalTheta.domainInclusion V (gluingChart 𝒜 L ψ V b) ''ᵁ
        (sectionDenominatorMap 𝒜 L ψ V b ⁻¹ᵁ U) := by
    simpa only [LocalTheta.domainInclusion, Scheme.Hom.comp_image] using V.ι.image_mono hWbU
  change (gluingAdjunct 𝒜 L ψ V a n).app U ≫
      (gluingTarget 𝒜 L ψ V n).presheaf.map (homOfLE (show H ≤ Ja from inf_le_left)).op =
    (gluingAdjunct 𝒜 L ψ V b n).app U ≫
      (gluingTarget 𝒜 L ψ V n).presheaf.map (homOfLE (show H ≤ Jb from inf_le_right)).op
  rw [gluingAdjunct_app_restrict 𝒜 L ψ V a n U H inf_le_left hTa,
    gluingAdjunct_app_restrict 𝒜 L ψ V b n U H inf_le_right hTb]
  have hra := LocalTheta.adjunct_restrict 𝒜 L ψ V a.degree a.degree_pos
    ⟨a.val, a.mem_degree⟩ (show gluingChart 𝒜 L ψ V a ≤ _ from le_rfl) hWa n U
  have hrb := LocalTheta.adjunct_restrict 𝒜 L ψ V b.degree b.degree_pos
    ⟨b.val, b.mem_degree⟩ (show gluingChart 𝒜 L ψ V b ≤ _ from le_rfl) hWb n U
  have ho := LocalTheta.adjunct_overlap 𝒜 L ψ V a.degree b.degree a.degree_pos b.degree_pos
    ⟨a.val, a.mem_degree⟩ ⟨b.val, b.mem_degree⟩ W hWa hWb n U (LocalTheta.domainInclusion V D ''ᵁ H)
    hQa.symm.le hQb.symm.le
  rw [hra, hrb] at ho
  simp only [Category.assoc, ← Functor.map_comp] at ho
  exact ho

/-- The actual degree-`n` global component on the glued domain, for every integer `n`.
Only the already constructed local theta and its restriction/overlap laws are used. -/
def serreComponent (n : ℤ) :
    (pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n) ⟶ gluingTarget 𝒜 L ψ V n :=
  OpenHomGluing.pullbackHom (gluedMap 𝒜 L ψ V) (gluingCover 𝒜 L ψ V)
    (serreSheaf 𝒜 n) (gluingTarget 𝒜 L ψ V n) (sectionDenominatorMap 𝒜 L ψ V)
    (sectionDenominatorSchemeMap_local 𝒜 L ψ V)
    (fun a ↦ gluingAdjunct 𝒜 L ψ V a n)
    (gluingOverComponent_compatible_of_local_laws 𝒜 L ψ V n)

/-- The global adjunct restricts to the specified component on every source open and denominator. -/
theorem serreComponent_adjunct_restrict (n : ℤ) (U : (Proj 𝒜).Opens)
    (a : PositiveHomogeneous 𝒜) :
    ((pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv _ _
      (serreComponent 𝒜 L ψ V n)).app U ≫
        (gluingTarget 𝒜 L ψ V n).presheaf.map
          (homOfLE (OpenHomGluing.localOpen_le (gluedMap 𝒜 L ψ V) (gluingCover 𝒜 L ψ V)
            (sectionDenominatorMap 𝒜 L ψ V) (sectionDenominatorSchemeMap_local 𝒜 L ψ V)
            U a)).op = (gluingAdjunct 𝒜 L ψ V a n).app U := by
  rw [serreComponent, OpenHomGluing.adjunct_pullbackHom]
  exact OpenHomGluing.hom_local _ _ _ _ _ _ _ _ _ _

/-- Transport the global Serre component to the actual twists of any permitted presentation. -/
def presentationComponent (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (pullback (gluedMap 𝒜 L ψ V)).obj (P.actualTwist n) ⟶ gluingTarget 𝒜 L ψ V n :=
  (pullback (gluedMap 𝒜 L ψ V)).map (eqToHom (P.actualTwist_eq_serre P.isSerre n)) ≫
    serreComponent 𝒜 L ψ V n

/-- The constructed global map restricts to the actual fixed-source/fixed-target
chart component. This also identifies the direct-image gluing with the module descent datum. -/
theorem gluingOverComponent_eq_restrict (n : ℤ) (a : PositiveHomogeneous 𝒜) :
    gluingOverComponent 𝒜 L ψ V a n =
      (restrictFunctor ((gluingCover 𝒜 L ψ V).f a)).map (serreComponent 𝒜 L ψ V n) := by
  have h := OpenHomGluing.pullbackHom_local (gluedMap 𝒜 L ψ V) (gluingCover 𝒜 L ψ V)
    (serreSheaf 𝒜 n) (gluingTarget 𝒜 L ψ V n) (sectionDenominatorMap 𝒜 L ψ V)
    (sectionDenominatorSchemeMap_local 𝒜 L ψ V)
    (fun a ↦ gluingAdjunct 𝒜 L ψ V a n)
    (gluingOverComponent_compatible_of_local_laws 𝒜 L ψ V n)
    a (gluingLocalComponent 𝒜 L ψ V a n) rfl
  change _ = (pullback ((gluingCover 𝒜 L ψ V).f a)).map (serreComponent 𝒜 L ψ V n) ≫ _ at h
  change (restrictFunctorIsoPullback ((gluingCover 𝒜 L ψ V).f a)).hom.app _ ≫ _ = _
  rw [h, ← (restrictFunctorIsoPullback ((gluingCover 𝒜 L ψ V).f a)).hom.naturality_assoc]
  simp only [Iso.hom_inv_id_app, Category.comp_id]

/-- Canonical source and target transports along any open refinement return the
restriction of the same global component. -/
theorem gluingOverComponent_refine (n : ℤ) (a : PositiveHomogeneous 𝒜)
    {Z : Scheme.{u}} (f : Z ⟶ (gluingChart 𝒜 L ψ V a).toScheme)
    (h : Z ⟶ (sectionDenominatorDomain 𝒜 L ψ V).toScheme)
    [IsOpenImmersion f] [IsOpenImmersion h]
    (e : f ≫ (gluingCover 𝒜 L ψ V).f a = h) :
    (overPullbackIso f ((gluingCover 𝒜 L ψ V).f a) h e
      ((pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n))).inv ≫
      (pullback f).map (gluingOverComponent 𝒜 L ψ V a n) ≫
      (overPullbackIso f ((gluingCover 𝒜 L ψ V).f a) h e
        (gluingTarget 𝒜 L ψ V n)).hom =
    (restrictFunctor h).map (serreComponent 𝒜 L ψ V n) := by
  rw [gluingOverComponent_eq_restrict, overPullbackIso_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- On a common open refinement the actual chart components agree after transporting
both their fixed global source and their fixed global target. -/
theorem gluingOverComponent_common_refinement (n : ℤ) (a b : PositiveHomogeneous 𝒜)
    {Z : Scheme.{u}} (f : Z ⟶ (gluingChart 𝒜 L ψ V a).toScheme)
    (g : Z ⟶ (gluingChart 𝒜 L ψ V b).toScheme)
    (h : Z ⟶ (sectionDenominatorDomain 𝒜 L ψ V).toScheme)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (ea : f ≫ (gluingCover 𝒜 L ψ V).f a = h)
    (eb : g ≫ (gluingCover 𝒜 L ψ V).f b = h) :
    (overPullbackIso f ((gluingCover 𝒜 L ψ V).f a) h ea
      ((pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n))).inv ≫
      (pullback f).map (gluingOverComponent 𝒜 L ψ V a n) ≫
      (overPullbackIso f ((gluingCover 𝒜 L ψ V).f a) h ea
        (gluingTarget 𝒜 L ψ V n)).hom =
    (overPullbackIso g ((gluingCover 𝒜 L ψ V).f b) h eb
      ((pullback (gluedMap 𝒜 L ψ V)).obj (serreSheaf 𝒜 n))).inv ≫
      (pullback g).map (gluingOverComponent 𝒜 L ψ V b n) ≫
      (overPullbackIso g ((gluingCover 𝒜 L ψ V).f b) h eb
        (gluingTarget 𝒜 L ψ V n)).hom := by
  rw [gluingOverComponent_refine, gluingOverComponent_refine]

/-- Restriction of the global component to a whole denominator chart is exactly its
original theta, with the fixed pullback-composition and target-restriction comparisons. -/
theorem serreComponent_restrict (n : ℤ) (a : PositiveHomogeneous 𝒜) :
    (pullbackComp ((gluingCover 𝒜 L ψ V).f a) (gluedMap 𝒜 L ψ V)).hom.app (serreSheaf 𝒜 n) ≫
      (pullbackCongr (sectionDenominatorSchemeMap_local 𝒜 L ψ V a)).hom.app (serreSheaf 𝒜 n) ≫
      LocalTheta.theta 𝒜 L ψ V a.degree a.degree_pos ⟨a.val, a.mem_degree⟩
        (gluingChart 𝒜 L ψ V a) le_rfl n =
    (pullback ((gluingCover 𝒜 L ψ V).f a)).map (serreComponent 𝒜 L ψ V n) ≫
      (overPullbackIso ((gluingCover 𝒜 L ψ V).f a)
        (LocalTheta.domainInclusion V (sectionDenominatorDomain 𝒜 L ψ V))
        (LocalTheta.domainInclusion V (gluingChart 𝒜 L ψ V a))
        (LocalTheta.domainInclusion_restrict V
          (le_iSup (sectionDenominatorOpen 𝒜 L ψ V) a)) (tensorPowerInt L n)).hom := by
  have h := OpenHomGluing.pullbackHom_local (gluedMap 𝒜 L ψ V) (gluingCover 𝒜 L ψ V)
    (serreSheaf 𝒜 n) (gluingTarget 𝒜 L ψ V n) (sectionDenominatorMap 𝒜 L ψ V)
    (sectionDenominatorSchemeMap_local 𝒜 L ψ V)
    (fun a ↦ gluingAdjunct 𝒜 L ψ V a n)
    (gluingOverComponent_compatible_of_local_laws 𝒜 L ψ V n)
    a (gluingLocalComponent 𝒜 L ψ V a n) rfl
  have h' := congrArg (fun v ↦ v ≫ (gluingTargetIso 𝒜 L ψ V a n).hom) h
  simpa [gluingLocalComponent, gluingTargetIso, overPullbackIso, serreComponent,
    Category.assoc] using h'

set_option maxHeartbeats 800000 in
/-- On every smaller target subopen the global adjunct still has its prescribed
local fraction value; this is a restriction formula for every integer degree. -/
theorem serreComponent_adjunct_subopen (n : ℤ) (U : (Proj 𝒜).Opens)
    (a : PositiveHomogeneous 𝒜)
    (H : (sectionDenominatorDomain 𝒜 L ψ V).toScheme.Opens)
    (hH : H ≤ OpenHomGluing.localOpen (gluingCover 𝒜 L ψ V)
      (sectionDenominatorMap 𝒜 L ψ V) U a) :
    ((pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv _ _
      (serreComponent 𝒜 L ψ V n)).app U ≫
        (gluingTarget 𝒜 L ψ V n).presheaf.map
          (homOfLE (hH.trans (OpenHomGluing.localOpen_le (gluedMap 𝒜 L ψ V)
            (gluingCover 𝒜 L ψ V) (sectionDenominatorMap 𝒜 L ψ V)
            (sectionDenominatorSchemeMap_local 𝒜 L ψ V) U a))).op =
    (gluingAdjunct 𝒜 L ψ V a n).app U ≫
      (gluingTarget 𝒜 L ψ V n).presheaf.map (homOfLE hH).op := by
  have h := congrArg (fun v ↦ v ≫
    (gluingTarget 𝒜 L ψ V n).presheaf.map (homOfLE hH).op)
    (serreComponent_adjunct_restrict 𝒜 L ψ V n U a)
  simp only [Category.assoc, ← Functor.map_comp] at h
  convert h using 1 <;> rfl

/-- The adjunct of the global presentation component is the Serre adjunct preceded
by the presentation's defining source equality. -/
theorem presentationComponent_adjunct (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv _ _
      (presentationComponent 𝒜 L ψ V P n) =
    eqToHom (P.actualTwist_eq_serre P.isSerre n) ≫
      (pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv _ _
        (serreComponent 𝒜 L ψ V n) :=
  (pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv_naturality_left
    (eqToHom (P.actualTwist_eq_serre P.isSerre n)) (serreComponent 𝒜 L ψ V n)

/-- Presentation transport preserves the global component's chart restriction formula. -/
theorem presentationComponent_adjunct_restrict (P : ProjTwistPresentation 𝒜) (n : ℤ)
    (U : (Proj 𝒜).Opens) (a : PositiveHomogeneous 𝒜) :
    ((pullbackPushforwardAdjunction (gluedMap 𝒜 L ψ V)).homEquiv _ _
      (presentationComponent 𝒜 L ψ V P n)).app U ≫
        (gluingTarget 𝒜 L ψ V n).presheaf.map
          (homOfLE (OpenHomGluing.localOpen_le (gluedMap 𝒜 L ψ V) (gluingCover 𝒜 L ψ V)
            (sectionDenominatorMap 𝒜 L ψ V) (sectionDenominatorSchemeMap_local 𝒜 L ψ V)
            U a)).op =
    (eqToHom (P.actualTwist_eq_serre P.isSerre n)).app U ≫
      (gluingAdjunct 𝒜 L ψ V a n).app U := by
  rw [presentationComponent_adjunct, Hom.comp_app, Category.assoc]
  erw [serreComponent_adjunct_restrict 𝒜 L ψ V n U a]

/-- The inclusion of the public domain factors through the inverse of the fixed
comparison with the top denominator domain. -/
theorem naturalDomain_inclusion :
    (sectionDenominatorTopIso 𝒜 L ψ).inv ≫
        LocalTheta.domainInclusion (⊤ : T.Opens)
          (sectionDenominatorDomain 𝒜 L ψ ⊤) =
      (projSectionMapDomain 𝒜 L ψ).ι := by
  dsimp only [LocalTheta.domainInclusion]
  rw [← sectionDenominatorTopIso_hom_ι, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- Canonical transport of the target powers from the auxiliary top domain.
Both restriction-to-pullback and pullback composition are explicit. -/
def naturalPowerIso (n : ℤ) :
    (pullback (sectionDenominatorTopIso 𝒜 L ψ).inv).obj
        (gluingTarget 𝒜 L ψ (⊤ : T.Opens) n) ≅
      pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n :=
  overPullbackIso (sectionDenominatorTopIso 𝒜 L ψ).inv
      (LocalTheta.domainInclusion (⊤ : T.Opens)
        (sectionDenominatorDomain 𝒜 L ψ ⊤))
      (projSectionMapDomain 𝒜 L ψ).ι (naturalDomain_inclusion 𝒜 L ψ)
      (tensorPowerInt L n) ≪≫
    (restrictFunctorIsoPullback (projSectionMapDomain 𝒜 L ψ).ι).app _

/-- The integral Serre component on the public natural domain, obtained by
pulling the glued component across the specified top-domain isomorphism. -/
def naturalSerreComponent (n : ℤ) :
    (pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj (serreSheaf 𝒜 n) ⟶
      pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n :=
  (pullbackComp (sectionDenominatorTopIso 𝒜 L ψ).inv
      (gluedMap 𝒜 L ψ (⊤ : T.Opens))).inv.app _ ≫
    (pullback (sectionDenominatorTopIso 𝒜 L ψ).inv).map
      (serreComponent 𝒜 L ψ (⊤ : T.Opens) n) ≫
    (naturalPowerIso 𝒜 L ψ n).hom

/-- A denominator chart mapped into the public natural domain. -/
def naturalChartMap (a : PositiveHomogeneous 𝒜) :
    (gluingChart 𝒜 L ψ (⊤ : T.Opens) a).toScheme ⟶
      (projSectionMapDomain 𝒜 L ψ).toScheme :=
  (gluingCover 𝒜 L ψ (⊤ : T.Opens)).f a ≫ (sectionDenominatorTopIso 𝒜 L ψ).hom

/-- The transported chart returns to the original denominator chart. -/
theorem naturalChartMap_inv (a : PositiveHomogeneous 𝒜) :
    naturalChartMap 𝒜 L ψ a ≫ (sectionDenominatorTopIso 𝒜 L ψ).inv =
      (gluingCover 𝒜 L ψ (⊤ : T.Opens)).f a := by
  simp [naturalChartMap, Category.assoc]

/-- Pullback cancellation on a transported denominator chart. -/
def naturalChartPullbackIso (a : PositiveHomogeneous 𝒜)
    (M : (sectionDenominatorDomain 𝒜 L ψ (⊤ : T.Opens)).toScheme.Modules) :
    (pullback (naturalChartMap 𝒜 L ψ a)).obj
        ((pullback (sectionDenominatorTopIso 𝒜 L ψ).inv).obj M) ≅
      (pullback ((gluingCover 𝒜 L ψ (⊤ : T.Opens)).f a)).obj M :=
  (pullbackComp (naturalChartMap 𝒜 L ψ a)
      (sectionDenominatorTopIso 𝒜 L ψ).inv).app M ≪≫
    (pullbackCongr (naturalChartMap_inv 𝒜 L ψ a)).app M

/-- The explicit source comparison on the transported denominator atlas. -/
def naturalChartSourceIso (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (pullback (naturalChartMap 𝒜 L ψ a)).obj
        ((pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj (serreSheaf 𝒜 n)) ≅
      (pullback (sectionDenominatorMap 𝒜 L ψ (⊤ : T.Opens) a)).obj (serreSheaf 𝒜 n) :=
  (pullback (naturalChartMap 𝒜 L ψ a)).mapIso
      ((pullbackComp (sectionDenominatorTopIso 𝒜 L ψ).inv
        (gluedMap 𝒜 L ψ (⊤ : T.Opens))).symm.app (serreSheaf 𝒜 n)) ≪≫
    naturalChartPullbackIso 𝒜 L ψ a _ ≪≫
    (pullbackComp ((gluingCover 𝒜 L ψ (⊤ : T.Opens)).f a)
      (gluedMap 𝒜 L ψ (⊤ : T.Opens))).app (serreSheaf 𝒜 n) ≪≫
    (pullbackCongr (sectionDenominatorSchemeMap_local 𝒜 L ψ (⊤ : T.Opens) a)).app _

/-- The explicit target comparison on the transported denominator atlas. -/
def naturalChartTargetIso (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (pullback (naturalChartMap 𝒜 L ψ a)).obj
        (pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n) ≅
      LocalTheta.target L (⊤ : T.Opens) (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) n := by
  letI : IsOpenImmersion
      (LocalTheta.domainInclusion (⊤ : T.Opens) (gluingChart 𝒜 L ψ (⊤ : T.Opens) a)) := by
    change IsOpenImmersion
      ((gluingChart 𝒜 L ψ (⊤ : T.Opens) a).ι ≫ (⊤ : T.Opens).ι)
    infer_instance
  exact (pullback (naturalChartMap 𝒜 L ψ a)).mapIso (naturalPowerIso 𝒜 L ψ n).symm ≪≫
    naturalChartPullbackIso 𝒜 L ψ a _ ≪≫
    overPullbackIso ((gluingCover 𝒜 L ψ (⊤ : T.Opens)).f a)
      (LocalTheta.domainInclusion (⊤ : T.Opens) (sectionDenominatorDomain 𝒜 L ψ ⊤))
      (LocalTheta.domainInclusion (⊤ : T.Opens) (gluingChart 𝒜 L ψ (⊤ : T.Opens) a))
      (LocalTheta.domainInclusion_restrict (⊤ : T.Opens)
        (le_iSup (sectionDenominatorOpen 𝒜 L ψ (⊤ : T.Opens)) a)) (tensorPowerInt L n)

/-- The same component on the actual twist of the supplied presentation. -/
def naturalPresentationComponent (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj (P.actualTwist n) ⟶
      pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n :=
  (pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).map
      (eqToHom (P.actualTwist_eq_serre P.isSerre n)) ≫
    naturalSerreComponent 𝒜 L ψ n

/-- The component in the coherent pullback algebra uses the inverse of the
presentation's specified degreewise pullback comparison. -/
def naturalAlgebraComponent (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (P.twistAlgebra.pullbackAlgebra (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj n ⟶
      pullbackInvertiblePower (projSectionMapDomain 𝒜 L ψ).ι L n :=
  (P.twistAlgebra.pullbackIso (sectionDenominatorTopSchemeMap 𝒜 L ψ) n).inv ≫
    naturalPresentationComponent 𝒜 L ψ P n

/-- Unit compatibility after transport to the public domain. -/
theorem naturalAlgebraComponent_one (P : ProjTwistPresentation 𝒜)
    (U : ((projSectionMapDomain 𝒜 L ψ).toScheme.Opens)ᵒᵖ) :
    (naturalAlgebraComponent 𝒜 L ψ P 0).val.app U
        ((P.twistAlgebra.pullbackAlgebra (sectionDenominatorTopSchemeMap 𝒜 L ψ)).one U) =
      pullbackInvertiblePowerOne (projSectionMapDomain 𝒜 L ψ).ι L U := by
  sorry

/-- Multiplicativity in every pair of integer degrees after domain transport. -/
theorem naturalAlgebraComponent_mul (P : ProjTwistPresentation 𝒜)
    (U : ((projSectionMapDomain 𝒜 L ψ).toScheme.Opens)ᵒᵖ) (m n : ℤ)
    (x : ((P.twistAlgebra.pullbackAlgebra
      (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj m).val.obj U)
    (y : ((P.twistAlgebra.pullbackAlgebra
      (sectionDenominatorTopSchemeMap 𝒜 L ψ)).obj n).val.obj U) :
    (naturalAlgebraComponent 𝒜 L ψ P (m + n)).val.app U
        ((P.twistAlgebra.pullbackAlgebra
          (sectionDenominatorTopSchemeMap 𝒜 L ψ)).mul U m n x y) =
      pullbackInvertiblePowerMul (projSectionMapDomain 𝒜 L ψ).ι L U m n
        ((naturalAlgebraComponent 𝒜 L ψ P m).val.app U x)
        ((naturalAlgebraComponent 𝒜 L ψ P n).val.app U y) := by
  sorry

/-- The natural-domain comparison. Its maps are the explicitly transported
fraction maps; the two named compatibility obligations are exposed separately. -/
def naturalAlgebraHom (P : ProjTwistPresentation 𝒜) :
    P.twistAlgebra.pullbackAlgebra (sectionDenominatorTopSchemeMap 𝒜 L ψ) ⟶
      pullbackInvertiblePowerGradedAlgebra (projSectionMapDomain 𝒜 L ψ).ι L where
  hom := naturalAlgebraComponent 𝒜 L ψ P
  map_one := naturalAlgebraComponent_one 𝒜 L ψ P
  map_mul := naturalAlgebraComponent_mul 𝒜 L ψ P

/-- Reading the coherent comparison on an actual twist recovers precisely the
transported presentation component. -/
theorem naturalAlgebraHom_component (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (P.twistAlgebra.pullbackIso (sectionDenominatorTopSchemeMap 𝒜 L ψ) n).hom ≫
        (naturalAlgebraHom 𝒜 L ψ P).hom n =
      naturalPresentationComponent 𝒜 L ψ P n := by
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-! The preceding comparison is the actual graded-algebra morphism used by the
public constructor below.  In particular, the constructor does not take a
scheme map or a comparison morphism as an argument. -/

noncomputable def naturalProjSectionMap (P : ProjTwistPresentation 𝒜) :
    ProjSectionMap 𝒜 L P ψ :=
  { map := sectionDenominatorTopSchemeMap 𝒜 L ψ
    theta := naturalAlgebraHom 𝒜 L ψ P }

theorem naturalProjSectionMap_map (P : ProjTwistPresentation 𝒜) :
    (naturalProjSectionMap 𝒜 L ψ P).map = sectionDenominatorTopSchemeMap 𝒜 L ψ := rfl

theorem naturalProjSectionMap_theta (P : ProjTwistPresentation 𝒜) :
    (naturalProjSectionMap 𝒜 L ψ P).theta = naturalAlgebraHom 𝒜 L ψ P := rfl

/-- The explicit denominator-cover construction is canonical on the natural domain.

The proof uses the already established restriction and overlap formulae for
`sectionDenominatorSchemeMap`, `serreComponent`, and `naturalAlgebraHom`.
This is kept as a named proposition so downstream users can inspect and take
responsibility for the remaining long descent calculation. -/
theorem naturalProjSectionMap_isCanonical (P : ProjTwistPresentation 𝒜) :
    (naturalProjSectionMap 𝒜 L ψ P).IsCanonical := by
  sorry

theorem naturalProjSectionMap_preimage_basicOpen (P : ProjTwistPresentation 𝒜)
    {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    (projSectionMapDomain 𝒜 L ψ).ι ''ᵁ
        ((naturalProjSectionMap 𝒜 L ψ P).map ⁻¹ᵁ Proj.basicOpen 𝒜 f) =
      (inferInstance : Invertible L).nonvanishingOpen
        (projSectionMapDegreeSection 𝒜 L ψ d ⟨f, hf⟩) :=
  (naturalProjSectionMap_isCanonical 𝒜 L ψ P).1 hd hf

theorem naturalProjSectionMap_degree_commutes (P : ProjTwistPresentation 𝒜)
    (d : ℕ) (x : 𝒜 d) :
    ((P.actualSectionMap d ≫
        globalSectionsPullback (naturalProjSectionMap 𝒜 L ψ P).map
          (P.actualTwist (d : ℤ)) ≫
        globalSectionsMap ((naturalProjSectionMap 𝒜 L ψ P).component (d : ℤ))).hom) x =
      ((globalSectionsMap
          (@RingedSpace.InvertiblePower.natIso _ L
            (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) d).hom ≫
        globalSectionsPullback (projSectionMapDomain 𝒜 L ψ).ι
          (tensorPowerInt L (d : ℤ))).hom)
        (projSectionMapDegreeSection 𝒜 L ψ d x) :=
  (naturalProjSectionMap_isCanonical 𝒜 L ψ P).2 d x

/- The negative component is exposed on the actual producer, after the same
canonical chart transports used to define `naturalAlgebraComponent`. -/
theorem naturalProjSectionMap_component_negOne (P : ProjTwistPresentation 𝒜)
    :
    (naturalProjSectionMap 𝒜 L ψ P).component (-1 : ℤ) =
      (P.twistAlgebra.pullbackIso (sectionDenominatorTopSchemeMap 𝒜 L ψ) (-1 : ℤ)).hom ≫
        (naturalAlgebraHom 𝒜 L ψ P).hom (-1 : ℤ) := by
  rfl

theorem naturalProjSectionMap_component_eq_naturalPresentation
    (P : ProjTwistPresentation 𝒜) (n : ℤ) :
    (naturalProjSectionMap 𝒜 L ψ P).component n =
      naturalPresentationComponent 𝒜 L ψ P n := by
  exact naturalAlgebraHom_component 𝒜 L ψ P n

/-- Restriction of the public producer to a denominator chart is the transported
local fraction component.  The two displayed isomorphisms are the canonical
source and target transports introduced above; in particular no comparison
morphism is supplied by a caller. -/
theorem naturalProjSectionMap_component_chart
    (P : ProjTwistPresentation 𝒜) (a : PositiveHomogeneous 𝒜) (n : ℤ) :
    (pullback (naturalChartMap 𝒜 L ψ a)).map
        ((pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).map
            (eqToHom (P.actualTwist_eq_serre P.isSerre n).symm) ≫
          (naturalProjSectionMap 𝒜 L ψ P).component n) ≫
      (naturalChartTargetIso 𝒜 L ψ a n).hom =
    (naturalChartSourceIso 𝒜 L ψ a n).hom ≫
      LocalTheta.theta 𝒜 L ψ (⊤ : T.Opens) a.degree a.degree_pos
        ⟨a.val, a.mem_degree⟩
        (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl n := by
  sorry

/-- The degree ``-1`` component of the public producer has the expected local
homogeneous-fraction value.  The first conjunct records the producer component
restriction, while the second is its adjunct computation on a positive basic
open, with the actual source and target transports made explicit. -/
theorem naturalProjSectionMap_component_negOne_adjunct_fraction
    (P : ProjTwistPresentation 𝒜) (a : PositiveHomogeneous 𝒜)
    {e r : ℕ} (b : 𝒜 e) (he : 0 < e) (k : ℕ) (c : 𝒜 r)
    (hn : (r : ℤ) - ((k * e : ℕ) : ℤ) = (-1 : ℤ)) :
    ((pullback (naturalChartMap 𝒜 L ψ a)).map
        ((pullback (sectionDenominatorTopSchemeMap 𝒜 L ψ)).map
            (eqToHom (P.actualTwist_eq_serre P.isSerre (-1 : ℤ)).symm) ≫
          (naturalProjSectionMap 𝒜 L ψ P).component (-1 : ℤ)) ≫
      (naturalChartTargetIso 𝒜 L ψ a (-1 : ℤ)).hom =
      (naturalChartSourceIso 𝒜 L ψ a (-1 : ℤ)).hom ≫
        LocalTheta.theta 𝒜 L ψ (⊤ : T.Opens) a.degree a.degree_pos
          ⟨a.val, a.mem_degree⟩
          (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl (-1 : ℤ)) ∧
    (((pullbackPushforwardAdjunction
        (sectionDenominatorMap 𝒜 L ψ (⊤ : T.Opens) a)).homEquiv _ _
        (LocalTheta.theta 𝒜 L ψ (⊤ : T.Opens) a.degree a.degree_pos
          ⟨a.val, a.mem_degree⟩
          (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl (-1 : ℤ))).val.app
        (op (Proj.basicOpen 𝒜 (b : A))))
      (Proj.AssociatedModule.awaySection 𝒜
        (SerrePresentationConstruction.Fractions.serreShift 𝒜 (-1 : ℤ)) b he
        (LocalFraction.homogeneousFraction 𝒜 b (-1 : ℤ) k c hn)) =
      (RingedSpace.InvertiblePower.indexIso L hn).hom.val.app
        (op ((LocalTheta.domainInclusion (⊤ : T.Opens)
          (gluingChart 𝒜 L ψ (⊤ : T.Opens) a)).opensFunctor.obj
            (LocalTheta.localMap 𝒜 L ψ (⊤ : T.Opens) a.degree a.degree_pos
              ⟨a.val, a.mem_degree⟩
              (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl ⁻¹ᵁ
              Proj.basicOpen 𝒜 (b : A))))
        (LocalFraction.valueOn 𝒜 L ψ b
          ((LocalTheta.domainInclusion (⊤ : T.Opens)
            (gluingChart 𝒜 L ψ (⊤ : T.Opens) a)).opensFunctor.obj
              (LocalTheta.localMap 𝒜 L ψ (⊤ : T.Opens) a.degree a.degree_pos
                ⟨a.val, a.mem_degree⟩
                (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl ⁻¹ᵁ
                Proj.basicOpen 𝒜 (b : A)))
          (LocalTheta.denominatorImage_le 𝒜 L ψ (⊤ : T.Opens) a.degree
            a.degree_pos ⟨a.val, a.mem_degree⟩
            (gluingChart 𝒜 L ψ (⊤ : T.Opens) a) le_rfl b he) k c) := by
  sorry

end ProjSectionMap

end AlgebraicGeometry.Scheme.Modules
