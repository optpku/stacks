module

public import ReasLib.CategoryTheory.Abelian.Extension.BaerSum
public import ReasLib.CategoryTheory.Abelian.Extension.Classification
public import ReasLib.CategoryTheory.Abelian.Extension.Ext
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension.IsoClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension.Trivial
import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Exact

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian (Ext)
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace ModuleExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}}

/-- Restriction along a splitting preserves the zero composite after endpoint transport. -/
theorem restrictScalarsExtension_zero (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    ((restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl) ≫
      ((restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom) = 0 := by
  calc
    _ = (restrictEndpointIso π σ hσ K).inv ≫
        (restrictionAlong σ).map (E.incl ≫ E.proj) ≫
        (restrictEndpointIso π σ hσ F).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = 0 := by rw [E.zero, Functor.map_zero, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a splitting yields a short exact sequence with the original endpoints. -/
theorem restrictScalarsExtension_shortExact (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    (ShortComplex.mk
      ((restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl)
      ((restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom)
      (restrictScalarsExtension_zero π σ hσ E)).ShortExact := by
  letI : PreservesFiniteColimits (restrictionAlong σ) :=
    SheafOfModules.restrictScalars_preservesFiniteColimits_of_sheafification (ringSheafMap σ)
  let e : (E.toShortComplex.map (restrictionAlong σ)) ≅
      ShortComplex.mk
        ((restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl)
        ((restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom)
        (restrictScalarsExtension_zero π σ hσ E) :=
    ShortComplex.isoMk (restrictEndpointIso π σ hσ K) (Iso.refl _)
      (restrictEndpointIso π σ hσ F)
      (by
        change (restrictEndpointIso π σ hσ K).hom ≫
            ((restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl) =
          (restrictionAlong σ).map E.incl ≫ 𝟙 ((restrictionAlong σ).obj E.module)
        rw [Iso.hom_inv_id_assoc, Category.comp_id])
      (by
        change 𝟙 ((restrictionAlong σ).obj E.module) ≫
            ((restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom) =
          (restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom
        rw [Category.id_comp])
  exact ShortComplex.shortExact_of_iso e (E.shortExact.map_of_exact (restrictionAlong σ))

/-- Restriction of scalars along a trivialization turns an mixed-scalar extension into
an 𝒪-module extension of ℱ by 𝒦, after identifying the endpoints via σ ≫ π = 𝟙 𝒪. -/
noncomputable def restrictScalarsExtension (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    CategoryTheory.Extension K F where
  E := (restrictionAlong σ).obj E.module
  f := (restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl
  g := (restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom
  zero := restrictScalarsExtension_zero π σ hσ E
  shortExact := restrictScalarsExtension_shortExact π σ hσ E

/-- The left endpoint map of `restrictScalarsExtension` is restriction along σ of the
mixed-scalar inclusion, compared by the endpoint identification. -/
theorem restrictScalarsExtension_f (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    (restrictScalarsExtension π σ hσ E).f =
      (restrictEndpointIso π σ hσ K).inv ≫ (restrictionAlong σ).map E.incl := rfl

/-- The right endpoint map of `restrictScalarsExtension` is restriction along σ of the
mixed-scalar projection, compared by the endpoint identification. -/
theorem restrictScalarsExtension_g (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    (restrictScalarsExtension π σ hσ E).g =
      (restrictionAlong σ).map E.proj ≫ (restrictEndpointIso π σ hσ F).hom := rfl

/-- The 𝒪-module extension class of an extension, obtained by restriction of scalars
along the trivialization. -/
noncomputable def extensionClass (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    ExtensionClass K F :=
  Quotient.mk (isIsomorphicSetoid (CategoryTheory.Extension K F))
    (restrictScalarsExtension π σ hσ E)

/-- The 𝒪-module extension class computes on the restricted mixed-scalar sequence. -/
theorem extensionClass_mk (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    extensionClass π σ hσ E =
      Quotient.mk (isIsomorphicSetoid (CategoryTheory.Extension K F))
        (restrictScalarsExtension π σ hσ E) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic extensions determine the same 𝒪-module extension class along a
trivialization. -/
theorem extensionClass_congr (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    {E E' : ModuleExtension hπ.isSquareZero F K c}
    (h : isomorphicSetoid c E E') :
    extensionClass π σ hσ E = extensionClass π σ hσ E' := by
  obtain ⟨e⟩ := h
  let mapHom {D D' : ModuleExtension hπ.isSquareZero F K c}
      (f : toFixedEndpoint D ⟶ toFixedEndpoint D') :
      restrictScalarsExtension π σ hσ D ⟶ restrictScalarsExtension π σ hσ D' :=
    { hom := (restrictionAlong σ).map f.hom
      comm_f := by
        change (_ ≫ _) ≫ _ = _ ≫ _
        rw [Category.assoc, ← Functor.map_comp]
        exact congrArg (fun k ↦ (restrictEndpointIso π σ hσ K).inv ≫
          (restrictionAlong σ).map k) f.comm_f
      comm_g := by
        change _ ≫ (_ ≫ _) = _ ≫ _
        rw [← Category.assoc, ← Functor.map_comp]
        exact congrArg (fun k ↦ (restrictionAlong σ).map k ≫
          (restrictEndpointIso π σ hσ F).hom) f.comm_g }
  apply Quotient.sound
  refine ⟨{
    hom := mapHom e.hom
    inv := mapHom e.inv
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩
  · apply CategoryTheory.Extension.Hom.ext
    change (restrictionAlong σ).map e.hom.hom ≫ (restrictionAlong σ).map e.inv.hom =
      𝟙 ((restrictionAlong σ).obj E.module)
    rw [← Functor.map_comp]
    have he : e.hom.hom ≫ e.inv.hom = 𝟙 E.module :=
      congrArg (fun f ↦ f.hom) e.hom_inv_id
    exact (congrArg (fun k ↦ (restrictionAlong σ).map k) he).trans
      ((restrictionAlong σ).map_id E.module)
  · apply CategoryTheory.Extension.Hom.ext
    change (restrictionAlong σ).map e.inv.hom ≫ (restrictionAlong σ).map e.hom.hom =
      𝟙 ((restrictionAlong σ).obj E'.module)
    rw [← Functor.map_comp]
    have he : e.inv.hom ≫ e.hom.hom = 𝟙 E'.module :=
      congrArg (fun f ↦ f.hom) e.inv_hom_id
    exact (congrArg (fun k ↦ (restrictionAlong σ).map k) he).trans
      ((restrictionAlong σ).map_id E'.module)

/-- The 𝒪-module extension class of an isomorphism class of extensions with prescribed
infinitesimal map. -/
noncomputable def isoClassExtensionClass (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K} (E : IsoClass c) :
    ExtensionClass K F :=
  Quotient.lift (extensionClass π σ hσ) (fun _ _ h ↦ extensionClass_congr π σ hσ h) E

/-- The isomorphism-class extension class computes on representatives. -/
theorem isoClassExtensionClass_mk (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    isoClassExtensionClass π σ hσ (Quotient.mk (isomorphicSetoid c) E) =
      extensionClass π σ hσ E := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A retraction of the first summand after applying an additive functor gives a map
from the image of the Baer sum to the second extension. -/
private theorem baerSum_map_hom_of_retraction
    {D : Type*} [Category D] [Abelian D]
    {D' : Type*} [Category D'] [Abelian D']
    (G : D ⥤ D') [G.Additive] [PreservesFiniteColimits G]
    {A B : D} {A' B' : D'} (S T : CategoryTheory.Extension A B)
    (U : CategoryTheory.Extension A' B') (a : G.obj A ⟶ A') (b : G.obj B ⟶ B')
    (r : G.obj S.E ⟶ A') (hr : G.map S.f ≫ r = a)
    (t : G.obj T.E ⟶ U.E) (htf : G.map T.f ≫ t = a ≫ U.f)
    (htg : t ≫ U.g = G.map T.g ≫ b) :
    ∃ m : G.obj (CategoryTheory.Extension.baerSum S T).E ⟶ U.E,
      G.map (CategoryTheory.Extension.baerSum S T).f ≫ m = a ≫ U.f ∧
      m ≫ U.g = G.map (CategoryTheory.Extension.baerSum S T).g ≫ b := by
  let V := CategoryTheory.Extension.biprodExtension S T
  let d : B ⟶ B ⊞ B := biprod.lift (𝟙 B) (𝟙 B)
  let P := CategoryTheory.Extension.pullback d V
  let s : A ⊞ A ⟶ A := biprod.desc (𝟙 A) (𝟙 A)
  let q₁ : P.E ⟶ S.E := pullback.snd d V.g ≫ biprod.fst
  let q₂ : P.E ⟶ T.E := pullback.snd d V.g ≫ biprod.snd
  have hq₁ : P.f ≫ q₁ = biprod.fst ≫ S.f := by
    dsimp only [q₁, P, CategoryTheory.Extension.pullback]
    rw [← Category.assoc, CategoryTheory.Extension.pullbackInclusion_comp_snd]
    dsimp only [V, CategoryTheory.Extension.biprodExtension]
    simp
  have hq₂ : P.f ≫ q₂ = biprod.snd ≫ T.f := by
    dsimp only [q₂, P, CategoryTheory.Extension.pullback]
    rw [← Category.assoc, CategoryTheory.Extension.pullbackInclusion_comp_snd]
    dsimp only [V, CategoryTheory.Extension.biprodExtension]
    simp
  have hqg : q₂ ≫ T.g = P.g := by
    have h := congrArg (fun k => k ≫ (biprod.snd : B ⊞ B ⟶ B))
      (pullback.condition (f := d) (g := V.g))
    simpa [q₂, P, CategoryTheory.Extension.pullback, V, CategoryTheory.Extension.biprodExtension, d, Category.assoc] using h.symm
  let k : G.obj P.E ⟶ U.E := G.map q₁ ≫ r ≫ U.f + G.map q₂ ≫ t
  have hk : G.map P.f ≫ k = G.map s ≫ a ≫ U.f := by
    dsimp only [k]
    simp only [Preadditive.comp_add, ← Functor.map_comp_assoc, hq₁, hq₂]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% hr, htf]
    have hs : s = (biprod.fst : A ⊞ A ⟶ A) + biprod.snd := by
      ext <;> simp [s]
    rw [hs, G.map_add]
    simp only [Preadditive.add_comp]
  let hp := G.map_isPushout (IsPushout.of_hasPushout s P.f)
  let m : G.obj (CategoryTheory.Extension.baerSum S T).E ⟶ U.E :=
    hp.desc (a ≫ U.f) k hk.symm
  refine ⟨m, hp.inl_desc _ _ _, ?_⟩
  apply hp.hom_ext
  · change G.map (pushout.inl s P.f) ≫ m ≫ U.g = _
    rw [hp.inl_desc_assoc]
    simp only [Category.assoc, U.zero, comp_zero]
    change 0 = G.map (pushout.inl s P.f) ≫ G.map
      (CategoryTheory.Extension.pushoutProjection s P) ≫ b
    rw [← G.map_comp_assoc, CategoryTheory.Extension.pushoutInl_comp_projection,
      G.map_zero, zero_comp]
  · change G.map (pushout.inr s P.f) ≫ m ≫ U.g = _
    rw [hp.inr_desc_assoc]
    change k ≫ U.g = G.map (pushout.inr s P.f) ≫ G.map
      (CategoryTheory.Extension.pushoutProjection s P) ≫ b
    rw [← G.map_comp_assoc, CategoryTheory.Extension.pushoutInr_comp_projection]
    dsimp only [k]
    simp only [Preadditive.add_comp, Category.assoc, U.zero, comp_zero, zero_add, htg]
    rw [← G.map_comp_assoc, hqg]

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint identifications along a trivialization are natural in the module. -/
private theorem restrictEndpointIso_naturality (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {M N : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪} (f : M ⟶ N) :
    (restrictionAlong σ).map ((restrictionAlong π).map f) ≫
        (restrictEndpointIso π σ hσ N).hom =
      (restrictEndpointIso π σ hσ M).hom ≫ f := by
  let e : restrictionAlong π ⋙ restrictionAlong σ ≅ 𝟭 _ :=
    (restrictionAlongCompIso σ π).symm ≪≫
      eqToIso (congrArg (fun t ↦ restrictionAlong t) hσ) ≪≫
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 𝒪))
        ((sheafCompose J (forget₂ CommRingCat.{max u v} RingCat.{max u v})).map_id 𝒪)).symm
  have he (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
      e.hom.app M = (restrictEndpointIso π σ hσ M).hom := by
    simp only [e, restrictEndpointIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Iso.app_hom, Iso.app_inv, eqToIso.hom,
      eqToHom_app, SheafOfModules.Restriction.idIso'_inv_app]
  simpa only [he, Functor.comp_map, Functor.id_map] using e.hom.naturality f

/-- The kernel coordinate of a scalar in the chosen splitting is zero. -/
private theorem splittingHomSnd_trivialization (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    (U : Cᵒᵖ) (r : (ringSheaf J 𝒪).obj.obj U) :
    SheafOfModules.RingedSite.TrivSqZeroExt.splittingHomSnd π σ hσ U (σ.hom.app U r) = 0 := by
  apply KernelIdeal.ιApp_injective π U
  rw [SheafOfModules.RingedSite.TrivSqZeroExt.splittingHomSnd_ιApp]
  have h : π.hom.app U (σ.hom.app U r) = r :=
    congrArg (fun f : 𝒪 ⟶ 𝒪 => f.hom.app U r) hσ
  rw [h, sub_self]
  exact (((KernelIdeal.ι π).val.app U).hom.map_zero).symm

set_option backward.isDefEq.respectTransparency false in
/-- Along the chosen splitting, the deformed action equals the undeformed action. -/
private theorem trivialSMul_trivialization (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) (U : Cᵒᵖ)
    (r : (ringSheaf J 𝒪).obj.obj U) (m : (biprodRestrict π F K).val.obj U) :
    trivialSMul π σ hσ c U (σ.hom.app U r) m = σ.hom.app U r • m := by
  have hz : splittingIdealSection π σ hσ U (σ.hom.app U r) = 0 := by
    simp [splittingIdealSection, splittingHomSnd_trivialization]
  have ht : tensorSection 𝒪 U (0 : (ideal π).val.obj U)
      (((biprodSnd π F K).val.app U).hom m) = 0 := by
    rw [← tensorSectionLinear_apply, map_zero]
    rfl
  simp only [trivialSMul, correction, hz, ht, map_zero, add_zero]

/-- Restriction along the splitting gives the trivial extension its biproduct retraction. -/
private theorem restrictScalarsTrivialExtension_retraction (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    ∃ r : (restrictionAlong σ).obj (trivialExtension π σ hσ c).module ⟶ K,
      (restrictionAlong σ).map (trivialExtension π σ hσ c).incl ≫ r =
        (restrictEndpointIso π σ hσ K).hom := by
  let m : (restrictionAlong σ).obj (trivialModule π σ hσ c) ⟶
      (restrictionAlong σ).obj (biprodRestrict π F K) :=
    { val := PresheafOfModules.homMk (𝟙 _) (by
        intro U r m
        exact trivialSMul_trivialization π σ hσ c U r m) }
  refine ⟨m ≫ (restrictionAlong σ).map (biprod.fst) ≫
    (restrictEndpointIso π σ hσ K).hom, ?_⟩
  have hi : (restrictionAlong σ).map (trivialExtension π σ hσ c).incl ≫ m =
      (restrictionAlong σ).map (biprodInl π F K) := by
    apply SheafOfModules.hom_ext
    ext U x
    rfl
  rw [← Category.assoc, ← Category.assoc, hi, ← Functor.map_comp]
  simp [biprodInl]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a translate of the trivial extension recovers the translating class. -/
private theorem isoClassExtensionClass_vadd_trivial (π : 𝒪' ⟶ 𝒪) [hπ : IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) (ξ : ExtensionClass K F) :
    isoClassExtensionClass π σ hσ
      (vadd ξ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c))) = ξ := by
  induction ξ using Quotient.inductionOn with
  | h ξ =>
    let G := restrictionAlong σ
    let S := trivialExtension π σ hσ c
    letI : PreservesFiniteColimits G :=
      SheafOfModules.restrictScalars_preservesFiniteColimits_of_sheafification (ringSheafMap σ)
    obtain ⟨r, hr⟩ := restrictScalarsTrivialExtension_retraction π σ hσ c
    obtain ⟨m, hf, hg⟩ := baerSum_map_hom_of_retraction G
      (toFixedEndpoint S) (restrictExtension ξ) ξ
      (restrictEndpointIso π σ hσ K).hom (restrictEndpointIso π σ hσ F).hom
      r hr (restrictEndpointIso π σ hσ ξ.E).hom
      (restrictEndpointIso_naturality π σ hσ ξ.f)
      (restrictEndpointIso_naturality π σ hσ ξ.g).symm
    change (Quotient.mk (isIsomorphicSetoid (CategoryTheory.Extension K F))
      (restrictScalarsExtension π σ hσ (vaddExtension ξ S)) : ExtensionClass K F) =
        Quotient.mk _ ξ
    apply ExtensionClass.mk_eq_mk_of_hom
    refine { hom := m, comm_f := ?_, comm_g := ?_ }
    · change ((restrictEndpointIso π σ hσ K).inv ≫
        G.map (CategoryTheory.Extension.baerSum (toFixedEndpoint S)
          (restrictExtension ξ)).f) ≫ m = ξ.f
      rw [Category.assoc, hf, Iso.inv_hom_id_assoc]
    · exact hg


/-- Baer translation of the trivial extension inverts restriction to extension classes. -/
theorem isoClassExtensionClass_leftInverse (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    Function.LeftInverse
      (fun ξ ↦ vadd ξ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)))
      (isoClassExtensionClass π σ hσ : IsoClass c → ExtensionClass K F) := by
  intro E
  obtain ⟨ξ, hξ, _⟩ := existsUnique_vadd ⟨trivialExtension π σ hσ c⟩
    (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)) E
  rw [← hξ, isoClassExtensionClass_vadd_trivial]


/-- Restricting a Baer translate of the trivial extension recovers the translating class. -/
theorem isoClassExtensionClass_rightInverse (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    Function.RightInverse
      (fun ξ ↦ vadd ξ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)))
      (isoClassExtensionClass π σ hσ : IsoClass c → ExtensionClass K F) := by
  let E₀ : IsoClass c := Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)
  have hinj : Function.Injective (fun ξ : ExtensionClass K F ↦ vadd ξ E₀) := by
    intro ξ η h
    obtain ⟨ζ, _, hζ⟩ := existsUnique_vadd ⟨trivialExtension π σ hσ c⟩ E₀ (vadd η E₀)
    exact (hζ ξ h).trans (hζ η rfl).symm
  intro ξ
  apply hinj
  exact isoClassExtensionClass_leftInverse π σ hσ c (vadd ξ E₀)

/-- The principal-homogeneous-space chart sending an isomorphism class to its 𝒪-module
extension class along σ, with inverse the Baer translate of the trivial extension. -/
noncomputable def isoClassExtensionClassEquiv (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    IsoClass c ≃ ExtensionClass K F where
  toFun := isoClassExtensionClass π σ hσ
  invFun ξ := vadd ξ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c))
  left_inv := isoClassExtensionClass_leftInverse π σ hσ c
  right_inv := isoClassExtensionClass_rightInverse π σ hσ c

/-- The PHS chart computes as `isoClassExtensionClass` on the forward map. -/
theorem isoClassExtensionClassEquiv_apply (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) (E : IsoClass c) :
    isoClassExtensionClassEquiv π σ hσ c E = isoClassExtensionClass π σ hσ E := rfl

/-- The inverse of the PHS chart is Baer translation of the trivial extension. -/
theorem isoClassExtensionClassEquiv_symm_apply (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) (ξ : ExtensionClass K F) :
    (isoClassExtensionClassEquiv π σ hσ c).symm ξ =
      vadd ξ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)) := rfl

variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

/-- The Ext¹ class of an extension, as an 𝒪-module extension via the trivialization. -/
noncomputable def extClassOn (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    Ext F K 1 :=
  ExtensionClass.toExt (extensionClass π σ hσ E)

/-- `extClassOn` is `ExtensionClass.toExt` of `extensionClass`. -/
theorem extClassOn_eq (π : 𝒪' ⟶ 𝒪)
    [hπ : IsFirstOrderThickening π] (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    extClassOn π σ hσ E = ExtensionClass.toExt (extensionClass π σ hσ E) := rfl

/-- The Ext¹ class of a prescribed extension class along a splitting. -/
noncomputable def extClass (π : 𝒪' ⟶ 𝒪) [hπ : IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K} (E : IsoClass c) :
    Ext F K 1 :=
  ExtensionClass.toExt (isoClassExtensionClass π σ hσ E)

/-- The Ext class of an representative is `ExtensionClass.toExt` of its restricted
𝒪-module extension. -/
theorem extClass_mk (π : 𝒪' ⟶ 𝒪) [hπ : IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    {c : moduleTensor (ideal π) F ⟶ K}
    (E : ModuleExtension hπ.isSquareZero F K c) :
    extClass π σ hσ (Quotient.mk (isomorphicSetoid c) E) =
      ExtensionClass.toExt (extensionClass π σ hσ E) := rfl

/-- Restriction along a splitting classifies prescribed extensions by Ext¹. -/
theorem extClass_bijective (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    Function.Bijective (extClass π σ hσ : IsoClass c → Ext F K 1) := by
  exact ExtensionClass.toExt_bijective.comp (isoClassExtensionClassEquiv π σ hσ c).bijective

/-- The trivial extension has zero Ext¹ class under the splitting chart. -/
theorem extClass_trivial (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
    (c : moduleTensor (ideal π) F ⟶ K) :
    extClass π σ hσ (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c)) = 0 := by
  change ExtensionClass.toExt (isoClassExtensionClass π σ hσ
    (Quotient.mk (isomorphicSetoid c) (trivialExtension π σ hσ c))) = 0
  have h := isoClassExtensionClass_rightInverse π σ hσ c (0 : ExtensionClass K F)
  dsimp only at h
  rw [vadd_zero] at h
  rw [h, ExtensionClass.toExt_zero]

end ModuleExtension
end SheafOfModules.RingedSite.FirstOrderThickening
