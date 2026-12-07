module

public import ReasLib.CategoryTheory.Abelian.Extension.BaerSum
public import ReasLib.CategoryTheory.Abelian.Extension.Classification
public import ReasLib.CategoryTheory.Abelian.Extension.Ext
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Exact

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian (Ext)
open SheafOfModules.RingedSite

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
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} {π : 𝒪' ⟶ 𝒪}
variable [hπ : IsFirstOrderThickening π]
variable {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
variable {c : moduleTensor (ideal π) F ⟶ K}

/-- The underlying fixed-endpoint extension of an mixed-scalar extension with prescribed
infinitesimal map, after restriction of scalars along π. -/
def toFixedEndpoint (E : ModuleExtension hπ.isSquareZero F K c) :
    CategoryTheory.Extension ((restrictionAlong π).obj K) ((restrictionAlong π).obj F) where
  E := E.module
  f := E.incl
  g := E.proj
  zero := E.zero
  shortExact := E.shortExact

/-- The underlying fixed-endpoint extension recovers the mixed-scalar inclusion and projection. -/
theorem toFixedEndpoint_spec (E : ModuleExtension hπ.isSquareZero F K c) :
    (toFixedEndpoint E).f = E.incl ∧ (toFixedEndpoint E).g = E.proj := by
  exact ⟨rfl, rfl⟩

/-- Restriction of the maps of a short exact sequence preserves their zero composite. -/
theorem restrictExtension_zero (ξ : CategoryTheory.Extension K F) :
    (restrictionAlong π).map ξ.f ≫ (restrictionAlong π).map ξ.g = 0 := by
  rw [← Functor.map_comp, ξ.zero, Functor.map_zero]

/-- Restriction of scalars preserves the short exact sequence of an extension. -/
theorem restrictExtension_shortExact (ξ : CategoryTheory.Extension K F) :
    (ShortComplex.mk ((restrictionAlong π).map ξ.f) ((restrictionAlong π).map ξ.g)
      (restrictExtension_zero ξ)).ShortExact := by
  exact ξ.shortExact.map_of_exact (restrictionAlong π)

/-- Restriction of scalars along π applied to a fixed-endpoint extension of 𝒪-modules. -/
noncomputable def restrictExtension (ξ : CategoryTheory.Extension K F) :
    CategoryTheory.Extension ((restrictionAlong π).obj K) ((restrictionAlong π).obj F) where
  E := (restrictionAlong π).obj ξ.E
  f := (restrictionAlong π).map ξ.f
  g := (restrictionAlong π).map ξ.g
  zero := restrictExtension_zero ξ
  shortExact := restrictExtension_shortExact ξ

/-- Restriction of scalars along π acts on the endpoint maps of a fixed-endpoint extension. -/
theorem restrictExtension_map (ξ : CategoryTheory.Extension K F) :
    (restrictExtension ξ).f = (restrictionAlong π).map ξ.f ∧
      (restrictExtension ξ).g = (restrictionAlong π).map ξ.g := by
  exact ⟨rfl, rfl⟩

/-- The Baer sum with a restricted extension preserves the prescribed infinitesimal action. -/
theorem vaddExtension_compatible (ξ : CategoryTheory.Extension K F)
    (E : ModuleExtension hπ.isSquareZero F K c) :
    CompatibleC hπ.isSquareZero
      (CategoryTheory.Extension.baerSum (toFixedEndpoint E) (restrictExtension ξ)).f
      (CategoryTheory.Extension.baerSum (toFixedEndpoint E) (restrictExtension ξ)).g c := sorry

/-- Translate an extension with prescribed c by the restriction of an 𝒪-module extension,
using the Baer sum in Mod 𝒪'. -/
noncomputable def vaddExtension (ξ : CategoryTheory.Extension K F)
    (E : ModuleExtension hπ.isSquareZero F K c) :
    ModuleExtension hπ.isSquareZero F K c :=
  let S := CategoryTheory.Extension.baerSum (toFixedEndpoint E) (restrictExtension ξ)
  { module := S.E
    incl := S.f
    proj := S.g
    zero := S.zero
    shortExact := S.shortExact
    compatible := vaddExtension_compatible ξ E }

/-- Translating an extension by an 𝒪-module extension does not change the prescribed
infinitesimal map. -/
theorem infMap_vaddExtension (ξ : CategoryTheory.Extension K F)
    (E : ModuleExtension hπ.isSquareZero F K c) :
    infMap hπ.isSquareZero (vaddExtension ξ E).toExtension = c := by
  exact infMap_eq (vaddExtension ξ E)

/-- Baer-sum translation preserves isomorphism of the underlying fixed-endpoint extensions. -/
theorem vaddExtension_isIsomorphic
    {ξ ξ' : CategoryTheory.Extension K F} (hξ : IsIsomorphic ξ ξ')
    {E E' : ModuleExtension hπ.isSquareZero F K c}
    (hE : IsIsomorphic (toFixedEndpoint E) (toFixedEndpoint E')) :
    IsIsomorphic (toFixedEndpoint (vaddExtension ξ E))
      (toFixedEndpoint (vaddExtension ξ' E')) := by
  obtain ⟨e⟩ := hξ
  let m : restrictExtension ξ ⟶ restrictExtension ξ' :=
    { hom := (restrictionAlong π).map e.hom.hom
      comm_f := by
        change (restrictionAlong π).map ξ.f ≫
            (restrictionAlong π).map e.hom.hom = (restrictionAlong π).map ξ'.f
        rw [← Functor.map_comp]
        exact congrArg (fun k ↦ (restrictionAlong π).map k) e.hom.comm_f
      comm_g := by
        change (restrictionAlong π).map e.hom.hom ≫
            (restrictionAlong π).map ξ'.g = (restrictionAlong π).map ξ.g
        rw [← Functor.map_comp]
        exact congrArg (fun k ↦ (restrictionAlong π).map k) e.hom.comm_g }
  have hm : IsIsomorphic (restrictExtension ξ) (restrictExtension ξ') :=
    (CategoryTheory.Extension.isIsomorphic_iff_nonempty_hom).2 ⟨m⟩
  simpa [vaddExtension, toFixedEndpoint] using
    (CategoryTheory.Extension.isIsomorphic_baerSum hE hm)

/-- The setoid of extensions with prescribed c, identifying those whose underlying
mixed-scalar sequences are isomorphic as fixed-endpoint extensions. -/
def isomorphicSetoid (c : moduleTensor (ideal π) F ⟶ K) :
    Setoid (ModuleExtension hπ.isSquareZero F K c) :=
  Setoid.comap toFixedEndpoint
    (isIsomorphicSetoid (CategoryTheory.Extension ((restrictionAlong π).obj K)
      ((restrictionAlong π).obj F)))

/-- Isomorphism classes of extensions of ℱ by 𝒦 with prescribed infinitesimal map c. -/
abbrev IsoClass (c : moduleTensor (ideal π) F ⟶ K) :=
  _root_.Quotient (isomorphicSetoid c)

/-- The Baer-sum action of 𝒪-module extension classes on isomorphism classes of extensions
with prescribed c. -/
noncomputable def vadd (ξ : ExtensionClass K F) (E : IsoClass c) : IsoClass c :=
  Quotient.map₂ vaddExtension (fun _ _ hξ _ _ hE ↦ vaddExtension_isIsomorphic hξ hE) ξ E

/-- The Baer-sum action computes on representatives. -/
theorem vadd_mk (ξ : CategoryTheory.Extension K F)
    (E : ModuleExtension hπ.isSquareZero F K c) :
    vadd (Quotient.mk (isIsomorphicSetoid (CategoryTheory.Extension K F)) ξ)
      (Quotient.mk (isomorphicSetoid c) E) =
      Quotient.mk (isomorphicSetoid c) (vaddExtension ξ E) := by
  rfl

/-- The split 𝒪-module extension acts trivially on isomorphism classes. -/
theorem vadd_zero (E : IsoClass c) : vadd (0 : ExtensionClass K F) E = E := by
  refine Quotient.inductionOn E ?_
  intro E
  change Quotient.mk (isomorphicSetoid c)
      (vaddExtension (Extension.split K F) E) =
    Quotient.mk (isomorphicSetoid c) E
  apply Quotient.sound
  let S := restrictExtension (π := π) (Extension.split K F)
  let A := (restrictionAlong π).obj K
  let B := (restrictionAlong π).obj F
  let m : S ⟶ Extension.split A B :=
    { hom := biprod.lift ((restrictionAlong π).map biprod.fst)
        ((restrictionAlong π).map biprod.snd)
      comm_f := by
        change (restrictionAlong π).map (biprod.inl : K ⟶ K ⊞ F) ≫
            biprod.lift ((restrictionAlong π).map biprod.fst)
              ((restrictionAlong π).map biprod.snd) = biprod.inl
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst]
          rw [← Functor.map_comp]
          simp
        · rw [Category.assoc, biprod.lift_snd]
          rw [← Functor.map_comp]
          simp
      comm_g := by
        change biprod.lift ((restrictionAlong π).map biprod.fst)
              ((restrictionAlong π).map biprod.snd) ≫
            (biprod.snd : A ⊞ B ⟶ B) =
          (restrictionAlong π).map (biprod.snd : K ⊞ F ⟶ F)
        rw [biprod.lift_snd] }
  have hS : IsIsomorphic S (Extension.split A B) :=
    (CategoryTheory.Extension.isIsomorphic_iff_nonempty_hom).2 ⟨m⟩
  have hSclass : (⟦S⟧ : ExtensionClass A B) = ⟦Extension.split A B⟧ :=
    ExtensionClass.mk_eq_mk_of_isIsomorphic hS
  have hclass :
      (⟦Extension.baerSum (toFixedEndpoint E) S⟧ : ExtensionClass A B) =
        ⟦toFixedEndpoint E⟧ := by
    rw [← ExtensionClass.baerSum_mk, hSclass]
    change (⟦toFixedEndpoint E⟧ : ExtensionClass A B) + 0 =
      ⟦toFixedEndpoint E⟧
    exact add_zero _
  change IsIsomorphic (Extension.baerSum (toFixedEndpoint E) S)
      (toFixedEndpoint E)
  exact Quotient.exact hclass

/-- The Baer-sum action is an action of the extension group. -/
theorem vadd_add (ξ η : ExtensionClass K F) (E : IsoClass c) :
    vadd (ξ + η) E = vadd ξ (vadd η E) := sorry

/-- If at least one extension with prescribed c exists, then isomorphism classes form a
principal homogeneous space under the 𝒪-module extension group. -/
theorem existsUnique_vadd (h_exists : Nonempty (ModuleExtension hπ.isSquareZero F K c))
    (E E' : IsoClass c) :
    ∃! ξ : ExtensionClass K F, vadd ξ E = E' := sorry

variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

/-- The Baer-sum action on isomorphism classes depends only on the Ext¹ class of the acting
𝒪-module extension. -/
theorem vadd_congr_toExt {ξ η : ExtensionClass K F}
    (h : ExtensionClass.toExt ξ = ExtensionClass.toExt η) (E : IsoClass c) :
    vadd ξ E = vadd η E := by
  have hξ : ξ = η :=
    (ExtensionClass.toExt_bijective (C := ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
      (A := K) (B := F)).injective h
  rw [hξ]

/-- If a prescribed extension exists, its fixed-endpoint isomorphism classes admit a unique
translation by Ext¹ between any two classes. -/
theorem isoClass_principalHomogeneous
    (h_exists : Nonempty (ModuleExtension hπ.isSquareZero F K c))
    (E E' : IsoClass c) :
    ∃! x : Ext F K 1,
      ∀ ξ : ExtensionClass K F, ExtensionClass.toExt ξ = x ↔ vadd ξ E = E' := by
  obtain ⟨ξ₀, hξ₀, huniq⟩ := existsUnique_vadd h_exists E E'
  let x₀ : Ext F K 1 := ExtensionClass.toExt ξ₀
  have h_inj : Function.Injective
      (ExtensionClass.toExt : ExtensionClass K F → Ext F K 1) :=
    (ExtensionClass.toExt_bijective
      (C := ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
      (A := K) (B := F)).injective
  refine ⟨x₀, ?_, ?_⟩
  · intro ξ
    constructor
    · intro hx
      have hξ : ξ = ξ₀ := h_inj (by simpa [x₀] using hx)
      simpa [hξ] using hξ₀
    · intro hx
      have hξ : ξ = ξ₀ := huniq ξ hx
      simpa [x₀, hξ]
  · intro x hx
    have hx₀ : ExtensionClass.toExt ξ₀ = x := (hx ξ₀).2 hξ₀
    simpa [x₀] using hx₀.symm

end ModuleExtension
end SheafOfModules.RingedSite.FirstOrderThickening
