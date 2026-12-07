module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.PresentationComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Ordinary algebraic spaces and relative geometry on the full fppf site

For a representably étale map, fppf local surjectivity is equivalent to
étale local surjectivity. Ordinary algebraicity and relative algebraic-space
representability and étaleness are preserved and reflected by universe lift.
The comparisons use the original maps and their canonical pullbacks, without
choosing an atlas or invoking formal-space recognition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.ChosenBigFppfSite.OrdinaryComparison

/-- Étale coverings are fppf coverings, also on the slice over any base. -/
theorem etaleTopology_over_le_fppfTopology_over (S : Scheme.{u}) :
    Scheme.etaleTopology.over S ≤ Scheme.fppfTopology.over S := by
  have h : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
    Precoverage.toGrothendieck_mono (Scheme.precoverage_mono
      (fun _ _ f (hf : Etale f) ↦ by
        letI := hf
        exact ⟨inferInstance, inferInstance⟩))
  intro X R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact h _ hR

/-- A locally surjective map has surjective represented pullback projections.
Only the joint surjectivity of fppf covers is used in this direction. -/
theorem surjective_of_fppf_locallySurjective
    {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) p)
    {U R : Over S} (g : yoneda.obj U ⟶ G) (a : yoneda.obj R ⟶ F)
    (b : R ⟶ U) (sq : IsPullback a (yoneda.map b) p g) :
    Surjective b.left := by
  letI := hs
  letI : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
    { toContainsIdentities := ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
      toIsStableUnderComposition := inferInstance }
  have hc := Presheaf.imageSieve_mem (Scheme.fppfTopology.over S) p (yonedaEquiv g)
  obtain ⟨𝒰, h𝒰, hle⟩ :=
    (Scheme.mem_overGrothendieckTopology
      (P := (@Flat ⊓ @LocallyOfFinitePresentation)) U _).1 hc
  letI := h𝒰
  constructor
  intro x
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  obtain ⟨z, hz⟩ := hle _ _ (Presieve.ofArrows.mk i)
  have hz' : yonedaEquiv.symm z ≫ p = yoneda.map ((𝒰.f i).asOver S) ≫ g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
    exact hz
  let l : (𝒰.X i).asOver S ⟶ R :=
    yoneda.preimage (sq.isLimit.lift
      (PullbackCone.mk (yonedaEquiv.symm z) (yoneda.map ((𝒰.f i).asOver S)) hz'))
  have hl : l ≫ b = (𝒰.f i).asOver S := by
    apply yoneda.map_injective
    simpa [l] using! sq.isLimit.fac
      (PullbackCone.mk (yonedaEquiv.symm z) (yoneda.map ((𝒰.f i).asOver S)) hz')
      WalkingCospan.right
  exact ⟨l.left y, (congrArg (fun f : (𝒰.X i).asOver S ⟶ U ↦ f.left y) hl).trans hy⟩

/-- A representably étale map that is fppf locally surjective is already
étale locally surjective: each represented pullback is an étale surjection. -/
theorem etale_locallySurjective_of_fppf
    {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hp : (MorphismProperty.over (@Etale)).presheaf p)
    (hs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) p) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := by
  constructor
  intro U x
  obtain ⟨R, b, a, sq⟩ := hp.1 (yonedaEquiv.symm x)
  haveI : Etale b.left := hp.2 _ a b sq
  haveI : Surjective b.left :=
    surjective_of_fppf_locallySurjective p hs _ a b sq
  have hc : Sieve.ofArrows (fun _ : PUnit.{1} ↦ R) (fun _ ↦ b) ∈
      (Scheme.etaleTopology.over S) U := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun t ↦ by
      obtain ⟨r, hr⟩ := (inferInstance : Surjective b.left).surj t
      exact ⟨PUnit.unit, r, hr⟩, fun _ ↦ inferInstance⟩
  apply (Scheme.etaleTopology.over S).superset_covering ?_ hc
  rw [Sieve.generate_le_iff]
  intro V f hf
  cases hf
  refine ⟨yonedaEquiv a, ?_⟩
  have h := congrArg (fun k ↦ yonedaEquiv k) sq.w
  rw [yonedaEquiv_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply] at h
  exact h

/-- Comparison needed for the same representably étale atlas in the two
ordinary algebraic-space definitions. No sheaf hypothesis is necessary. -/
theorem locallySurjective_fppf_iff_etale
    {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hp : (MorphismProperty.over (@Etale)).presheaf p) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) p ↔
      Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p :=
  ⟨etale_locallySurjective_of_fppf p hp,
    Presheaf.isLocallySurjective_of_le (etaleTopology_over_le_fppfTopology_over S) p⟩

end AlgebraicGeometry.ChosenBigFppfSite.OrdinaryComparison

namespace AlgebraicGeometry.ChosenBigFppfSite

set_option backward.isDefEq.respectTransparency false in
/-- Relative scheme properties can be checked on underlying small presheaves. -/
theorem ordinary_small_relative_iff (S : Scheme.{u}) (P : MorphismProperty (Over S))
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    P.relative (fullSmallYonedaSheaf S) f ↔ P.presheaf f.hom := by
  exact (PresentationComparison.relative_map_iff P (fullSmallYonedaSheaf S)
    (sheafToPresheaf _ _) f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Representability of the actual diagonal is preserved and reflected. -/
theorem ordinary_full_diagonal_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (full.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
        (diag ((fullUliftSheafFunctor S).obj F)) ↔
      yoneda.relativelyRepresentable (diag F.obj) := by
  let L := fullUliftSheafFunctor S
  let e := fullUliftSheafFunctor_representableIso S
  letI : HasBinaryProducts (full.bigSite S) :=
    inferInstanceAs (HasBinaryProducts (Over S))
  letI : HasPullbacks (full.bigSite S) := inferInstanceAs (HasPullbacks (Over S))
  letI : PreservesFiniteLimits (fullSmallYonedaSheaf S ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits yoneda)
  letI : PreservesFiniteLimits (fullSmallYonedaSheaf S) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)
  letI : (full.bigTopology S).sheafifiedRepresentableFunctor.Full :=
    Functor.Full.of_iso e
  letI : PreservesFiniteLimits (full.bigTopology S).sheafifiedRepresentableFunctor :=
    preservesFiniteLimits_of_natIso e
  rw [Functor.relativelyRepresentable.diag_iff,
    Functor.relativelyRepresentable.diag_iff]
  constructor
  · intro h U g
    let p : (fullSmallYonedaSheaf S).obj U ⟶ F := ⟨g⟩
    have hp := h ((e.app U).inv ≫ L.map p)
    have hp' : (full.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
        (L.map p) := by
      simpa only [MorphismProperty.cancel_left_of_respectsIso] using hp
    have hr := (fullUliftSheafFunctor_relativelyRepresentable_iff S p).1 hp'
    exact (PresentationComparison.relativelyRepresentable_map_iff
      (fullSmallYonedaSheaf S) (sheafToPresheaf _ _) p).2 hr
  · intro h U g
    obtain ⟨p, hp⟩ := L.map_surjective ((e.app U).hom ≫ g)
    have hr : (fullSmallYonedaSheaf S).relativelyRepresentable p :=
      (PresentationComparison.relativelyRepresentable_map_iff
        (fullSmallYonedaSheaf S) (sheafToPresheaf _ _) p).1 (h p.hom)
    have hr' := (fullUliftSheafFunctor_relativelyRepresentable_iff S p).2 hr
    rw [hp] at hr'
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hr'

set_option backward.isDefEq.respectTransparency false in
/-- Independent ordinary recognition, using the same scheme atlas and its
represented pullbacks. It does not use the formal recognition comparison. -/
theorem ordinary_isAlgebraicSpace_fullUlift_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    IsAlgebraicSpace (𝒮 := full.{u}) (S := S) ((fullUliftSheafFunctor S).obj F) ↔
      AlgebraicSpace.IsAlgebraicSpace F.obj := by
  let L := fullUliftSheafFunctor S
  let e := fullUliftSheafFunctor_representableIso S
  have het (U : Over S) (p : (fullSmallYonedaSheaf S).obj U ⟶ F) :
      relativelyEtale (𝒮 := full.{u}) (S := S) ((e.app U).inv ≫ L.map p) ↔
        (MorphismProperty.over (@Etale)).presheaf p.hom := by
    change (MorphismProperty.over (@Etale : MorphismProperty Scheme.{u})).relative
      (full.bigTopology S).sheafifiedRepresentableFunctor ((e.app U).inv ≫ L.map p) ↔ _
    have h := (MorphismProperty.cancel_left_of_respectsIso
      ((MorphismProperty.over (@Etale : MorphismProperty Scheme.{u})).relative
        (full.bigTopology S).sheafifiedRepresentableFunctor)
      (e.app U).inv (L.map p))
    rw [h, fullUliftSheafFunctor_relative_iff, ordinary_small_relative_iff]
  have hsurj (U : Over S) (p : (fullSmallYonedaSheaf S).obj U ⟶ F) :
      Sheaf.IsLocallySurjective ((e.app U).inv ≫ L.map p) ↔
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) p.hom := by
    rw [Sheaf.isLocallySurjective_iff_epi, CategoryTheory.epi_comp_iff_of_epi,
      ← Sheaf.isLocallySurjective_iff_epi]
    exact fullUliftSheafFunctor_isLocallySurjective_iff S p
  constructor
  · intro h
    refine ⟨F.property, (ordinary_full_diagonal_iff S F).1 h.representableDiagonal, ?_⟩
    obtain ⟨U, p, hp, hs⟩ := h.atlas
    obtain ⟨q, hq⟩ := L.map_surjective ((e.app U).hom ≫ p)
    have heq : p = (e.app U).inv ≫ L.map q := by simp [hq]
    rw [heq] at hp hs
    have hqet := (het U q).1 hp
    exact ⟨U, q.hom, hqet,
      (OrdinaryComparison.locallySurjective_fppf_iff_etale q.hom hqet).1
        ((hsurj U q).1 hs)⟩
  · intro h
    refine IsAlgebraicSpace.mk (𝒮 := full.{u}) (S := S)
      ((ordinary_full_diagonal_iff S F).2 h.representableDiagonal) ?_
    obtain ⟨U, p, hp, hs⟩ := h.atlas
    let q : (fullSmallYonedaSheaf S).obj U ⟶ F := ⟨p⟩
    exact ⟨U, (e.app U).inv ≫ L.map q, (het U q).2 hp,
      (hsurj U q).2 ((OrdinaryComparison.locallySurjective_fppf_iff_etale p hp).2 hs)⟩


/-- Algebraicity is invariant under a specified presheaf isomorphism. The
original atlas is transported, without using the admitted recognition API. -/
theorem ordinary_isAlgebraicSpace_of_iso {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (hG : AlgebraicSpace.IsAlgebraicSpace G) : AlgebraicSpace.IsAlgebraicSpace F := by
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mpr hG.isSheaf, ?_, ?_⟩
  · apply Functor.relativelyRepresentable.diag_of_map_from_obj
    intro U f
    exact (yoneda.relativelyRepresentable.cancel_right_of_respectsIso f e.hom).mp
      (Functor.relativelyRepresentable.of_diag hG.representableDiagonal (f ≫ e.hom))
  · obtain ⟨U, p, hp, hs⟩ := hG.atlas
    haveI := hs
    refine ⟨U, p ≫ e.inv, ?_, inferInstance⟩
    exact ((MorphismProperty.over (@Etale)).presheaf.cancel_right_of_respectsIso
      p e.inv).mpr hp

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison for the specified section and morphism. Its
first projection includes precisely the canonical representable comparison. -/
def ordinary_full_pullbackIso {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    (fullUliftSheafFunctor S).obj (pullback ξ f) ≅
      pullback (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map ξ) ((fullUliftSheafFunctor S).map f) := by
  let L := fullUliftSheafFunctor S
  let e := (fullUliftSheafFunctor_representableIso S).app U
  let sq : IsPullback
      (L.map (pullback.fst ξ f) ≫ e.hom) (L.map (pullback.snd ξ f))
      (e.inv ≫ L.map ξ) (L.map f) :=
    ((IsPullback.of_hasPullback ξ f).map L).of_iso
      (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact sq.isoPullback

@[reassoc (attr := simp)]
theorem ordinary_full_pullbackIso_hom_fst {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    (ordinary_full_pullbackIso ξ f).hom ≫ pullback.fst _ _ =
      (fullUliftSheafFunctor S).map (pullback.fst ξ f) ≫
        ((fullUliftSheafFunctor_representableIso S).app U).hom :=
  IsPullback.isoPullback_hom_fst _

/-- Algebraicity of the actual scheme base change agrees in both models. -/
theorem ordinary_full_pullback_isAlgebraicSpace_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    IsAlgebraicSpace (pullback
      (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map ξ) ((fullUliftSheafFunctor S).map f)) ↔
      AlgebraicSpace.IsAlgebraicSpace (pullback ξ.hom f.hom) := by
  let e := ordinary_full_pullbackIso ξ f
  let d := PreservesPullback.iso (sheafToPresheaf _ _) ξ f
  constructor
  · intro h
    have hs := (ordinary_isAlgebraicSpace_fullUlift_iff S (pullback ξ f)).1
      (isAlgebraicSpace_of_iso (𝒮 := full.{u}) (S := S) e h)
    exact ordinary_isAlgebraicSpace_of_iso d.symm hs
  · intro h
    have hs := ordinary_isAlgebraicSpace_of_iso d h
    exact isAlgebraicSpace_of_iso (𝒮 := full.{u}) (S := S) e.symm
      ((ordinary_isAlgebraicSpace_fullUlift_iff S (pullback ξ f)).2 hs)

/-- Full-site universe lift preserves and reflects representability by
algebraic spaces, independently of formal-space recognition. -/
theorem ordinary_representableByAlgebraicSpaces_fullUlift_iff
    {S : Scheme.{u}} {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (f : F ⟶ G) :
    representableByAlgebraicSpaces ((fullUliftSheafFunctor S).map f) ↔
      AlgebraicSpace.representableByAlgebraicSpaces f.hom := by
  constructor
  · intro h U ξ
    exact (ordinary_full_pullback_isAlgebraicSpace_iff (⟨ξ⟩) f).1 (h _)
  · intro h U ξ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ ξ)
    have heq : ξ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq]
    exact (ordinary_full_pullback_isAlgebraicSpace_iff q f).2 (h q.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The specified scheme chart retains relative étaleness after universe lift. -/
theorem ordinary_full_chart_relativelyEtale_iff {S : Scheme.{u}}
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)} {U : Over S}
    (φ : (fullSmallYonedaSheaf S).obj U ⟶ F) :
    relativelyEtale (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
      (fullUliftSheafFunctor S).map φ) ↔
      (MorphismProperty.over (@Etale)).presheaf φ.hom := by
  change (MorphismProperty.over (@Etale : MorphismProperty Scheme.{u})).relative
    (full.bigTopology S).sheafifiedRepresentableFunctor _ ↔ _
  have h := MorphismProperty.cancel_left_of_respectsIso
    ((MorphismProperty.over (@Etale : MorphismProperty Scheme.{u})).relative
      (full.bigTopology S).sheafifiedRepresentableFunctor)
    ((fullUliftSheafFunctor_representableIso S).app U).inv
    ((fullUliftSheafFunctor S).map φ)
  rw [h, fullUliftSheafFunctor_relative_iff, ordinary_small_relative_iff]

/-- Étaleness tested on scheme charts is preserved and reflected, even
without an algebraicity hypothesis on the two sheaves. -/
theorem ordinary_isEtale_fullUlift_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    IsEtale ((fullUliftSheafFunctor S).map f) ↔
      ∀ {U : Over S} (φ : yoneda.obj U ⟶ F.obj),
        (MorphismProperty.over (@Etale)).presheaf φ →
          (MorphismProperty.over (@Etale)).presheaf (φ ≫ f.hom) := by
  constructor
  · intro h U φ hφ
    let q : (fullSmallYonedaSheaf S).obj U ⟶ F := ⟨φ⟩
    have hq := h _ ((ordinary_full_chart_relativelyEtale_iff q).2 hφ)
    have hr : relativelyEtale (𝒮 := full.{u}) (S := S)
        (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
          (fullUliftSheafFunctor S).map (q ≫ f)) := by
      simpa only [Functor.map_comp, Category.assoc] using hq
    exact (ordinary_full_chart_relativelyEtale_iff (q ≫ f)).1 hr
  · intro h U φ hφ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ φ)
    have heq : φ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq] at hφ ⊢
    have hr := h q.hom ((ordinary_full_chart_relativelyEtale_iff q).1 hφ)
    simpa only [Functor.map_comp, Category.assoc] using
      (ordinary_full_chart_relativelyEtale_iff (q ≫ f)).2 hr


/-- Chart tests for a morphism property respecting isomorphisms depend only
on the isomorphism class of the arrow. This transports tests, not chart data. -/
theorem ordinary_etaleTest_iso_iff
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    (A : C ⥤ D) (Q : MorphismProperty D) [Q.RespectsIso]
    {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y')
    (eX : X ≅ X') (eY : Y ≅ Y') (w : eX.hom ≫ g = f ≫ eY.hom) :
    (∀ {U : C} (φ : A.obj U ⟶ X), Q φ → Q (φ ≫ f)) ↔
      (∀ {U : C} (φ : A.obj U ⟶ X'), Q φ → Q (φ ≫ g)) := by
  constructor
  · intro h U φ hφ
    have ht := h (φ ≫ eX.inv) ((Q.cancel_right_of_respectsIso _ _).2 hφ)
    have heq : (φ ≫ eX.inv) ≫ f = (φ ≫ g) ≫ eY.inv := by
      apply (cancel_mono eY.hom).1
      simp [Category.assoc, ← w]
    rw [heq] at ht
    exact (Q.cancel_right_of_respectsIso _ _).1 ht
  · intro h U φ hφ
    have ht := h (φ ≫ eX.hom) ((Q.cancel_right_of_respectsIso _ _).2 hφ)
    have heq : (φ ≫ eX.hom) ≫ g = (φ ≫ f) ≫ eY.hom := by
      simpa only [Category.assoc] using congrArg (fun k ↦ φ ≫ k) w
    rw [heq] at ht
    exact (Q.cancel_right_of_respectsIso _ _).1 ht

set_option backward.isDefEq.respectTransparency false in
/-- Étaleness of the actual base-change projection agrees with the ordinary
scheme-chart test on the presheaf pullback. -/
theorem ordinary_full_pullback_isEtale_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    IsEtale (pullback.fst
      (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map ξ) ((fullUliftSheafFunctor S).map f)) ↔
      ∀ {V : Over S} (φ : yoneda.obj V ⟶ pullback ξ.hom f.hom),
        (MorphismProperty.over (@Etale)).presheaf φ →
          (MorphismProperty.over (@Etale)).presheaf
            (φ ≫ pullback.fst ξ.hom f.hom) := by
  let L := fullUliftSheafFunctor S
  let P : MorphismProperty (Over S) :=
    MorphismProperty.over (@Etale : MorphismProperty Scheme.{u})
  have hfull := ordinary_etaleTest_iso_iff
    (full.bigTopology S).sheafifiedRepresentableFunctor
    (P.relative (full.bigTopology S).sheafifiedRepresentableFunctor)
    (L.map (pullback.fst ξ f)) (pullback.fst _ _)
    (ordinary_full_pullbackIso ξ f) ((fullUliftSheafFunctor_representableIso S).app U)
    (ordinary_full_pullbackIso_hom_fst ξ f)
  have hsmall := ordinary_etaleTest_iso_iff yoneda P.presheaf
    (pullback.fst ξ f).hom (pullback.fst ξ.hom f.hom)
    (PreservesPullback.iso (sheafToPresheaf _ _) ξ f) (Iso.refl _)
    (by simpa using PreservesPullback.iso_hom_fst (sheafToPresheaf _ _) ξ f)
  exact hfull.symm.trans ((ordinary_isEtale_fullUlift_iff (pullback.fst ξ f)).trans hsmall)

/-- Full-site universe lift preserves and reflects the complete relative
étale predicate: both algebraicity and étaleness of each scheme base change. -/
theorem ordinary_etale_fullUlift_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    etale ((fullUliftSheafFunctor S).map f) ↔
      AlgebraicSpace.representableByAlgebraicSpaces f.hom ∧
        ∀ {U : Over S} (ξ : yoneda.obj U ⟶ G.obj)
          {V : Over S} (φ : yoneda.obj V ⟶ pullback ξ f.hom),
          (MorphismProperty.over (@Etale)).presheaf φ →
            (MorphismProperty.over (@Etale)).presheaf (φ ≫ pullback.fst ξ f.hom) := by
  constructor
  · intro h
    refine ⟨(ordinary_representableByAlgebraicSpaces_fullUlift_iff f).1 h.1, ?_⟩
    intro U ξ
    exact (ordinary_full_pullback_isEtale_iff (⟨ξ⟩) f).1 (h.2 _)
  · rintro ⟨ha, he⟩
    refine ⟨(ordinary_representableByAlgebraicSpaces_fullUlift_iff f).2 ha, ?_⟩
    intro U ξ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ ξ)
    have heq : ξ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq]
    exact (ordinary_full_pullback_isEtale_iff q f).2 (he q.hom)

/-- For bundled ordinary algebraic spaces the chart test is their existing
étale predicate; no new model of étaleness is introduced. -/
theorem ordinary_isEtale_fullUlift_iff_etale {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    IsEtale ((fullUliftSheafFunctor S).map
      (show (⟨X.functorOfPoints, X.isSheaf⟩ : Sheaf _ (Type u)) ⟶
        ⟨Y.functorOfPoints, Y.isSheaf⟩ from ⟨f⟩)) ↔ AlgebraicSpace.Etale f := by
  rw [ordinary_isEtale_fullUlift_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.of_etale⟩

/-- The complete relative predicate also agrees with the existing ordinary
pullback-space API. The representing functor is the actual presheaf pullback. -/
theorem ordinary_etale_fullUlift_iff_pullbackHom {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    etale ((fullUliftSheafFunctor S).map f) ↔
      ∃ ha : AlgebraicSpace.representableByAlgebraicSpaces f.hom,
        ∀ {U : Over S} (ξ : yoneda.obj U ⟶ G.obj),
          AlgebraicSpace.Etale
            (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom ha ξ) := by
  rw [ordinary_etale_fullUlift_iff]
  constructor
  · rintro ⟨ha, he⟩
    exact ⟨ha, fun ξ ↦ ⟨he ξ⟩⟩
  · rintro ⟨ha, he⟩
    exact ⟨ha, fun ξ ↦ (he ξ).of_etale⟩

end

end AlgebraicGeometry.ChosenBigFppfSite
