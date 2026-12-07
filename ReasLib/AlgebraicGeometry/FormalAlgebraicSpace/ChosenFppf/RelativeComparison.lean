module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.PresentationComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.OrdinaryComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Pullback

/-!
# Relative comparison for formal charts

This file is the owner for the relative geometry used by formal charts.  It
only uses the ordinary universe-lift comparison and the specified pullback
comparison.  In particular it does not use the joint functor-of-points
recognition theorem and does not import the adic API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace FormalRelativeComparison

set_option backward.isDefEq.respectTransparency false in
/-- Relative scheme properties can be checked on underlying small presheaves. -/
theorem relative_small_relative_iff (S : Scheme.{u}) (P : MorphismProperty (Over S))
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    P.relative (fullSmallYonedaSheaf S) f ↔ P.presheaf f.hom := by
  exact (PresentationComparison.relative_map_iff P (fullSmallYonedaSheaf S)
    (sheafToPresheaf _ _) f).symm

/-- Algebraicity is invariant under a specified presheaf isomorphism. The
original atlas is transported, without using the admitted recognition API. -/
theorem relative_isAlgebraicSpace_of_iso {S : Scheme.{u}}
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


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison for the specified section and morphism. Its
first projection includes precisely the canonical representable comparison. -/
def relative_full_pullbackIso {S : Scheme.{u}}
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
theorem relative_full_pullbackIso_hom_fst {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    (relative_full_pullbackIso ξ f).hom ≫ pullback.fst _ _ =
      (fullUliftSheafFunctor S).map (pullback.fst ξ f) ≫
        ((fullUliftSheafFunctor_representableIso S).app U).hom :=
  IsPullback.isoPullback_hom_fst _

/-- Algebraicity of the actual scheme base change agrees in both models. -/
theorem relative_full_pullback_isAlgebraicSpace_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (ξ : (fullSmallYonedaSheaf S).obj U ⟶ G) (f : F ⟶ G) :
    IsAlgebraicSpace (pullback
      (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map ξ) ((fullUliftSheafFunctor S).map f)) ↔
      AlgebraicSpace.IsAlgebraicSpace (pullback ξ.hom f.hom) := by
  let e := relative_full_pullbackIso ξ f
  let d := PreservesPullback.iso (sheafToPresheaf _ _) ξ f
  constructor
  · intro h
    have hs := (ordinary_isAlgebraicSpace_fullUlift_iff S (pullback ξ f)).1
      (isAlgebraicSpace_of_iso (𝒮 := full.{u}) (S := S) e h)
    exact relative_isAlgebraicSpace_of_iso d.symm hs
  · intro h
    have hs := relative_isAlgebraicSpace_of_iso d h
    exact isAlgebraicSpace_of_iso (𝒮 := full.{u}) (S := S) e.symm
      ((ordinary_isAlgebraicSpace_fullUlift_iff S (pullback ξ f)).2 hs)

/-- Full-site universe lift preserves and reflects representability by
algebraic spaces, independently of formal-space recognition. -/
theorem relative_representableByAlgebraicSpaces_fullUlift_iff
    {S : Scheme.{u}} {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (f : F ⟶ G) :
    representableByAlgebraicSpaces ((fullUliftSheafFunctor S).map f) ↔
      AlgebraicSpace.representableByAlgebraicSpaces f.hom := by
  constructor
  · intro h U ξ
    exact (relative_full_pullback_isAlgebraicSpace_iff (⟨ξ⟩) f).1 (h _)
  · intro h U ξ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ ξ)
    have heq : ξ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq]
    exact (relative_full_pullback_isAlgebraicSpace_iff q f).2 (h q.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The specified scheme chart retains relative étaleness after universe lift. -/
theorem relative_full_chart_relativelyEtale_iff {S : Scheme.{u}}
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
  rw [h, fullUliftSheafFunctor_relative_iff, relative_small_relative_iff]

/-- Étaleness tested on scheme charts is preserved and reflected, even
without an algebraicity hypothesis on the two sheaves. -/
theorem relative_isEtale_fullUlift_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    IsEtale ((fullUliftSheafFunctor S).map f) ↔
      ∀ {U : Over S} (φ : yoneda.obj U ⟶ F.obj),
        (MorphismProperty.over (@Etale)).presheaf φ →
          (MorphismProperty.over (@Etale)).presheaf (φ ≫ f.hom) := by
  constructor
  · intro h U φ hφ
    let q : (fullSmallYonedaSheaf S).obj U ⟶ F := ⟨φ⟩
    have hq := h _ ((relative_full_chart_relativelyEtale_iff q).2 hφ)
    have hr : relativelyEtale (𝒮 := full.{u}) (S := S)
        (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
          (fullUliftSheafFunctor S).map (q ≫ f)) := by
      simpa only [Functor.map_comp, Category.assoc] using hq
    exact (relative_full_chart_relativelyEtale_iff (q ≫ f)).1 hr
  · intro h U φ hφ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ φ)
    have heq : φ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq] at hφ ⊢
    have hr := h q.hom ((relative_full_chart_relativelyEtale_iff q).1 hφ)
    simpa only [Functor.map_comp, Category.assoc] using
      (relative_full_chart_relativelyEtale_iff (q ≫ f)).2 hr


/-- Chart tests for a morphism property respecting isomorphisms depend only
on the isomorphism class of the arrow. This transports tests, not chart data. -/
theorem relative_etaleTest_iso_iff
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
theorem relative_full_pullback_isEtale_iff {S : Scheme.{u}}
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
  have hfull := relative_etaleTest_iso_iff
    (full.bigTopology S).sheafifiedRepresentableFunctor
    (P.relative (full.bigTopology S).sheafifiedRepresentableFunctor)
    (L.map (pullback.fst ξ f)) (pullback.fst _ _)
    (relative_full_pullbackIso ξ f) ((fullUliftSheafFunctor_representableIso S).app U)
    (relative_full_pullbackIso_hom_fst ξ f)
  have hsmall := relative_etaleTest_iso_iff yoneda P.presheaf
    (pullback.fst ξ f).hom (pullback.fst ξ.hom f.hom)
    (PreservesPullback.iso (sheafToPresheaf _ _) ξ f) (Iso.refl _)
    (by simpa using PreservesPullback.iso_hom_fst (sheafToPresheaf _ _) ξ f)
  exact hfull.symm.trans ((relative_isEtale_fullUlift_iff (pullback.fst ξ f)).trans hsmall)

/-- Full-site universe lift preserves and reflects the complete relative
étale predicate: both algebraicity and étaleness of each scheme base change. -/
theorem relative_etale_fullUlift_iff {S : Scheme.{u}}
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    etale ((fullUliftSheafFunctor S).map f) ↔
      AlgebraicSpace.representableByAlgebraicSpaces f.hom ∧
        ∀ {U : Over S} (ξ : yoneda.obj U ⟶ G.obj)
          {V : Over S} (φ : yoneda.obj V ⟶ pullback ξ f.hom),
          (MorphismProperty.over (@Etale)).presheaf φ →
            (MorphismProperty.over (@Etale)).presheaf (φ ≫ pullback.fst ξ f.hom) := by
  constructor
  · intro h
    refine ⟨(relative_representableByAlgebraicSpaces_fullUlift_iff f).1 h.1, ?_⟩
    intro U ξ
    exact (relative_full_pullback_isEtale_iff (⟨ξ⟩) f).1 (h.2 _)
  · rintro ⟨ha, he⟩
    refine ⟨(relative_representableByAlgebraicSpaces_fullUlift_iff f).2 ha, ?_⟩
    intro U ξ
    obtain ⟨q, hq⟩ := (fullUliftSheafFunctor S).map_surjective
      (((fullUliftSheafFunctor_representableIso S).app U).hom ≫ ξ)
    have heq : ξ = ((fullUliftSheafFunctor_representableIso S).app U).inv ≫
        (fullUliftSheafFunctor S).map q := by simp [hq]
    rw [heq]
    exact (relative_full_pullback_isEtale_iff q f).2 (he q.hom)


end FormalRelativeComparison

section FullSite

/-- Full-site universe lift preserves and reflects representability by
algebraic spaces.  The representing objects are the original `U`; only the
specified pullback comparison is used. -/
theorem formal_fullUlift_representableByAlgebraicSpaces_iff
    {S : Scheme.{u}} {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (f : F ⟶ G) :
    representableByAlgebraicSpaces ((fullUliftSheafFunctor S).map f) ↔
    AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces f.hom := by
  exact FormalRelativeComparison.relative_representableByAlgebraicSpaces_fullUlift_iff f

/-- The canonical chart map obtained from a small sheaf map has the same
relative étale property before and after full-site universe lift. -/
theorem formal_fullUlift_chart_relativeEtale_iff
    {S : Scheme.{u}} {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {U : Over S} (φ : (fullSmallYonedaSheaf S).obj U ⟶ F) :
    relativelyEtale (((fullUliftSheafFunctor_representableIso S).app U).inv ≫
      (fullUliftSheafFunctor S).map φ) ↔
      (MorphismProperty.over (@Etale)).presheaf φ.hom := by
  exact FormalRelativeComparison.relative_full_chart_relativelyEtale_iff φ

/-- The formal chart test for an arbitrary morphism is invariant under the
specified universe lift.  This is the chart-level `IsEtale` comparison and
does not assume either source or target is formally algebraic. -/
theorem formal_fullUlift_isEtale_iff
    {S : Scheme.{u}} {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (f : F ⟶ G) :
    IsEtale ((fullUliftSheafFunctor S).map f) ↔
      ∀ {U : Over S} (φ : yoneda.obj U ⟶ F.obj),
        (MorphismProperty.over (@Etale)).presheaf φ →
          (MorphismProperty.over (@Etale)).presheaf (φ ≫ f.hom) := by
  exact FormalRelativeComparison.relative_isEtale_fullUlift_iff f

/-- The complete relative étale predicate is preserved and reflected by the
full-site universe lift.  The right hand side is the ordinary chart
description, so it exposes both the representing-space and étale obligations
without selecting any atlas or pullback data. -/
theorem formal_fullUlift_etale_iff
    {S : Scheme.{u}} {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (f : F ⟶ G) :
    etale ((fullUliftSheafFunctor S).map f) ↔
      AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces f.hom ∧
        ∀ {U : Over S} (ξ : yoneda.obj U ⟶ G.obj)
          {V : Over S} (φ : yoneda.obj V ⟶ pullback ξ f.hom),
          (MorphismProperty.over (@Etale)).presheaf φ →
            (MorphismProperty.over (@Etale)).presheaf
              (φ ≫ pullback.fst ξ f.hom) := by
  exact FormalRelativeComparison.relative_etale_fullUlift_iff f

set_option backward.isDefEq.respectTransparency false in
/-- Relative geometry of a specified affine-colimit chart is detected on its
small realization. The compatibility is imposed on the original affine stages,
so the comparison is the canonical colimit comparison, with no arbitrary iso
or choice of chart. This applies in particular to `smallAffineChartAtlasMap`
with its specified comparison. No directedness or thickening hypothesis is
needed for this relative transport. -/
theorem formal_affineColimit_relativeGeometry_iff
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F)
    (f : colimit (D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S) ⟶ F)
    (w : ∀ i,
      ((fullUliftSheafFunctor_representableIso S).app
        ((D ⋙ full.bigAffineInclusion S).obj i)).inv ≫
          (fullUliftSheafFunctor S).map
            (colimit.ι (D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S) i) ≫
          (fullUliftSheafFunctor S).map f = c.ι.app i ≫ π) :
    (AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces f.hom ↔
      representableByAlgebraicSpaces π) ∧
    ((AlgebraicGeometry.AlgebraicSpace.representableByAlgebraicSpaces f.hom ∧
        ∀ {U : Over S} (ξ : yoneda.obj U ⟶ F.obj)
          {V : Over S} (φ : yoneda.obj V ⟶ pullback ξ f.hom),
          (MorphismProperty.over (@Etale)).presheaf φ →
            (MorphismProperty.over (@Etale)).presheaf
              (φ ≫ pullback.fst ξ f.hom)) ↔ etale π) := by
  let A := D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S
  let i := Functor.isoWhiskerLeft (D ⋙ full.bigAffineInclusion S)
    (fullUliftSheafFunctor_representableIso S)
  let d := (Cocone.precompose i.inv).obj
    ((fullUliftSheafFunctor S).mapCocone (colimit.cocone A))
  let hd : IsColimit d := (IsColimit.precomposeHomEquiv i.symm _).symm
    (fullUliftSheafFunctor_isColimit (colimit.isColimit A))
  let e := hd.coconePointUniqueUpToIso hc
  have hf : (fullUliftSheafFunctor S).map f = e.hom ≫ π := by
    apply hd.hom_ext
    intro j
    change d.ι.app j ≫ _ = d.ι.app j ≫ _
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom hd hc j]
    exact w j
  constructor
  · rw [← formal_fullUlift_representableByAlgebraicSpaces_iff f, hf]
    exact representableByAlgebraicSpaces_precomp_iso_iff e π
  · rw [← formal_fullUlift_etale_iff f, hf]
    exact etale_precomp_iso_iff e π

end FullSite

end AlgebraicGeometry.ChosenBigFppfSite
