module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange

/-!
# Cancellation of étale morphisms of algebraic spaces

If a composite morphism of algebraic spaces is étale and the second factor is étale,
then the first factor is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale

set_option backward.isDefEq.respectTransparency false in
private theorem scheme_etale_of_triangle {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ X.functorOfPoints) (c : U ⟶ V)
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (hcomm : yoneda.map c ≫ b = a) : AlgebraicGeometry.Etale c.left := by
  let k := hb.rep.fst' a
  let t := hb.rep.snd a
  have sq : IsPullback (yoneda.map k) (yoneda.map t) b a := hb.rep.isPullback' a
  letI : AlgebraicGeometry.Etale t.left := hb.property_snd a
  letI : AlgebraicGeometry.Etale k.left := ha.property b (yoneda.map t) k sq.flip
  let i : U ⟶ hb.rep.pullback a := hb.rep.lift' c (𝟙 U) (by simpa using hcomm)
  have hit : i ≫ t = 𝟙 U := hb.rep.lift'_snd _ _ _
  haveI : AlgebraicGeometry.Etale (i.left ≫ t.left) := by
    rw [← Over.comp_left, hit]
    infer_instance
  haveI : AlgebraicGeometry.Etale i.left := AlgebraicGeometry.Etale.of_comp i.left t.left
  have hik : i ≫ k = c := hb.rep.lift'_fst _ _ _
  rw [← hik, Over.comp_left]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- If a composite morphism of algebraic spaces is étale and the second factor is étale,
then the first factor is étale. -/
theorem of_comp {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {Z : AlgebraicSpace S} (g : Y ⟶ Z) [Etale (f ≫ g)] [Etale g] : Etale f := by
  constructor
  intro U φ hφ
  obtain ⟨V, b, hb, hs⟩ := Y.atlas
  let q : yoneda.obj U ⟶ Y.functorOfPoints := φ ≫ f
  let c := hb.rep.snd q
  let a := hb.rep.fst' q
  have sq : IsPullback (yoneda.map a) (yoneda.map c) b q := hb.rep.isPullback' q
  letI : AlgebraicGeometry.Etale c.left := hb.property_snd q
  letI : AlgebraicGeometry.Surjective c.left :=
    surjective_of_locallySurjective_yoneda c
      (locallySurjective_of_presheaf_isPullback _ sq hs)
  have hφg : (over (@AlgebraicGeometry.Etale)).presheaf (q ≫ g) :=
    (inferInstance : Etale (f ≫ g)).of_etale φ hφ
  have hbg : (over (@AlgebraicGeometry.Etale)).presheaf (b ≫ g) :=
    (inferInstance : Etale g).of_etale b hb
  haveI : (over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition := by
    rw [over_eq_inverseImage]
    infer_instance
  letI : (over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderBaseChange :=
    ⟨fun square etaleMap ↦ MorphismProperty.of_isPullback
      (P := @AlgebraicGeometry.Etale) (square.map (Over.forget S)) etaleMap⟩
  have hcg : (over (@AlgebraicGeometry.Etale)).presheaf (yoneda.map c ≫ (q ≫ g)) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (F := yoneda) (inferInstance : AlgebraicGeometry.Etale c.left)) hφg
  letI : AlgebraicGeometry.Etale a.left :=
    scheme_etale_of_triangle _ _ a hcg hbg (by simpa only [Category.assoc] using sq.w =≫ g)
  apply presheaf_of_precomp_surjective_etale c q
  rw [← sq.w]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.relative_map (F := yoneda) (inferInstance : AlgebraicGeometry.Etale a.left)) hb

/-- Étale morphisms of algebraic spaces cancel against an étale postcomposition. -/
instance instHasOfPostcompProperty {S : Scheme.{u}} :
    HasOfPostcompProperty (@Etale S : MorphismProperty (AlgebraicSpace S)) (@Etale S) where
  of_postcomp f g hg hfg := by
    letI := hg
    letI := hfg
    exact of_comp f g

/-- If `g : X ⟶ Z` and `h : Y ⟶ Z` are étale and `f ≫ h = g`, then `f` is étale. -/
theorem of_comp_eq {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (g : X ⟶ Z) (h : Y ⟶ Z)
    (f : X ⟶ Y) [Etale g] [Etale h] (hfg : f ≫ h = g) : Etale f := by
  haveI : Etale (f ≫ h) := hfg.symm ▸ (inferInstance : Etale g)
  exact of_comp f h

end AlgebraicGeometry.AlgebraicSpace.Etale
