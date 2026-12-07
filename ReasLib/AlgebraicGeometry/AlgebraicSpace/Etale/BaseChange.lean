module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Descent
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Base change of étale morphisms of algebraic spaces

Étale morphisms of algebraic spaces are stable under arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Etale

/-- Local surjectivity is preserved by a pullback of presheaves. -/
theorem locallySurjective_of_presheaf_isPullback {S : Scheme.{u}}
    (J : GrothendieckTopology (Over S))
    {P F G H : (Over S)ᵒᵖ ⥤ Type u} {a : P ⟶ F} {b : P ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (sq : IsPullback a b f g)
    (hf : Presheaf.IsLocallySurjective J f) : Presheaf.IsLocallySurjective J b := by
  constructor
  intro A s
  refine J.superset_covering ?_ (hf.imageSieve_mem (g.app _ s))
  intro B i hi
  obtain ⟨t, ht⟩ := hi
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback
    (sq.map ((evaluation _ _).obj (Opposite.op B))) t (G.map i.op s)
    (by change f.app _ t = g.app _ (G.map i.op s)
        rw [ht, g.naturality_apply])
  exact ⟨z, hz⟩

set_option backward.isDefEq.respectTransparency false in
/-- An étale-locally surjective represented scheme map is surjective on points. -/
theorem surjective_of_locallySurjective_yoneda {S : Scheme.{u}} {U V : Over S}
    (c : U ⟶ V)
    (hc : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (yoneda.map c)) :
    AlgebraicGeometry.Surjective c.left := by
  have hcov := hc.imageSieve_mem (𝟙 V)
  rw [GrothendieckTopology.mem_over_iff] at hcov
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hcov
  constructor
  intro v
  obtain ⟨i, x, hx⟩ := 𝒰.exists_eq v
  have hi := h𝒰 _ (𝒰.f i) (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at hi
  obtain ⟨k, hk⟩ := hi
  have heq : k ≫ c = CategoryTheory.Over.homMk (𝒰.f i) rfl := hk
  refine ⟨k.left x, ?_⟩
  change (k.left ≫ c.left) x = v
  have heql : k.left ≫ c.left = 𝒰.f i := congrArg (fun m ↦ m.left) heq
  exact (congrArg (fun h : 𝒰.X i ⟶ V.left ↦ h x) heql).trans hx

set_option backward.isDefEq.respectTransparency false in
/-- Represented étaleness descends along a surjective étale scheme map on the source. -/
theorem presheaf_of_precomp_surjective_etale {S : Scheme.{u}}
    {U V : Over S} {X : AlgebraicSpace S} (c : U ⟶ V)
    [AlgebraicGeometry.Surjective c.left] [AlgebraicGeometry.Etale c.left]
    (q : yoneda.obj V ⟶ X.functorOfPoints)
    (hcq : (over (@AlgebraicGeometry.Etale)).presheaf (yoneda.map c ≫ q)) :
    (over (@AlgebraicGeometry.Etale)).presheaf q := by
  letI : (over (@AlgebraicGeometry.Etale) (X := S)).RespectsIso := by
    rw [over_eq_inverseImage]
    infer_instance
  let hq := Functor.relativelyRepresentable.of_diag X.representableDiagonal q
  apply MorphismProperty.relative_of_snd hq
  intro T t
  let k : hq.pullback t ⟶ V := yoneda.preimage (hq.fst t)
  have hk : yoneda.map k = hq.fst t := yoneda.map_preimage _
  have sq : IsPullback (yoneda.map k) (yoneda.map (hq.snd t)) q t :=
    hk.symm ▸ hq.isPullback t
  have sqc := ((IsPullback.of_hasPullback k c).flip.map yoneda).paste_vert sq
  have he : AlgebraicGeometry.Etale ((pullback.fst k c ≫ hq.snd t).left) :=
    hcq.property t (yoneda.map (pullback.snd k c))
      (pullback.fst k c ≫ hq.snd t) (by simpa only [yoneda.map_comp] using sqc)
  letI := he
  letI : AlgebraicGeometry.Etale (pullback.fst k c).left :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback k c).map (Over.forget S)).flip
      (inferInstance : AlgebraicGeometry.Etale c.left)
  letI : AlgebraicGeometry.Surjective (pullback.fst k c).left :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback k c).map (Over.forget S)).flip
      (inferInstance : AlgebraicGeometry.Surjective c.left)
  exact AlgebraicGeometry.Etale.of_comp_surjective (pullback.fst k c).left
    (hq.snd t).left inferInstance he
    (LocallyOfFinitePresentation.of_comp_eq_of_surjective_etale
      (pullback.fst k c).left ((pullback.fst k c).left ≫ (hq.snd t).left)
      (hq.snd t).left rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem presheaf_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) :
    IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) f' g' g f := by
  let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun X ↦ X.functorOfPoints, map := fun h ↦ h }
  let h := AlgebraicSpace.isPullback g f
  letI : PreservesLimit (cospan g f) F := by
    apply preservesLimit_of_preserves_limit_cone h.isLimit
    exact (PullbackCone.isLimitMapConeEquiv h.cone F).symm
      (AlgebraicSpace.pullbackOver_isPullback_presheaf g f).isLimit
  exact sq.map F

end Etale

set_option backward.isDefEq.respectTransparency false in
/-- Étale morphisms of algebraic spaces are stable under base change. -/
instance instIsStableUnderBaseChange_etale {S : Scheme.{u}} :
    IsStableUnderBaseChange (@Etale S : MorphismProperty (AlgebraicSpace S)) := by
  constructor
  intro X Y Y' B f g f' g' sq hg
  have sqp := Etale.presheaf_isPullback sq
  constructor
  intro V φ hφ
  obtain ⟨U, a, ha, hs⟩ := Y.atlas
  let fp : Y'.functorOfPoints ⟶ Y.functorOfPoints := f'
  let K := pullback fp a
  let k : K ⟶ Y'.functorOfPoints := pullback.fst fp a
  let r : K ⟶ X.functorOfPoints := k ≫ g'
  have ska : IsPullback (pullback.snd fp a) k a f' :=
    (IsPullback.of_hasPullback fp a).flip
  have hk : (over (@AlgebraicGeometry.Etale)).presheaf k :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (over (@AlgebraicGeometry.Etale))).of_isPullback ska ha
  have hr : (over (@AlgebraicGeometry.Etale)).presheaf r :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (over (@AlgebraicGeometry.Etale))).of_isPullback
      (ska.paste_vert sqp) (hg.of_etale a ha)
  have hks : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) k :=
    Etale.locallySurjective_of_presheaf_isPullback _ ska hs
  let c := hk.rep.snd φ
  let b := hk.rep.fst φ
  have sc : IsPullback b (yoneda.map c) k φ := hk.rep.isPullback φ
  have hc : AlgebraicGeometry.Etale c.left := hk.property_snd φ
  letI := hc
  letI : AlgebraicGeometry.Surjective c.left :=
    Etale.surjective_of_locallySurjective_yoneda c
      (Etale.locallySurjective_of_presheaf_isPullback _ sc hks)
  have hb : (over (@AlgebraicGeometry.Etale)).presheaf b :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (over (@AlgebraicGeometry.Etale))).of_isPullback sc.flip hφ
  haveI : (over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition := by
    rw [over_eq_inverseImage]
    infer_instance
  apply Etale.presheaf_of_precomp_surjective_etale c (φ ≫ g')
  have hbr := MorphismProperty.comp_mem (over (@AlgebraicGeometry.Etale)).presheaf b r hb hr
  have hw : b ≫ r = yoneda.map c ≫ (φ ≫ g') := by
    dsimp only [r]
    rw [← Category.assoc, sc.w, Category.assoc]
  exact hw ▸ hbr

namespace Etale

/-- Étale morphisms of algebraic spaces are stable under pullback along an
arbitrary morphism, expressed by an `IsPullback` square. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : Etale g) : Etale g' :=
  MorphismProperty.of_isPullback sq hg

/-- The base-change projection `pullback.snd f g` of an étale morphism
`f : X ⟶ Y` is étale. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : Etale f) (g : Z ⟶ Y) [HasPullback f g] :
    Etale (pullback.snd f g) :=
  MorphismProperty.pullback_snd _ _ hf

/-- The base-change projection `pullback.fst f g` of an étale morphism
`g : Z ⟶ Y` is étale. -/
theorem pullback_fst {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Y)
    {g : Z ⟶ Y} (hg : Etale g) [HasPullback f g] :
    Etale (pullback.fst f g) :=
  MorphismProperty.pullback_fst _ _ hg

/-- Typeclass form of base-change stability for an étale morphism along a
morphism for which the pullback exists. -/
instance instPullbackSnd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Z ⟶ Y) [Etale f] [HasPullback f g] :
    Etale (pullback.snd f g) :=
  pullback_snd inferInstance g

/-- Typeclass form of base-change stability for the first projection of a
pullback of an étale morphism. -/
instance instPullbackFst {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Z ⟶ Y) [Etale g] [HasPullback f g] :
    Etale (pullback.fst f g) :=
  pullback_fst f inferInstance

end Etale

end AlgebraicGeometry.AlgebraicSpace
