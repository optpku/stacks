module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Representing the diagonal of a functor covered by algebraic open subspaces

For two schemes mapping to an fppf sheaf `F`, construct the local charts
`V i ×[X i] V' i` from the supplied representability certificates, as in
Stacks 02WR. Their actual overlaps and transition maps give scheme gluing data.
A small family selected from the points of the fixed test-scheme product covers
every original chart, even for an independent index universe. Fppf descent then
identifies the glued scheme with the desired pullback presheaf.

`representableDiagonal` and `diagonalPullback` use only these proved constructions.
This module does not import the source-facing `AlgebraicSpace.OpenCover` owner.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.OpenCover

section Family

variable {C : Type*} [Category C] {K : Type*}
  {A : K → Cᵒᵖ ⥤ Type u} {B : Cᵒᵖ ⥤ Type u} (q : ∀ i, A i ⟶ B)

/-- The union of the images of a family of maps, without an index smallness assumption. -/
def familyImage : Subfunctor B where
  obj U := {x | ∃ (i : K) (y : (A i).obj U), (q i).app U y = x}
  map := by
    rintro U V r x ⟨i, y, rfl⟩
    exact ⟨i, (A i).map r y, (q i).naturality_apply r y⟩

/-- A locally covering family remains locally covering after pullback, stated with
actual pullback squares so no presheaf coproduct universe restriction is needed. -/
theorem familyImage_pullback_cover (J : GrothendieckTopology C)
    {P : Cᵒᵖ ⥤ Type u} {W : K → Cᵒᵖ ⥤ Type u} (a : P ⟶ B)
    (p : ∀ i, W i ⟶ P) (r : ∀ i, W i ⟶ A i)
    (hp : ∀ i, IsPullback (p i) (r i) a (q i))
    (h : ∀ (U : Cᵒᵖ) (x : B.obj U), (familyImage q).sieveOfSection x ∈ J U.unop)
    {U : Cᵒᵖ} (x : P.obj U) :
    (familyImage p).sieveOfSection x ∈ J U.unop := by
  apply J.superset_covering ?_ (h U (a.app U x))
  intro V t ht
  obtain ⟨i, y, hy⟩ := ht
  have hw : a.app _ (P.map t.op x) = (q i).app _ y := by
    rw [a.naturality_apply]
    exact hy.symm
  obtain ⟨z, hz, _⟩ := Types.exists_of_isPullback
    ((hp i).map ((evaluation _ _).obj (Opposite.op V))) (P.map t.op x) y hw
  exact ⟨i, z, hz⟩

end Family

section Coproduct

variable {C : Type*} [Category C] {K : Type*} (J : GrothendieckTopology C)
  {A : K → Sheaf J (Type u)} (c : Cofan A) (hc : IsColimit c)

/-- Sections in the image of some coproduct summand. The index universe is arbitrary. -/
def cofanImage : Subfunctor c.pt.obj where
  obj U := {x | ∃ (i : K) (y : (A i).obj.obj U), (c.inj i).hom.app U y = x}
  map := by
    rintro U V q x ⟨i, y, rfl⟩
    exact ⟨i, (A i).obj.map q y, (c.inj i).hom.naturality_apply q y⟩

/-- The closure of the union of the summand images is a genuine subsheaf. -/
def cofanImageSheaf : Sheaf J (Type u) :=
  ⟨(cofanImage J c).sheafify J |>.toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      ((cofanImage J c).sheafify_isSheaf
        ((isSheaf_iff_isSheaf_of_type _ _).mp c.pt.property))⟩

/-- Each summand factors through the local closure of the union of images. -/
def cofanImageFactor (i : K) : A i ⟶ cofanImageSheaf J c :=
  ⟨Subfunctor.lift (c.inj i).hom (by
    intro U x hx
    obtain ⟨y, rfl⟩ := hx
    exact (cofanImage J c).le_sheafify J U ⟨i, y, rfl⟩)⟩

/-- The coproduct universal property supplies a retraction of the inclusion of that closure. -/
theorem cofanImage_desc_ι :
    Cofan.IsColimit.desc hc (cofanImageFactor J c) ≫
      (⟨((cofanImage J c).sheafify J).ι⟩ : cofanImageSheaf J c ⟶ c.pt) = 𝟙 c.pt := by
  apply Cofan.IsColimit.hom_ext hc
  intro i
  rw [← Category.assoc, Cofan.IsColimit.fac]
  rfl

include hc in
/-- Every section of an arbitrary indexed sheaf coproduct locally comes from one summand.
This uses only the supplied colimit universal property, with no smallness hypothesis on `K`. -/
theorem cofanImage_cover {U : Cᵒᵖ} (x : c.pt.obj.obj U) :
    (cofanImage J c).sieveOfSection x ∈ J U.unop := by
  let y := (Cofan.IsColimit.desc hc (cofanImageFactor J c)).hom.app U x
  have hy : y.val = x := by
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun q ↦ q.hom) (cofanImage_desc_ι J c hc)) U) x
  rw [← hy]
  exact y.property

/-- A locally surjective map from a sheaf coproduct gives a locally covering family of
summand maps, even when the coproduct index has an independent universe. -/
theorem cofanDescImage_cover {B : Sheaf J (Type u)} (q : ∀ i, A i ⟶ B)
    (h : Presheaf.IsLocallySurjective J (Cofan.IsColimit.desc hc q).hom)
    {U : Cᵒᵖ} (x : B.obj.obj U) :
    (familyImage (fun i ↦ (q i).hom)).sieveOfSection x ∈ J U.unop := by
  let d := Cofan.IsColimit.desc hc q
  apply J.transitive (h.imageSieve_mem x)
  intro V t ht
  obtain ⟨y, hy⟩ := ht
  apply J.superset_covering ?_ (cofanImage_cover J c hc y)
  intro W r hr
  obtain ⟨i, z, hz⟩ := hr
  change ∃ (i : K) (z : (A i).obj.obj (Opposite.op W)),
    (q i).hom.app _ z = B.obj.map (r ≫ t).op x
  refine ⟨i, z, ?_⟩
  have hf : (c.inj i).hom ≫ d.hom = (q i).hom :=
    congrArg (fun a ↦ a.hom) (Cofan.IsColimit.fac hc q i)
  rw [← hf]
  change d.hom.app _ ((c.inj i).hom.app _ z) = _
  rw [hz, d.hom.naturality_apply, hy]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

end Coproduct

variable {S : Scheme.{u}} {I : Type v} {F : (Over S)ᵒᵖ ⥤ Type u}
variable {X : I → AlgebraicSpace S} (ι : ∀ i, (X i).functorOfPoints ⟶ F)
variable (h_open : ∀ i, (over (@IsOpenImmersion)).presheaf (ι i))
variable {T T' : Over S} (f : yoneda.obj T ⟶ F) (g : yoneda.obj T' ⟶ F)

/-- The inverse image of the `i`-th open subspace under `f`. -/
abbrev chartLeft (i : I) : Over S := (h_open i).rep.pullback f

/-- The inverse image of the `i`-th open subspace under `g`. -/
abbrev chartRight (i : I) : Over S := (h_open i).rep.pullback g

/-- The local chart `V i ×[X i] V' i`, represented using the diagonal of `X i`. -/
abbrev chart (i : I) : Over S :=
  (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
    ((h_open i).rep.fst f)).pullback ((h_open i).rep.fst g)

/-- The first projection of a represented local chart. -/
def chartFst (i : I) : chart ι h_open f g i ⟶ chartLeft ι h_open f i :=
  (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
    ((h_open i).rep.fst f)).fst' ((h_open i).rep.fst g)

/-- The second projection of a represented local chart. -/
def chartSnd (i : I) : chart ι h_open f g i ⟶ chartRight ι h_open g i :=
  (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
    ((h_open i).rep.fst f)).snd ((h_open i).rep.fst g)

/-- The first projection to a test scheme. -/
def chartToLeft (i : I) : chart ι h_open f g i ⟶ T :=
  chartFst ι h_open f g i ≫ (h_open i).rep.snd f

/-- The second projection to a test scheme. -/
def chartToRight (i : I) : chart ι h_open f g i ⟶ T' :=
  chartSnd ι h_open f g i ≫ (h_open i).rep.snd g

/-- The common map of a local chart to the algebraic open subspace. -/
def chartToSubspace (i : I) : yoneda.obj (chart ι h_open f g i) ⟶
    (X i).functorOfPoints :=
  yoneda.map (chartFst ι h_open f g i) ≫ (h_open i).rep.fst f

theorem chart_isPullback (i : I) :
    IsPullback (yoneda.map (chartFst ι h_open f g i))
      (yoneda.map (chartSnd ι h_open f g i))
      ((h_open i).rep.fst f) ((h_open i).rep.fst g) :=
  (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
    ((h_open i).rep.fst f)).isPullback' _

@[reassoc]
theorem chartToSubspace_eq_snd (i : I) :
    chartToSubspace ι h_open f g i =
      yoneda.map (chartSnd ι h_open f g i) ≫ (h_open i).rep.fst g :=
  (chart_isPullback ι h_open f g i).w

@[reassoc (attr := simp)]
theorem chartToSubspace_ι (i : I) :
    chartToSubspace ι h_open f g i ≫ ι i =
      yoneda.map (chartToLeft ι h_open f g i) ≫ f := by
  simp only [chartToSubspace, chartToLeft, Functor.map_comp, Category.assoc]
  rw [(h_open i).rep.w]

@[reassoc (attr := simp)]
theorem chartToSubspace_ι_right (i : I) :
    chartToSubspace ι h_open f g i ≫ ι i =
      yoneda.map (chartToRight ι h_open f g i) ≫ g := by
  rw [chartToSubspace_eq_snd]
  simp only [chartToRight, Functor.map_comp, Category.assoc]
  rw [(h_open i).rep.w]

theorem chart_condition (i : I) :
    yoneda.map (chartToLeft ι h_open f g i) ≫ f =
      yoneda.map (chartToRight ι h_open f g i) ≫ g :=
  (chartToSubspace_ι ι h_open f g i).symm.trans
    (chartToSubspace_ι_right ι h_open f g i)

/-- The actual natural transformation from a represented chart to `T ×[F] T'`. -/
def chartMap (i : I) : yoneda.obj (chart ι h_open f g i) ⟶ pullback f g :=
  pullback.lift (yoneda.map (chartToLeft ι h_open f g i))
    (yoneda.map (chartToRight ι h_open f g i)) (chart_condition ι h_open f g i)

@[reassoc (attr := simp)]
theorem chartMap_fst (i : I) :
    chartMap ι h_open f g i ≫ pullback.fst f g =
      yoneda.map (chartToLeft ι h_open f g i) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem chartMap_snd (i : I) :
    chartMap ι h_open f g i ≫ pullback.snd f g =
      yoneda.map (chartToRight ι h_open f g i) :=
  pullback.lift_snd _ _ _

/-- The local chart is precisely the inverse image of `X i` in `T ×[F] T'`. -/
theorem chartMap_isPullback (i : I) :
    IsPullback (chartMap ι h_open f g i) (chartToSubspace ι h_open f g i)
      (pullback.fst f g ≫ f) (ι i) := by
  have outer := (chart_isPullback ι h_open f g i).paste_horiz
    ((h_open i).rep.isPullback f).flip
  have outer' : IsPullback (yoneda.map (chartToLeft ι h_open f g i))
      (yoneda.map (chartSnd ι h_open f g i)) f
      (yoneda.map ((h_open i).rep.snd g) ≫ g) := by
    simpa only [chartToLeft, Functor.map_comp, (h_open i).rep.w] using outer
  have top : IsPullback (chartMap ι h_open f g i)
      (yoneda.map (chartSnd ι h_open f g i))
      (pullback.snd f g) (yoneda.map ((h_open i).rep.snd g)) := by
    apply IsPullback.of_right (h₁₂ := pullback.fst f g) ?_ ?_
      (IsPullback.of_hasPullback f g)
    · simpa only [chartMap_fst] using outer'
    · simp [chartToRight]
  have all := top.paste_vert ((h_open i).rep.isPullback g).flip
  simpa only [← chartToSubspace_eq_snd, ← pullback.condition] using all

theorem chartMap_open (i : I) :
    (over (@IsOpenImmersion)).presheaf (chartMap ι h_open f g i) := by
  letI := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda (C := Over S))
    (over (@IsOpenImmersion))
  exact MorphismProperty.of_isPullback (chartMap_isPullback ι h_open f g i).flip (h_open i)

/-- Open immersions in the slice are monomorphisms in the slice. -/
theorem openOver_le_monomorphisms :
    (over (@IsOpenImmersion) : MorphismProperty (Over S)) ≤
      MorphismProperty.monomorphisms (Over S) := by
  intro A B q hq
  have : IsOpenImmersion q.left := hq
  exact (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono q.left))

/-- The overlap of two represented local charts, obtained from their proved open certificates. -/
abbrev chartOverlap (i j : I) : Over S :=
  (chartMap_open ι h_open f g i).rep.pullback (chartMap ι h_open f g j)

/-- The overlap projection to the first chart. -/
abbrev chartOverlapFst (i j : I) :
    chartOverlap ι h_open f g i j ⟶ chart ι h_open f g i :=
  (chartMap_open ι h_open f g i).rep.fst' (chartMap ι h_open f g j)

/-- The overlap projection to the second chart. -/
abbrev chartOverlapSnd (i j : I) :
    chartOverlap ι h_open f g i j ⟶ chart ι h_open f g j :=
  (chartMap_open ι h_open f g i).rep.snd (chartMap ι h_open f g j)

theorem chartOverlap_condition (i j : I) :
    yoneda.map (chartOverlapFst ι h_open f g i j) ≫ chartMap ι h_open f g i =
      yoneda.map (chartOverlapSnd ι h_open f g i j) ≫ chartMap ι h_open f g j :=
  ((chartMap_open ι h_open f g i).rep.isPullback' _).w

theorem chartOverlapFst_open (i j : I) :
    IsOpenImmersion (chartOverlapFst ι h_open f g i j).left :=
  (chartMap_open ι h_open f g j).property _ _ _
    ((chartMap_open ι h_open f g i).rep.isPullback' _).flip

theorem chartOverlapFst_toLeft (i j : I) :
    chartOverlapFst ι h_open f g i j ≫ chartToLeft ι h_open f g i =
      chartOverlapSnd ι h_open f g i j ≫ chartToLeft ι h_open f g j := by
  apply yoneda.map_injective
  simpa only [Functor.map_comp, Category.assoc, chartMap_fst] using
    congrArg (fun q ↦ q ≫ pullback.fst f g) (chartOverlap_condition ι h_open f g i j)

theorem chartOverlapFst_toRight (i j : I) :
    chartOverlapFst ι h_open f g i j ≫ chartToRight ι h_open f g i =
      chartOverlapSnd ι h_open f g i j ≫ chartToRight ι h_open f g j := by
  apply yoneda.map_injective
  simpa only [Functor.map_comp, Category.assoc, chartMap_snd] using
    congrArg (fun q ↦ q ≫ pullback.snd f g) (chartOverlap_condition ι h_open f g i j)

/-- The actual transition map, with no appeal to an unproved inverse. -/
abbrev chartTransition (i j : I) :
    chartOverlap ι h_open f g i j ⟶ chartOverlap ι h_open f g j i :=
  (chartMap_open ι h_open f g i).rep.symmetry (chartMap_open ι h_open f g j).rep

@[reassoc (attr := simp)]
theorem chartTransition_fst (i j : I) :
    chartTransition ι h_open f g i j ≫ chartOverlapFst ι h_open f g j i =
      chartOverlapSnd ι h_open f g i j :=
  Functor.relativelyRepresentable.symmetry_fst _ _

@[reassoc (attr := simp)]
theorem chartTransition_snd (i j : I) :
    chartTransition ι h_open f g i j ≫ chartOverlapSnd ι h_open f g j i =
      chartOverlapFst ι h_open f g i j :=
  Functor.relativelyRepresentable.symmetry_snd _ _

/-- The overlap transition has the explicitly constructed reverse transition as inverse. -/
def chartTransitionIso (i j : I) :
    chartOverlap ι h_open f g i j ≅ chartOverlap ι h_open f g j i :=
  (chartMap_open ι h_open f g i).rep.symmetryIso (chartMap_open ι h_open f g j).rep

/-- The two test-scheme projections as a single morphism over `S`. -/
def chartToPair (i : I) : chart ι h_open f g i ⟶ T ⨯ T' :=
  prod.lift (chartToLeft ι h_open f g i) (chartToRight ι h_open f g i)

theorem chartMap_comp_eq_of_pair_eq {Z : Over S} {i j : I}
    (a : Z ⟶ chart ι h_open f g i) (b : Z ⟶ chart ι h_open f g j)
    (h : a ≫ chartToPair ι h_open f g i = b ≫ chartToPair ι h_open f g j) :
    yoneda.map a ≫ chartMap ι h_open f g i =
      yoneda.map b ≫ chartMap ι h_open f g j := by
  apply pullback.hom_ext
  · have hl : a ≫ chartToLeft ι h_open f g i = b ≫ chartToLeft ι h_open f g j := by
      simpa only [chartToPair, Category.assoc, prod.lift_fst] using
        congrArg (fun q ↦ q ≫ prod.fst) h
    simpa only [Functor.map_comp, Category.assoc, chartMap_fst] using
      congrArg yoneda.map hl
  · have hr : a ≫ chartToRight ι h_open f g i = b ≫ chartToRight ι h_open f g j := by
      simpa only [chartToPair, Category.assoc, prod.lift_snd] using
        congrArg (fun q ↦ q ≫ prod.snd) h
    simpa only [Functor.map_comp, Category.assoc, chartMap_snd] using
      congrArg yoneda.map hr

/-- Local chart intersections can be computed in the fixed test-scheme product. -/
theorem chartOverlap_isPullback_pair (i j : I) :
    IsPullback (chartOverlapFst ι h_open f g i j) (chartOverlapSnd ι h_open f g i j)
      (chartToPair ι h_open f g i) (chartToPair ι h_open f g j) := by
  have w : chartOverlapFst ι h_open f g i j ≫ chartToPair ι h_open f g i =
      chartOverlapSnd ι h_open f g i j ≫ chartToPair ι h_open f g j := by
    apply prod.hom_ext
    · simpa only [chartToPair, Category.assoc, prod.lift_fst] using
        chartOverlapFst_toLeft ι h_open f g i j
    · simpa only [chartToPair, Category.assoc, prod.lift_snd] using
        chartOverlapFst_toRight ι h_open f g i j
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s ↦ (chartMap_open ι h_open f g i).rep.lift' s.fst s.snd
      (chartMap_comp_eq_of_pair_eq ι h_open f g s.fst s.snd s.condition)) ?_ ?_ ?_)
  · intro s
    apply Functor.relativelyRepresentable.lift'_fst
  · intro s
    apply Functor.relativelyRepresentable.lift'_snd
  · intro s m hm₁ hm₂
    apply (chartMap_open ι h_open f g i).rep.hom_ext'
    · simpa only [Functor.relativelyRepresentable.lift'_fst] using hm₁
    · simpa only [Functor.relativelyRepresentable.lift'_snd] using hm₂

/-- A small index type consisting of points of the common test-scheme product that lie
in at least one chart image. The original index type `I` need not be small. -/
def chartPointIndex : Type u :=
  {x : (T ⨯ T').left | ∃ (i : I) (y : (chart ι h_open f g i).left),
    (chartToPair ι h_open f g i).left y = x}

/-- Choose a chart witnessing membership in the union of chart images. The existence proof
is the defining property of `chartPointIndex`, rather than an admitted covering theorem. -/
def chartPointIndexMap (x : chartPointIndex ι h_open f g) : I := x.property.choose

/-- The chosen point in the selected chart. -/
def chartPointIndexPoint (x : chartPointIndex ι h_open f g) :
    (chart ι h_open f g (chartPointIndexMap ι h_open f g x)).left :=
  x.property.choose_spec.choose

theorem chartPointIndexPoint_spec (x : chartPointIndex ι h_open f g) :
    (chartToPair ι h_open f g (chartPointIndexMap ι h_open f g x)).left
      (chartPointIndexPoint ι h_open f g x) = x.val :=
  x.property.choose_spec.choose_spec

/-- The selected small family has exactly the same union of point images as the whole family.
This is a statement about images in the test-scheme product, not yet a sheaf-cover assertion. -/
theorem chartPointIndex_covers_image (i : I) (y : (chart ι h_open f g i).left) :
    ∃ (j : chartPointIndex ι h_open f g)
      (z : (chart ι h_open f g (chartPointIndexMap ι h_open f g j)).left),
      (chartToPair ι h_open f g (chartPointIndexMap ι h_open f g j)).left z =
        (chartToPair ι h_open f g i).left y := by
  let j : chartPointIndex ι h_open f g :=
    ⟨(chartToPair ι h_open f g i).left y, i, y, rfl⟩
  exact ⟨j, chartPointIndexPoint ι h_open f g j, chartPointIndexPoint_spec ι h_open f g j⟩

/-- The overlaps with the selected small family cover every original chart on points. -/
theorem chartPointIndex_covers_charts (i : I) (y : (chart ι h_open f g i).left) :
    ∃ (j : chartPointIndex ι h_open f g)
      (z : (chartOverlap ι h_open f g i (chartPointIndexMap ι h_open f g j)).left),
      (chartOverlapFst ι h_open f g i (chartPointIndexMap ι h_open f g j)).left z = y := by
  obtain ⟨j, z, hz⟩ := chartPointIndex_covers_image ι h_open f g i y
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback
    ((chartOverlap_isPullback_pair ι h_open f g i (chartPointIndexMap ι h_open f g j)).map
      (Over.forget S)) y z hz.symm
  exact ⟨j, p, hp⟩

/-- The selected overlaps form an actual Zariski open cover of each original chart. -/
def chartPointCover (i : I) : Scheme.OpenCover (chart ι h_open f g i).left where
  I₀ := chartPointIndex ι h_open f g
  X j := (chartOverlap ι h_open f g i (chartPointIndexMap ι h_open f g j)).left
  f j := (chartOverlapFst ι h_open f g i (chartPointIndexMap ι h_open f g j)).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨chartPointIndex_covers_charts ι h_open f g i,
      fun j ↦ chartOverlapFst_open ι h_open f g i (chartPointIndexMap ι h_open f g j)⟩

/-- The point-selected overlaps form an fppf covering sieve in the slice. -/
theorem chartPointCover_mem (i : I) :
    Sieve.ofArrows
      (fun j ↦ chartOverlap ι h_open f g i (chartPointIndexMap ι h_open f g j))
      (fun j ↦ chartOverlapFst ι h_open f g i (chartPointIndexMap ι h_open f g j)) ∈
        (Scheme.fppfTopology.over S) (chart ι h_open f g i) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
    _ (chartPointCover ι h_open f g i).mem_grothendieckTopology

section Gluing

variable {J : Type u} (e : J → I)

set_option backward.isDefEq.respectTransparency false in
/-- Gluing data in the slice for a small subfamily of the local charts.

The map `e` does not assert coverage. Selecting a covering small subfamily of an
arbitrary `I : Type v` is a separate obligation in the global representability proof.
-/
abbrev chartOverGlueData : CategoryTheory.GlueData (Over S) where
  J := J
  U j := chart ι h_open f g (e j)
  V := fun (i, j) ↦ chartOverlap ι h_open f g (e i) (e j)
  f i j := chartOverlapFst ι h_open f g (e i) (e j)
  f_mono i j := by
    apply openOver_le_monomorphisms
    exact (chartMap_open ι h_open f g (e j)).property _ _ _
      ((chartMap_open ι h_open f g (e i)).rep.isPullback' _).flip
  f_id i := MorphismProperty.isIso_fst'_self openOver_le_monomorphisms
    (chartMap_open ι h_open f g (e i))
  t i j := chartTransition ι h_open f g (e i) (e j)
  t_id i := by
    apply (chartMap_open ι h_open f g (e i)).rep.hom_ext' <;>
      simp [chartTransition,
        MorphismProperty.fst'_self_eq_snd openOver_le_monomorphisms
          (chartMap_open ι h_open f g (e i))]
  t' i j k := Functor.relativelyRepresentable.lift₃ _ _ _
    (Functor.relativelyRepresentable.pullback₃.p₂ _ _ _)
    (Functor.relativelyRepresentable.pullback₃.p₃ _ _ _)
    (Functor.relativelyRepresentable.pullback₃.p₁ _ _ _) (by simp) (by simp)
  t_fac i j k := by
    apply (chartMap_open ι h_open f g (e j)).rep.hom_ext' <;>
      simp [chartTransition, chartOverlapFst]
  cocycle i j k := by
    apply Functor.relativelyRepresentable.pullback₃.hom_ext <;> simp

/-- The scheme gluing data obtained by forgetting the slice structure. -/
abbrev chartGlueData : Scheme.GlueData where
  toGlueData := (chartOverGlueData ι h_open f g e).mapGlueData (Over.forget S)
  f_open i j := (chartMap_open ι h_open f g (e j)).property _ _ _
    ((chartMap_open ι h_open f g (e i)).rep.isPullback' _).flip

local instance : HasMulticoequalizer (chartGlueData ι h_open f g e).toGlueData.diagram :=
  Scheme.GlueData.instHasMulticoequalizerDiagram (chartGlueData ι h_open f g e)

/-- The glued scheme of a small subfamily. This does not assert that it represents the whole
pullback presheaf unless that subfamily covers it. -/
abbrev chartGlued : Scheme.{u} := (chartGlueData ι h_open f g e).glued

/-- The base map is descended from the actual maps of the local charts to `S`. -/
def chartGluedToBase : chartGlued ι h_open f g e ⟶ S :=
  Multicoequalizer.desc (chartGlueData ι h_open f g e).toGlueData.diagram S
    (fun j ↦ (chart ι h_open f g (e j)).hom) (by
      rintro ⟨i, j⟩
      change (chartOverlapFst ι h_open f g (e i) (e j)).left ≫
          (chart ι h_open f g (e i)).hom =
        ((chartTransition ι h_open f g (e i) (e j)).left ≫
          (chartOverlapFst ι h_open f g (e j) (e i)).left) ≫
          (chart ι h_open f g (e j)).hom
      simp only [Category.assoc, CategoryTheory.Over.w])

/-- The gluing of the chosen subfamily, equipped with its descended structure over `S`. -/
abbrev chartGluedOver : Over S := Over.mk (chartGluedToBase ι h_open f g e)

@[reassoc (attr := simp)]
theorem chartGlued_ι_toBase (j : J) :
    (chartGlueData ι h_open f g e).ι j ≫ chartGluedToBase ι h_open f g e =
      (chart ι h_open f g (e j)).hom :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The inclusions of the local charts in the glued scheme, as morphisms over `S`. -/
def chartGluedι (j : J) : chart ι h_open f g (e j) ⟶ chartGluedOver ι h_open f g e :=
  Over.homMk ((chartGlueData ι h_open f g e).ι j) (chartGlued_ι_toBase ι h_open f g e j)

/-- The inclusions identify the two projections of every chart overlap. -/
theorem chartGlued_overlap (i j : J) :
    chartOverlapFst ι h_open f g (e i) (e j) ≫ chartGluedι ι h_open f g e i =
      chartOverlapSnd ι h_open f g (e i) (e j) ≫ chartGluedι ι h_open f g e j := by
  apply Over.OverMorphism.ext
  exact ((chartGlueData ι h_open f g e).glue_condition i j).symm.trans
    (by
      change (chartTransition ι h_open f g (e i) (e j)).left ≫
        (chartOverlapFst ι h_open f g (e j) (e i)).left ≫
          (chartGlueData ι h_open f g e).ι j = _
      rw [← Category.assoc, ← Over.comp_left, chartTransition_fst]
      rfl)

set_option backward.defeqAttrib.useBackward true in
/-- Maps into two local charts that agree in the pullback presheaf agree after gluing. -/
theorem chartGlued_comp_eq {Z : Over S} {i j : J}
    (a : Z ⟶ chart ι h_open f g (e i)) (b : Z ⟶ chart ι h_open f g (e j))
    (h : yoneda.map a ≫ chartMap ι h_open f g (e i) =
      yoneda.map b ≫ chartMap ι h_open f g (e j)) :
    a ≫ chartGluedι ι h_open f g e i = b ≫ chartGluedι ι h_open f g e j := by
  rw [← (chartMap_open ι h_open f g (e i)).rep.lift'_fst a b h, Category.assoc]
  conv_rhs => rw [← (chartMap_open ι h_open f g (e i)).rep.lift'_snd a b h, Category.assoc]
  exact congrArg (fun q ↦ (chartMap_open ι h_open f g (e i)).rep.lift' a b h ≫ q)
    (chartGlued_overlap ι h_open f g e i j)

/-- A scheme-level form of compatibility of chart inclusions, using the fixed product. -/
theorem chartGlued_comp_eq_left {Z : Scheme.{u}} {i j : J}
    (a : Z ⟶ (chart ι h_open f g (e i)).left)
    (b : Z ⟶ (chart ι h_open f g (e j)).left)
    (h : a ≫ (chartToPair ι h_open f g (e i)).left =
      b ≫ (chartToPair ι h_open f g (e j)).left) :
    a ≫ (chartGlueData ι h_open f g e).ι i =
      b ≫ (chartGlueData ι h_open f g e).ι j := by
  let Z' : Over S := Over.mk (a ≫ (chart ι h_open f g (e i)).hom)
  let a' : Z' ⟶ chart ι h_open f g (e i) := Over.homMk a rfl
  have hb : b ≫ (chart ι h_open f g (e j)).hom = Z'.hom := by
    change b ≫ (chart ι h_open f g (e j)).hom = a ≫ (chart ι h_open f g (e i)).hom
    have hh := congrArg (fun q ↦ q ≫ (T ⨯ T').hom) h
    simpa only [Category.assoc, CategoryTheory.Over.w] using hh.symm
  let b' : Z' ⟶ chart ι h_open f g (e j) := Over.homMk b hb
  have hp : a' ≫ chartToPair ι h_open f g (e i) =
      b' ≫ chartToPair ι h_open f g (e j) := Over.OverMorphism.ext h
  exact congrArg CommaMorphism.left (chartGlued_comp_eq ι h_open f g e a' b'
    (chartMap_comp_eq_of_pair_eq ι h_open f g a' b' hp))

/-- Descend compatible scheme morphisms from the local charts. -/
def chartGluedDescLeft (W : Scheme.{u}) (k : ∀ j, (chart ι h_open f g (e j)).left ⟶ W)
    (hk : ∀ i j, (chartOverlapFst ι h_open f g (e i) (e j)).left ≫ k i =
      (chartTransition ι h_open f g (e i) (e j) ≫
        chartOverlapFst ι h_open f g (e j) (e i)).left ≫ k j) :
    chartGlued ι h_open f g e ⟶ W :=
  Multicoequalizer.desc (chartGlueData ι h_open f g e).toGlueData.diagram W k
    (by rintro ⟨i, j⟩; exact hk i j)

@[reassoc (attr := simp)]
theorem chartGluedι_descLeft (W : Scheme.{u})
    (k : ∀ j, (chart ι h_open f g (e j)).left ⟶ W)
    (hk : ∀ i j, (chartOverlapFst ι h_open f g (e i) (e j)).left ≫ k i =
      (chartTransition ι h_open f g (e i) (e j) ≫
        chartOverlapFst ι h_open f g (e j) (e i)).left ≫ k j) (j : J) :
    (chartGlueData ι h_open f g e).ι j ≫ chartGluedDescLeft ι h_open f g e W k hk = k j :=
  Multicoequalizer.π_desc (chartGlueData ι h_open f g e).toGlueData.diagram W k _ j

/-- Descend compatible morphisms from the chosen charts in the slice over `S`. -/
def chartGluedDesc (W : Over S) (k : ∀ j, chart ι h_open f g (e j) ⟶ W)
    (hk : ∀ i j, chartOverlapFst ι h_open f g (e i) (e j) ≫ k i =
      chartTransition ι h_open f g (e i) (e j) ≫
        chartOverlapFst ι h_open f g (e j) (e i) ≫ k j) :
    chartGluedOver ι h_open f g e ⟶ W :=
  Over.homMk
    (chartGluedDescLeft ι h_open f g e W.left (fun j ↦ (k j).left) (by
      intro i j
      simpa only [Over.comp_left, Category.assoc] using congrArg CommaMorphism.left (hk i j)))
    (by
      apply Multicoequalizer.hom_ext (chartGlueData ι h_open f g e).toGlueData.diagram
      intro j
      change J at j
      exact (congrArg (fun q ↦ q ≫ W.hom)
        (chartGluedι_descLeft ι h_open f g e W.left (fun j ↦ (k j).left) _ j)).trans
          ((k j).w.trans (chartGlued_ι_toBase ι h_open f g e j).symm))

@[reassoc (attr := simp)]
theorem chartGluedι_desc (W : Over S) (k : ∀ j, chart ι h_open f g (e j) ⟶ W)
    (hk : ∀ i j, chartOverlapFst ι h_open f g (e i) (e j) ≫ k i =
      chartTransition ι h_open f g (e i) (e j) ≫
        chartOverlapFst ι h_open f g (e j) (e i) ≫ k j) (j : J) :
    chartGluedι ι h_open f g e j ≫ chartGluedDesc ι h_open f g e W k hk = k j := by
  apply Over.OverMorphism.ext
  exact chartGluedι_descLeft ι h_open f g e W.left (fun j ↦ (k j).left) (by
    intro i j
    simpa only [Over.comp_left, Category.assoc] using congrArg CommaMorphism.left (hk i j)) j

/-- Maps from the glued object over `S` are determined on the local charts. -/
theorem chartGlued_hom_ext {W : Over S} {a b : chartGluedOver ι h_open f g e ⟶ W}
    (h : ∀ j, chartGluedι ι h_open f g e j ≫ a = chartGluedι ι h_open f g e j ≫ b) :
    a = b := by
  apply Over.OverMorphism.ext
  apply Multicoequalizer.hom_ext (chartGlueData ι h_open f g e).toGlueData.diagram
  intro j
  exact congrArg CommaMorphism.left (h j)

/-- The first test-scheme projection descended from the local charts. -/
def chartGluedToLeft : chartGluedOver ι h_open f g e ⟶ T :=
  chartGluedDesc ι h_open f g e T (fun j ↦ chartToLeft ι h_open f g (e j)) (by
    intro i j
    rw [← Category.assoc, chartTransition_fst]
    exact chartOverlapFst_toLeft ι h_open f g (e i) (e j))

/-- The second test-scheme projection descended from the local charts. -/
def chartGluedToRight : chartGluedOver ι h_open f g e ⟶ T' :=
  chartGluedDesc ι h_open f g e T' (fun j ↦ chartToRight ι h_open f g (e j)) (by
    intro i j
    rw [← Category.assoc, chartTransition_fst]
    exact chartOverlapFst_toRight ι h_open f g (e i) (e j))

@[reassoc (attr := simp)]
theorem chartGluedι_toLeft (j : J) :
    chartGluedι ι h_open f g e j ≫ chartGluedToLeft ι h_open f g e =
      chartToLeft ι h_open f g (e j) :=
  chartGluedι_desc _ _ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem chartGluedι_toRight (j : J) :
    chartGluedι ι h_open f g e j ≫ chartGluedToRight ι h_open f g e =
      chartToRight ι h_open f g (e j) :=
  chartGluedι_desc _ _ _ _ _ _ _ _ _

/-- The inclusions of the glued charts form an fppf covering in the slice. -/
theorem chartGlued_cover_mem :
    Sieve.ofArrows (fun j ↦ chart ι h_open f g (e j)) (chartGluedι ι h_open f g e) ∈
      (Scheme.fppfTopology.over S) (chartGluedOver ι h_open f g e) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
    _ (chartGlueData ι h_open f g e).openCover.mem_grothendieckTopology

/-- Descent for `F` proves compatibility of the two descended test-scheme projections. -/
theorem chartGlued_condition (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) :
    yoneda.map (chartGluedToLeft ι h_open f g e) ≫ f =
      yoneda.map (chartGluedToRight ι h_open f g e) ≫ g := by
  apply yonedaEquiv.injective
  suffices h :
      (↾fun _ : PUnit.{u + 1} ↦ yonedaEquiv (yoneda.map (chartGluedToLeft ι h_open f g e) ≫ f) :
        PUnit.{u + 1} ⟶ F.obj (Opposite.op (chartGluedOver ι h_open f g e))) =
      (↾fun _ : PUnit.{u + 1} ↦
        yonedaEquiv (yoneda.map (chartGluedToRight ι h_open f g e) ≫ g)) by
    exact ConcreteCategory.congr_hom h PUnit.unit
  apply hF.hom_ext_ofArrows (chartGluedι ι h_open f g e)
    (chartGlued_cover_mem ι h_open f g e)
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  change F.map (chartGluedι ι h_open f g e j).op
      (yonedaEquiv (yoneda.map (chartGluedToLeft ι h_open f g e) ≫ f)) =
    F.map (chartGluedι ι h_open f g e j).op
      (yonedaEquiv (yoneda.map (chartGluedToRight ι h_open f g e) ≫ g))
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
  apply congrArg yonedaEquiv
  simpa only [← Functor.map_comp_assoc, chartGluedι_toLeft, chartGluedι_toRight] using
    chart_condition ι h_open f g (e j)

/-- The actual map from the glued subfamily to the desired pullback presheaf.
It is not asserted to be an isomorphism without a covering hypothesis. -/
def chartGluedMap (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) :
    yoneda.obj (chartGluedOver ι h_open f g e) ⟶ pullback f g :=
  pullback.lift (yoneda.map (chartGluedToLeft ι h_open f g e))
    (yoneda.map (chartGluedToRight ι h_open f g e)) (chartGlued_condition ι h_open f g e hF)

@[reassoc (attr := simp)]
theorem chartGluedι_map (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) (j : J) :
    yoneda.map (chartGluedι ι h_open f g e j) ≫ chartGluedMap ι h_open f g e hF =
      chartMap ι h_open f g (e j) := by
  apply pullback.hom_ext <;>
    simp only [chartGluedMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      chartMap_fst, chartMap_snd, ← Functor.map_comp, chartGluedι_toLeft, chartGluedι_toRight]

/-- Local injectivity of the glued map follows from compatibility on all chart overlaps. -/
theorem chartGluedMap_locallyInjective
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (chartGluedMap ι h_open f g e hF) := by
  constructor
  rintro ⟨U⟩ (a b : U ⟶ chartGluedOver ι h_open f g e) h
  let J := Scheme.fppfTopology.over S
  have mem := chartGlued_cover_mem ι h_open f g e
  refine J.superset_covering ?_ (J.intersection_covering
    (J.pullback_stable a mem) (J.pullback_stable b mem))
  rintro V t ⟨⟨W₁, a₁, _, ⟨i⟩, fac₁⟩, ⟨W₂, b₁, _, ⟨j⟩, fac₂⟩⟩
  change t ≫ a = t ≫ b
  have hh : (chartGluedMap ι h_open f g e hF).app _ (t ≫ a) =
      (chartGluedMap ι h_open f g e hF).app _ (t ≫ b) := by
    exact ((chartGluedMap ι h_open f g e hF).naturality_apply t.op a).trans
      ((congrArg ((pullback f g).map t.op) h).trans
        ((chartGluedMap ι h_open f g e hF).naturality_apply t.op b).symm)
  rw [← fac₁, ← fac₂] at hh ⊢
  apply chartGlued_comp_eq ι h_open f g e
  apply yonedaEquiv.injective
  rw [← chartGluedι_map ι h_open f g e hF i,
    ← chartGluedι_map ι h_open f g e hF j]
  change (chartGluedMap ι h_open f g e hF).app _
      ((𝟙 V ≫ a₁) ≫ chartGluedι ι h_open f g e i) =
    (chartGluedMap ι h_open f g e hF).app _ ((𝟙 V ≫ b₁) ≫ chartGluedι ι h_open f g e j)
  simpa only [Category.id_comp] using hh

/-- A small family whose overlaps cover each original chart locally covers its sections. -/
theorem chartGluedMap_image_covers_chart_of_cover
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (hcover : ∀ i, Sieve.ofArrows
      (fun j ↦ chartOverlap ι h_open f g i (e j))
      (fun j ↦ chartOverlapFst ι h_open f g i (e j)) ∈
        (Scheme.fppfTopology.over S) (chart ι h_open f g i))
    (i : I) {U : Over S} (a : U ⟶ chart ι h_open f g i) :
    Presheaf.imageSieve (chartGluedMap ι h_open f g e hF)
      ((chartMap ι h_open f g i).app (Opposite.op U) a) ∈
        (Scheme.fppfTopology.over S) U := by
  let site := Scheme.fppfTopology.over S
  apply site.superset_covering ?_ (site.pullback_stable a (hcover i))
  rintro V t ⟨W, p, _, ⟨j⟩, fac⟩
  let l : V ⟶ chartGluedOver ι h_open f g e :=
    p ≫ chartOverlapSnd ι h_open f g i (e j) ≫ chartGluedι ι h_open f g e j
  refine ⟨l, ?_⟩
  have h₁ :
      (chartGluedMap ι h_open f g e hF).app (Opposite.op V)
        ((p ≫ chartOverlapSnd ι h_open f g i (e j)) ≫ chartGluedι ι h_open f g e j) =
      (chartMap ι h_open f g (e j)).app _ (p ≫ chartOverlapSnd ι h_open f g i (e j)) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (chartGluedι_map ι h_open f g e hF j) (Opposite.op V)) _
  have h₂ :
      (chartMap ι h_open f g (e j)).app (Opposite.op V)
        (p ≫ chartOverlapSnd ι h_open f g i (e j)) =
      (chartMap ι h_open f g i).app _ (p ≫ chartOverlapFst ι h_open f g i (e j)) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (chartOverlap_condition ι h_open f g i (e j)).symm (Opposite.op V)) p
  rw [fac] at h₂
  have h₁' : (chartGluedMap ι h_open f g e hF).app (Opposite.op V) l =
      (chartMap ι h_open f g (e j)).app _ (p ≫ chartOverlapSnd ι h_open f g i (e j)) := by
    simpa only [l, Category.assoc] using h₁
  exact h₁'.trans (h₂.trans ((chartMap ι h_open f g i).naturality_apply t.op a))

end Gluing

/-- Every original chart is locally covered by the actual point-selected glued family. -/
theorem chartGluedMap_image_covers_chart
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (i : I) {U : Over S} (a : U ⟶ chart ι h_open f g i) :
    Presheaf.imageSieve
      (chartGluedMap ι h_open f g (chartPointIndexMap ι h_open f g) hF)
      ((chartMap ι h_open f g i).app (Opposite.op U) a) ∈
        (Scheme.fppfTopology.over S) U :=
  chartGluedMap_image_covers_chart_of_cover ι h_open f g
    (chartPointIndexMap ι h_open f g) hF (chartPointCover_mem ι h_open f g) i a

variable {Z : Over S} (a : Z ⟶ T) (b : Z ⟶ T') (i : I)
  (s : yoneda.obj Z ⟶ (X i).functorOfPoints)
  (ha : s ≫ ι i = yoneda.map a ≫ f)
  (hb : s ≫ ι i = yoneda.map b ≫ g)

/-- The actual lift to a local chart of two maps and their common section in `X i`. -/
def chartLift : Z ⟶ chart ι h_open f g i :=
  (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
    ((h_open i).rep.fst f)).lift'
      ((h_open i).rep.lift s a ha) ((h_open i).rep.lift s b hb) (by simp)

@[reassoc (attr := simp)]
theorem chartLift_fst :
    chartLift ι h_open f g a b i s ha hb ≫ chartFst ι h_open f g i =
      (h_open i).rep.lift s a ha := by
  apply Functor.relativelyRepresentable.lift'_fst

@[reassoc (attr := simp)]
theorem chartLift_snd :
    chartLift ι h_open f g a b i s ha hb ≫ chartSnd ι h_open f g i =
      (h_open i).rep.lift s b hb := by
  apply Functor.relativelyRepresentable.lift'_snd

@[reassoc (attr := simp)]
theorem chartLift_toLeft :
    chartLift ι h_open f g a b i s ha hb ≫ chartToLeft ι h_open f g i = a := by
  simp [chartToLeft, ← Category.assoc]

@[reassoc (attr := simp)]
theorem chartLift_toRight :
    chartLift ι h_open f g a b i s ha hb ≫ chartToRight ι h_open f g i = b := by
  simp [chartToRight, ← Category.assoc]

@[reassoc (attr := simp)]
theorem chartLift_toSubspace :
    yoneda.map (chartLift ι h_open f g a b i s ha hb) ≫
      chartToSubspace ι h_open f g i = s := by
  simp only [chartToSubspace, ← Functor.map_comp_assoc, chartLift_fst]
  apply Functor.relativelyRepresentable.lift_fst

include ι h_open in
/-- The projections to the test schemes and the open subspace determine a local chart map. -/
theorem chart_hom_ext {a b : Z ⟶ chart ι h_open f g i}
    (hl : a ≫ chartToLeft ι h_open f g i = b ≫ chartToLeft ι h_open f g i)
    (hr : a ≫ chartToRight ι h_open f g i = b ≫ chartToRight ι h_open f g i)
    (hs : yoneda.map a ≫ chartToSubspace ι h_open f g i =
      yoneda.map b ≫ chartToSubspace ι h_open f g i) : a = b := by
  apply Functor.relativelyRepresentable.hom_ext'
    (Functor.relativelyRepresentable.of_diag (X i).representableDiagonal
      ((h_open i).rep.fst f))
  · apply (h_open i).rep.hom_ext
    · simpa only [Functor.map_comp, Category.assoc, chartToSubspace, chartFst] using hs
    · exact hl
  · apply (h_open i).rep.hom_ext
    · change yoneda.map (a ≫ chartSnd ι h_open f g i) ≫ (h_open i).rep.fst g =
        yoneda.map (b ≫ chartSnd ι h_open f g i) ≫ (h_open i).rep.fst g
      simpa only [Functor.map_comp, Category.assoc, ← chartToSubspace_eq_snd] using hs
    · exact hr

include ha hb in
/-- The local chart represents triples with a common lift to `X i`. -/
theorem chartLift_existsUnique :
    ∃! l : Z ⟶ chart ι h_open f g i,
      l ≫ chartToLeft ι h_open f g i = a ∧
      l ≫ chartToRight ι h_open f g i = b ∧
      yoneda.map l ≫ chartToSubspace ι h_open f g i = s := by
  refine ⟨chartLift ι h_open f g a b i s ha hb, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact chartLift_toLeft ι h_open f g a b i s ha hb
  · exact chartLift_toRight ι h_open f g a b i s ha hb
  · exact chartLift_toSubspace ι h_open f g a b i s ha hb
  · intro l hl
    apply chart_hom_ext ι h_open f g i
    · exact hl.1.trans (chartLift_toLeft ι h_open f g a b i s ha hb).symm
    · exact hl.2.1.trans (chartLift_toRight ι h_open f g a b i s ha hb).symm
    · exact hl.2.2.trans (chartLift_toSubspace ι h_open f g a b i s ha hb).symm

/-- Pullbacks of the two test-scheme functors over the sheaf are sheaves. -/
theorem testPullback_isSheaf
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (pullback f g) := by
  apply ObjectProperty.prop_limit
    (Presheaf.IsSheaf (Scheme.fppfTopology.over S) (A := Type u)) (cospan f g)
  rintro (_ | _ | _) <;>
    first | exact hF | exact ofOver_isSheaf T | exact ofOver_isSheaf T'

section Covering

variable (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
variable (c : Cofan (fun i ↦
    (⟨(X i).functorOfPoints, (X i).isSheaf⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))))
variable (hc : IsColimit c)
variable (h_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
    (Cofan.IsColimit.desc hc (fun i ↦
      (⟨ι i⟩ : (⟨(X i).functorOfPoints, (X i).isSheaf⟩ :
        Sheaf (Scheme.fppfTopology.over S) (Type u)) ⟶
          (⟨F, hF⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))))).hom)

include hF c hc h_surj in
/-- The original local charts cover the pullback presheaf in the fppf topology. -/
theorem chartMap_cover {U : (Over S)ᵒᵖ} (x : (pullback f g).obj U) :
    (familyImage (chartMap ι h_open f g)).sieveOfSection x ∈
      (Scheme.fppfTopology.over S) U.unop :=
  familyImage_pullback_cover ι (Scheme.fppfTopology.over S) (pullback.fst f g ≫ f)
    (chartMap ι h_open f g) (chartToSubspace ι h_open f g)
    (chartMap_isPullback ι h_open f g)
    (fun _ y ↦ cofanDescImage_cover (Scheme.fppfTopology.over S) c hc
      (B := ⟨F, hF⟩) (fun i ↦ ⟨ι i⟩) h_surj y) x

include c hc h_surj in
/-- The map from the glued small family is locally surjective under the original hypotheses. -/
theorem chartGluedMap_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (chartGluedMap ι h_open f g (chartPointIndexMap ι h_open f g) hF) := by
  constructor
  intro U x
  let J := Scheme.fppfTopology.over S
  apply J.transitive (chartMap_cover ι h_open f g hF c hc h_surj x)
  intro V t ht
  obtain ⟨i, a, ha⟩ := ht
  rw [Presheaf.pullback_imageSieve, ← ha]
  exact chartGluedMap_image_covers_chart ι h_open f g hF i a

include c hc h_surj in
/-- Local bijectivity proves the glued map is an isomorphism; its inverse is not assumed. -/
theorem chartGluedMap_isIso :
    IsIso (chartGluedMap ι h_open f g (chartPointIndexMap ι h_open f g) hF) := by
  let J := Scheme.fppfTopology.over S
  let A : Sheaf J (Type u) :=
    ⟨yoneda.obj (chartGluedOver ι h_open f g (chartPointIndexMap ι h_open f g)),
      ofOver_isSheaf _⟩
  let B : Sheaf J (Type u) := ⟨pullback f g, testPullback_isSheaf f g hF⟩
  let m : A ⟶ B := ⟨chartGluedMap ι h_open f g (chartPointIndexMap ι h_open f g) hF⟩
  haveI : Sheaf.IsLocallyInjective m :=
    chartGluedMap_locallyInjective ι h_open f g _ hF
  haveI : Sheaf.IsLocallySurjective m :=
    chartGluedMap_locallySurjective ι h_open f g hF c hc h_surj
  haveI : IsIso m := (Sheaf.isLocallyBijective_iff_isIso m).mp ⟨inferInstance, inferInstance⟩
  exact inferInstanceAs (IsIso ((sheafToPresheaf J (Type u)).map m))

include c hc h_surj in
/-- The actual glued scheme represents the pullback of any two maps from test schemes. -/
theorem chartGlued_isPullback :
    IsPullback
      (yoneda.map (chartGluedToLeft ι h_open f g (chartPointIndexMap ι h_open f g)))
      (yoneda.map (chartGluedToRight ι h_open f g (chartPointIndexMap ι h_open f g))) f g := by
  letI := chartGluedMap_isIso ι h_open f g hF c hc h_surj
  exact IsPullback.of_iso_pullback
    ⟨chartGlued_condition ι h_open f g (chartPointIndexMap ι h_open f g) hF⟩
    (asIso (chartGluedMap ι h_open f g (chartPointIndexMap ι h_open f g) hF))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

include hF ι h_open c hc h_surj in
/-- Representability of the diagonal, derived from the actual glued pullback schemes. -/
theorem representableDiagonal : yoneda.relativelyRepresentable (Limits.diag F) := by
  apply Functor.relativelyRepresentable.diag_of_map_from_obj
  intro T f T' g
  exact ⟨chartGluedOver ι h_open f g (chartPointIndexMap ι h_open f g),
    chartGluedToRight ι h_open f g (chartPointIndexMap ι h_open f g),
    yoneda.map (chartGluedToLeft ι h_open f g (chartPointIndexMap ι h_open f g)),
    chartGlued_isPullback ι h_open f g hF c hc h_surj⟩

variable {V : Over S} (k : yoneda.obj V ⟶ F ⨯ F)

/-- A scheme over `S` representing a diagonal pullback. The selected existence certificate
is fully proved from the chart gluing, including its universal property. -/
abbrev diagonalPullback : Over S :=
  (representableDiagonal ι h_open hF c hc h_surj).pullback k

/-- The actual projection of the diagonal pullback to `F`. -/
abbrev diagonalPullbackFst : yoneda.obj (diagonalPullback ι h_open hF c hc h_surj k) ⟶ F :=
  (representableDiagonal ι h_open hF c hc h_surj).fst k

/-- The actual projection of the diagonal pullback to the test scheme. -/
abbrev diagonalPullbackSnd : diagonalPullback ι h_open hF c hc h_surj k ⟶ V :=
  (representableDiagonal ι h_open hF c hc h_surj).snd k

/-- The constructed diagonal pullback has the full pullback universal property. -/
theorem diagonalPullback_isPullback :
    IsPullback (diagonalPullbackFst ι h_open hF c hc h_surj k)
      (yoneda.map (diagonalPullbackSnd ι h_open hF c hc h_surj k)) (Limits.diag F) k :=
  (representableDiagonal ι h_open hF c hc h_surj).isPullback k

/-- The universal lift into the diagonal pullback, extracted only from its proved limit. -/
def diagonalPullbackLift {W : Over S} (a : yoneda.obj W ⟶ F) (b : W ⟶ V)
    (h : a ≫ Limits.diag F = yoneda.map b ≫ k) :
    W ⟶ diagonalPullback ι h_open hF c hc h_surj k :=
  (representableDiagonal ι h_open hF c hc h_surj).lift a b h

@[reassoc (attr := simp)]
theorem diagonalPullbackLift_fst {W : Over S} (a : yoneda.obj W ⟶ F) (b : W ⟶ V)
    (h : a ≫ Limits.diag F = yoneda.map b ≫ k) :
    yoneda.map (diagonalPullbackLift ι h_open hF c hc h_surj k a b h) ≫
      diagonalPullbackFst ι h_open hF c hc h_surj k = a :=
  Functor.relativelyRepresentable.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem diagonalPullbackLift_snd {W : Over S} (a : yoneda.obj W ⟶ F) (b : W ⟶ V)
    (h : a ≫ Limits.diag F = yoneda.map b ≫ k) :
    diagonalPullbackLift ι h_open hF c hc h_surj k a b h ≫
      diagonalPullbackSnd ι h_open hF c hc h_surj k = b :=
  Functor.relativelyRepresentable.lift_snd _ _ _ _

end Covering

end AlgebraicGeometry.AlgebraicSpace.OpenCover
