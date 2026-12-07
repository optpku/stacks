module

public import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenImmersion
public import ReasLib.CategoryTheory.GlueData
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping properties of glued locally ringed spaces

Mathlib's `LocallyRingedSpace.GlueData` owns the glued object, its open charts, and their
overlaps. The generic categorical layer owns the outgoing mapping property; this file supplies
canonical chart-preimage descent data and the complementary incoming mapping property for
arbitrary literal source opens. The canonical chart-preimage construction is a normalized
subclass of incoming data, not a claim that every chosen source cover is definitionally that
cover. Chart maps reuse the canonical open-immersion restriction API.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.GlueData

variable (D : LocallyRingedSpace.GlueData.{u})

/-- The outgoing gluing equivalence inherited from the categorical glue-data owner. -/
@[stacks 01JB "categorical gluing descent equivalence"]
noncomputable abbrev homEquiv (Y : LocallyRingedSpace.{u}) :=
  D.toGlueData.homEquiv Y

/-- Incoming descent data for a morphism to a glued locally ringed space. -/
@[stacks 01JB "incoming descent"]
structure IncomingDescent (Y : LocallyRingedSpace.{u}) where
  /-- The source open mapping to the `i`-th chart. -/
  V : D.J → Opens Y
  /-- The source opens cover the source. -/
  isOpenCover : IsOpenCover V
  /-- The local map to the corresponding chart. -/
  g (i : D.J) : Y.restrict (V i).isOpenEmbedding ⟶ D.U i
  /-- The comparison from a source-chart intersection to the corresponding overlap. -/
  overlap (i j : D.J) :
    pullback (Y.ofRestrict (V i).isOpenEmbedding)
      (Y.ofRestrict (V j).isOpenEmbedding) ⟶ D.V (i, j)
  /-- The source-chart intersection is the inverse image of the overlap in the `i`-th chart. -/
  overlap_isPullback (i j : D.J) :
    IsPullback (overlap i j)
      (pullback.fst (Y.ofRestrict (V i).isOpenEmbedding)
        (Y.ofRestrict (V j).isOpenEmbedding)) (D.f i j) (g i)
  /-- The two local chart maps agree through the overlap transition. -/
  overlap_compat (i j : D.J) :
    CommSq (overlap i j ≫ D.t i j)
      (pullback.snd (Y.ofRestrict (V i).isOpenEmbedding)
        (Y.ofRestrict (V j).isOpenEmbedding)) (D.f j i) (g j)

/-- The inverse image in `Y` of the `i`-th chart of a glued locally ringed space. -/
@[stacks 01JB "inverse image of a gluing chart"]
def chartPreimage {Y : LocallyRingedSpace.{u}} (h : Y ⟶ D.glued) (i : D.J) : Opens Y :=
  (Opens.map h.base).obj (D.ι i).opensRange

/-- The inverse images of the gluing charts cover the source. -/
@[stacks 01JB "gluing-chart preimages cover"]
theorem chartPreimage_isOpenCover {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) :
    IsOpenCover (D.chartPreimage h) := by
  apply IsOpenCover.mk
  apply top_le_iff.mp
  intro y _
  obtain ⟨i, x, hx⟩ := D.ι_jointly_surjective (h.base y)
  exact (le_iSup (D.chartPreimage h) i) (show y ∈ D.chartPreimage h i from ⟨x, hx⟩)

/-- The composite from an inverse-image chart of `Y` to the glued space has image in the
corresponding target chart. -/
@[stacks 01JB "gluing-chart preimage range"]
theorem chartPreimage_range_subset {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    Set.range
        ((Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding ≫ h).base) ⊆
      Set.range (D.ι i).base := by
  rintro _ ⟨x, rfl⟩
  exact x.property

/-- The canonical restriction of a morphism into a glued space to the inverse image of one
target chart. -/
@[stacks 01JB "restriction to a gluing chart"]
noncomputable def chartPreimageMap {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    Y.restrict (D.chartPreimage h i).isOpenEmbedding ⟶ D.U i :=
  h.restrictToOpenImmersion (D.chartPreimage h i) (D.ι i)
    (D.chartPreimage_range_subset h i)

/-- The canonical chart restriction followed by its chart inclusion is the original morphism on
the inverse-image open. -/
@[reassoc (attr := simp), stacks 01JB]
theorem chartPreimageMap_ι {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    D.chartPreimageMap h i ≫ D.ι i =
      Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding ≫ h := by
  exact Hom.restrictToOpenImmersion.fac _ _ _ _

/-- A morphism into a glued space has a unique restriction to each inverse-image chart. -/
@[stacks 01JB "restriction to a gluing chart"]
theorem existsUnique_chartPreimageMap {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    ∃! g : Y.restrict (D.chartPreimage h i).isOpenEmbedding ⟶ D.U i,
      g ≫ D.ι i =
        Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding ≫ h := by
  refine ⟨D.chartPreimageMap h i, D.chartPreimageMap_ι h i, ?_⟩
  intro g hg
  apply (cancel_mono (D.ι i)).1
  exact hg.trans (D.chartPreimageMap_ι h i).symm

/-- Restriction to the inverse image of a gluing chart is a pullback of that chart. -/
theorem chartPreimage_isPullback {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    IsPullback (D.chartPreimageMap h i)
      (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding) (D.ι i) h := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ (D.chartPreimageMap_ι h i))
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  have hs : Set.range s.snd.base ⊆
      Set.range (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding).base := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨s.snd.base x, ?_⟩, rfl⟩
    exact ⟨s.fst.base x, congrArg (fun k ↦ k.base x) s.condition⟩
  let l := IsOpenImmersion.lift
    (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding) s.snd hs
  have hl : l ≫ Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding = s.snd :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨l, ?_, hl, ?_⟩
  · apply (cancel_mono (D.ι i)).1
    calc
      (l ≫ D.chartPreimageMap h i) ≫ D.ι i =
          (l ≫ Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding) ≫ h := by
        rw [Category.assoc, D.chartPreimageMap_ι, ← Category.assoc]
      _ = s.snd ≫ h := by rw [hl]
      _ = s.fst ≫ D.ι i := s.condition.symm
  · intro m _ hm
    apply (cancel_mono (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)).1
    exact hm.trans hl.symm

/-- The two chart-preimage maps form a cone over the canonical pullback presentation of a target
chart overlap. -/
@[stacks 01JB "gluing-chart preimage cone"]
theorem chartPreimageCone_condition {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    (pullback.fst (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h i) ≫ D.ι i =
      (pullback.snd (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h j) ≫ D.ι j := by
  simp only [Category.assoc, chartPreimageMap_ι]
  simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ h)
    (pullback.condition
      (f := Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
      (g := Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding))

/-- The canonical comparison from the intersection of two chart preimages to the corresponding
target-chart overlap. -/
@[stacks 01JB "inverse image of a gluing overlap"]
noncomputable def chartPreimageOverlap {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    pullback (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
        (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ⟶ D.V (i, j) :=
  (D.vPullbackConeIsLimit i j).lift
    (PullbackCone.mk
      (pullback.fst (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h i)
      (pullback.snd (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h j)
      (D.chartPreimageCone_condition h i j))

/-- The canonical chart-preimage overlap comparison factors through the first target chart. -/
@[reassoc (attr := simp), stacks 01JB "gluing-overlap first projection"]
theorem chartPreimageOverlap_fst {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    D.chartPreimageOverlap h i j ≫ D.f i j =
      pullback.fst (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h i := by
  exact (D.vPullbackConeIsLimit i j).fac _ WalkingCospan.left

/-- The canonical chart-preimage overlap comparison has the prescribed second projection. -/
@[reassoc (attr := simp), stacks 01JB "gluing-overlap second projection"]
theorem chartPreimageOverlap_snd {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    D.chartPreimageOverlap h i j ≫ D.t i j ≫ D.f j i =
      pullback.snd (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h j := by
  exact (D.vPullbackConeIsLimit i j).fac _ WalkingCospan.right

/-- The canonical overlap comparison identifies the intersection of chart preimages with the
inverse image of the target overlap. -/
@[stacks 01JB "gluing-overlap pullback"]
theorem chartPreimageOverlap_isPullback {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    IsPullback (D.chartPreimageOverlap h i j)
      (pullback.fst (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
        (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding))
      (D.f i j) (D.chartPreimageMap h i) := by
  refine IsPullback.of_right ?_ (D.chartPreimageOverlap_fst h i j)
    (IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)).flip
  have hp := (IsPullback.of_hasPullback
    (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
    (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding)).flip
  simpa only [CategoryTheory.GlueData.vPullbackCone, PullbackCone.mk_snd,
    Category.assoc, chartPreimageOverlap_snd, chartPreimageMap_ι] using
    hp.paste_horiz (D.chartPreimage_isPullback h j)

/-- The two canonical chart-preimage maps agree through the gluing transition on their
intersection. -/
@[stacks 01JB "gluing-overlap transition"]
theorem chartPreimageOverlap_compat {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    CommSq (D.chartPreimageOverlap h i j ≫ D.t i j)
      (pullback.snd (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
        (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding))
      (D.f j i) (D.chartPreimageMap h j) := by
  exact ⟨by simpa only [Category.assoc] using D.chartPreimageOverlap_snd h i j⟩

/-- The canonical chart-preimage overlap comparison is unique from its two projections. -/
@[stacks 01JB "gluing-overlap uniqueness"]
theorem chartPreimageOverlap_unique {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J)
    {k : pullback (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
        (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ⟶ D.V (i, j)}
    (hk_fst : k ≫ D.f i j =
      pullback.fst (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h i)
    (hk_snd : k ≫ D.t i j ≫ D.f j i =
      pullback.snd (Y.ofRestrict (D.chartPreimage h i).isOpenEmbedding)
          (Y.ofRestrict (D.chartPreimage h j).isOpenEmbedding) ≫
        D.chartPreimageMap h j) :
    k = D.chartPreimageOverlap h i j := by
  apply (IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)).hom_ext
  · exact hk_fst.trans (D.chartPreimageOverlap_fst h i j).symm
  · exact hk_snd.trans (D.chartPreimageOverlap_snd h i j).symm

/-- The canonical incoming descent datum obtained by restricting a morphism to the inverse images
of all gluing charts. -/
@[stacks 01JB "canonical incoming descent"]
noncomputable def incomingDescent {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) : D.IncomingDescent Y where
  V := D.chartPreimage h
  isOpenCover := D.chartPreimage_isOpenCover h
  g := D.chartPreimageMap h
  overlap := D.chartPreimageOverlap h
  overlap_isPullback := D.chartPreimageOverlap_isPullback h
  overlap_compat := D.chartPreimageOverlap_compat h

/-- The source opens of the canonical incoming descent datum are the chart preimages. -/
@[simp, stacks 01JB]
theorem incomingDescent_V {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    (D.incomingDescent h).V i = D.chartPreimage h i := by
  rfl

/-- The local maps of the canonical incoming descent datum are the chart-preimage maps. -/
@[simp, stacks 01JB]
theorem incomingDescent_g {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i : D.J) :
    (D.incomingDescent h).g i = D.chartPreimageMap h i := by
  rfl

/-- The overlap maps of the canonical incoming descent datum are the chart-preimage overlap
comparisons. -/
@[simp, stacks 01JB]
theorem incomingDescent_overlap {Y : LocallyRingedSpace.{u}}
    (h : Y ⟶ D.glued) (i j : D.J) :
    (D.incomingDescent h).overlap i j = D.chartPreimageOverlap h i j := by
  rfl

/-- Locally ringed-space morphisms are determined on any open cover, by stalkwise
extensionality of morphisms of sheafed spaces. -/
private theorem hom_ext_of_isOpenCover {Y Z : LocallyRingedSpace.{u}} {I : Type*}
    (V : I → Opens Y) (hV : IsOpenCover V) {f g : Y ⟶ Z}
    (h : ∀ i, Y.ofRestrict (V i).isOpenEmbedding ≫ f =
      Y.ofRestrict (V i).isOpenEmbedding ≫ g) : f = g := by
  have hb : f.base = g.base := by
    ext y
    obtain ⟨i, hi⟩ := hV.exists_mem y
    exact congrArg (fun k ↦ k.base ⟨y, hi⟩) (h i)
  rcases f with ⟨⟨b, fc⟩, fp⟩
  rcases g with ⟨⟨b', gc⟩, gp⟩
  change b = b' at hb
  subst b'
  apply LocallyRingedSpace.forgetToSheafedSpace.map_injective
  refine SheafedSpace.hom_stalk_ext
    (LocallyRingedSpace.Hom.toShHom (⟨⟨b, fc⟩, fp⟩ : Y ⟶ Z))
    (LocallyRingedSpace.Hom.toShHom (⟨⟨b, gc⟩, gp⟩ : Y ⟶ Z)) rfl ?_
  intro y
  change (PresheafedSpace.Hom.stalkMap
      (⟨b, fc⟩ : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) y) =
    (Z.presheaf.stalkCongr (show Inseparable (b y) (b y) from rfl)).hom ≫
      (PresheafedSpace.Hom.stalkMap
        (⟨b, gc⟩ : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) y)
  have hz : (Z.presheaf.stalkCongr (show Inseparable (b y) (b y) from rfl)).hom = 𝟙 _ :=
    Z.presheaf.stalkSpecializes_refl (b y)
  rw [hz, Category.id_comp]
  obtain ⟨i, hi⟩ := hV.exists_mem y
  apply (cancel_mono ((Y.ofRestrict (V i).isOpenEmbedding).stalkMap ⟨y, hi⟩)).1
  have hc := LocallyRingedSpace.stalkMap_congr_hom _ _ (h i) ⟨y, hi⟩
  rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at hc
  change (PresheafedSpace.Hom.stalkMap
      (⟨b, fc⟩ : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) y) ≫
        (Y.ofRestrict (V i).isOpenEmbedding).stalkMap ⟨y, hi⟩ =
    Z.presheaf.stalkSpecializes (specializes_refl (b y)) ≫
      (PresheafedSpace.Hom.stalkMap
        (⟨b, gc⟩ : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) y) ≫
          (Y.ofRestrict (V i).isOpenEmbedding).stalkMap ⟨y, hi⟩ at hc
  rw [Z.presheaf.stalkSpecializes_refl (b y), Category.id_comp] at hc
  exact hc

/-- The canonical incoming construction remembers enough data to recover the global morphism. -/
@[stacks 01JB "injectivity of canonical incoming descent"]
theorem incomingDescent_injective (Y : LocallyRingedSpace.{u}) :
  Function.Injective (fun h : Y ⟶ D.glued ↦ D.incomingDescent h) := by
  intro f g hfg
  change D.incomingDescent f = D.incomingDescent g at hfg
  apply hom_ext_of_isOpenCover (D.incomingDescent f).V (D.incomingDescent f).isOpenCover
  intro i
  have hf : Y.ofRestrict ((D.incomingDescent f).V i).isOpenEmbedding ≫ f =
      (D.incomingDescent f).g i ≫ D.ι i :=
    (D.chartPreimageMap_ι f i).symm
  have hg : Y.ofRestrict ((D.incomingDescent g).V i).isOpenEmbedding ≫ g =
      (D.incomingDescent g).g i ≫ D.ι i :=
    (D.chartPreimageMap_ι g i).symm
  rw [← hfg] at hg
  exact hf.trans hg.symm

namespace IncomingDescent

variable {D : LocallyRingedSpace.GlueData.{u}} {Y : LocallyRingedSpace.{u}}

/-- The inclusion of one source open of an incoming descent datum. -/
@[stacks 01JB "incoming descent source inclusion"]
abbrev sourceInclusion (S : D.IncomingDescent Y) (i : D.J) :
    Y.restrict (S.V i).isOpenEmbedding ⟶ Y :=
  Y.ofRestrict (S.V i).isOpenEmbedding

/-- The first pullback projection of an incoming descent datum factors through its local chart
map. -/
@[reassoc (attr := simp), stacks 01JB "incoming descent first projection"]
theorem overlap_fst (S : D.IncomingDescent Y) (i j : D.J) :
    S.overlap i j ≫ D.f i j =
      pullback.fst (S.sourceInclusion i) (S.sourceInclusion j) ≫ S.g i := by
  exact (S.overlap_isPullback i j).w

/-- An incoming descent overlap has the prescribed second projection. -/
@[reassoc (attr := simp), stacks 01JB "incoming descent second projection"]
theorem overlap_snd (S : D.IncomingDescent Y) (i j : D.J) :
    S.overlap i j ≫ D.t i j ≫ D.f j i =
      pullback.snd (S.sourceInclusion i) (S.sourceInclusion j) ≫ S.g j := by
  simpa only [Category.assoc] using (S.overlap_compat i j).w

/-- A global morphism is induced by incoming descent data when its restriction to every source
open is the prescribed local chart map followed by the target chart inclusion. -/
@[stacks 01JB "incoming descent induced morphism"]
def IsInducedBy (S : D.IncomingDescent Y) (h : Y ⟶ D.glued) : Prop :=
  ∀ i, S.sourceInclusion i ≫ h = S.g i ≫ D.ι i

/-- A morphism induces its canonical chart-preimage descent datum. -/
@[stacks 01JB]
theorem canonical_isInducedBy (h : Y ⟶ D.glued) :
    (D.incomingDescent h).IsInducedBy h := by
  intro i
  exact (D.chartPreimageMap_ι h i).symm

section SourceCover

-- These constructions compare the different bundled presentations of the same open subspace.
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open Topology

/-- The transition on triple intersections of the source cover, constructed from pullbacks. -/
private def sourceTransition (S : D.IncomingDescent Y) (i j k : D.J) :
    pullback (pullback.fst (S.sourceInclusion i) (S.sourceInclusion j))
        (pullback.fst (S.sourceInclusion i) (S.sourceInclusion k)) ⟶
      pullback (pullback.fst (S.sourceInclusion j) (S.sourceInclusion k))
        (pullback.fst (S.sourceInclusion j) (S.sourceInclusion i)) := by
  refine (pullbackRightPullbackFstIso _ _ _).hom ≫ ?_
  refine ?_ ≫ (pullbackSymmetry _ _).hom
  refine ?_ ≫ (pullbackRightPullbackFstIso _ _ _).inv
  refine pullback.map _ _ _ _ (pullbackSymmetry _ _).hom (𝟙 _) (𝟙 _) ?_ ?_
  · simp [pullback.condition]
  · simp

@[reassoc (attr := simp)]
private theorem sourceTransition_fst_fst (S : D.IncomingDescent Y) (i j k : D.J) :
    S.sourceTransition i j k ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by
  unfold sourceTransition
  simp

@[reassoc (attr := simp)]
private theorem sourceTransition_fst_snd (S : D.IncomingDescent Y) (i j k : D.J) :
    S.sourceTransition i j k ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  unfold sourceTransition
  simp

@[reassoc (attr := simp)]
private theorem sourceTransition_snd_fst (S : D.IncomingDescent Y) (i j k : D.J) :
    S.sourceTransition i j k ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by
  unfold sourceTransition
  simp

@[reassoc (attr := simp)]
private theorem sourceTransition_snd_snd (S : D.IncomingDescent Y) (i j k : D.J) :
    S.sourceTransition i j k ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  unfold sourceTransition
  simp

/-- The source cover with its actual pairwise pullbacks as overlaps. -/
private def sourceGlueData (S : D.IncomingDescent Y) : LocallyRingedSpace.GlueData.{u} where
  J := D.J
  U i := Y.restrict (S.V i).isOpenEmbedding
  V ij := pullback (S.sourceInclusion ij.1) (S.sourceInclusion ij.2)
  f _ _ := pullback.fst _ _
  t _ _ := (pullbackSymmetry _ _).hom
  t_id i := by simp
  t' := S.sourceTransition
  t_fac i j k := by
    apply pullback.hom_ext <;> simp
  cocycle i j k := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp]
      apply pullback.hom_ext <;> simp
    · simp only [Category.assoc, Category.id_comp]
      apply pullback.hom_ext <;> simp [pullback.condition]
  f_open _ _ := inferInstance

/-- The canonical map from the gluing of the source cover back to the source. -/
private def sourceFromGlued (S : D.IncomingDescent Y) : S.sourceGlueData.glued ⟶ Y :=
  Multicoequalizer.desc _ _ S.sourceInclusion (by
    rintro ⟨i, j⟩
    simpa [sourceGlueData, MultispanShape.prod] using pullback.condition
      (f := S.sourceInclusion i) (g := S.sourceInclusion j))

@[reassoc (attr := simp)]
private theorem source_ι_fromGlued (S : D.IncomingDescent Y) (i : D.J) :
    S.sourceGlueData.ι i ≫ S.sourceFromGlued = S.sourceInclusion i :=
  Multicoequalizer.π_desc _ _ _ _ _

private theorem sourceFromGlued_injective (S : D.IncomingDescent Y) :
    Function.Injective S.sourceFromGlued.base := by
  intro x y h
  obtain ⟨i, x, rfl⟩ := S.sourceGlueData.ι_jointly_surjective x
  obtain ⟨j, y, rfl⟩ := S.sourceGlueData.ι_jointly_surjective y
  change (S.sourceGlueData.ι i ≫ S.sourceFromGlued).base x =
    (S.sourceGlueData.ι j ≫ S.sourceFromGlued).base y at h
  rw [S.source_ι_fromGlued, S.source_ι_fromGlued] at h
  haveI : PreservesLimit (cospan (S.sourceInclusion i) (S.sourceInclusion j))
      LocallyRingedSpace.forgetToTop := by
    dsimp only [LocallyRingedSpace.forgetToTop]
    infer_instance
  let e := (TopCat.pullbackConeIsLimit (S.sourceInclusion i).base
      (S.sourceInclusion j).base).conePointUniqueUpToIso
    (isLimitOfHasPullbackOfPreservesLimit LocallyRingedSpace.forgetToTop
      (S.sourceInclusion i) (S.sourceInclusion j))
  let z : (pullback (S.sourceInclusion i) (S.sourceInclusion j) : LocallyRingedSpace) :=
    e.hom ⟨⟨x, y⟩, h⟩
  have hz₁ : (pullback.fst (S.sourceInclusion i) (S.sourceInclusion j)).base z = x := by
    exact ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (TopCat.pullbackConeIsLimit (S.sourceInclusion i).base (S.sourceInclusion j).base)
        (isLimitOfHasPullbackOfPreservesLimit LocallyRingedSpace.forgetToTop
          (S.sourceInclusion i) (S.sourceInclusion j)) WalkingCospan.left) ⟨⟨x, y⟩, h⟩
  have hz₂ : (pullback.snd (S.sourceInclusion i) (S.sourceInclusion j)).base z = y := by
    exact ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (TopCat.pullbackConeIsLimit (S.sourceInclusion i).base (S.sourceInclusion j).base)
        (isLimitOfHasPullbackOfPreservesLimit LocallyRingedSpace.forgetToTop
          (S.sourceInclusion i) (S.sourceInclusion j)) WalkingCospan.right) ⟨⟨x, y⟩, h⟩
  have hc := congrArg (fun f ↦ f.base z) (S.sourceGlueData.toGlueData.glue_condition i j)
  simpa only [sourceGlueData, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
    LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply, hz₁, hz₂] using hc.symm

private theorem sourceFromGlued_surjective (S : D.IncomingDescent Y) :
    Function.Surjective S.sourceFromGlued.base := by
  intro y
  obtain ⟨i, hi⟩ := S.isOpenCover.exists_mem y
  refine ⟨(S.sourceGlueData.ι i).base ⟨y, hi⟩, ?_⟩
  exact congrArg (fun f ↦ f.base ⟨y, hi⟩) (S.source_ι_fromGlued i)

private theorem sourceFromGlued_isOpenMap (S : D.IncomingDescent Y) :
    IsOpenMap S.sourceFromGlued.base := by
  intro U hU
  have he : S.sourceFromGlued.base '' U =
      ⋃ i, (S.sourceInclusion i).base '' ((S.sourceGlueData.ι i).base ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, x, rfl⟩ := S.sourceGlueData.ι_jointly_surjective x
      apply Set.mem_iUnion.mpr
      refine ⟨i, x, hx, ?_⟩
      exact (congrArg (fun f ↦ f.base x) (S.source_ι_fromGlued i)).symm
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
      refine ⟨(S.sourceGlueData.ι i).base x, hx, ?_⟩
      exact congrArg (fun f ↦ f.base x) (S.source_ι_fromGlued i)
  rw [he]
  apply isOpen_iUnion
  intro i
  exact (show IsOpenEmbedding (S.sourceInclusion i).base from
    (S.V i).isOpenEmbedding).isOpenMap _
      (hU.preimage (S.sourceGlueData.ι i).base.hom.continuous)

private theorem sourceFromGlued_isIso (S : D.IncomingDescent Y) :
    IsIso S.sourceFromGlued := by
  haveI (x : S.sourceGlueData.glued) : IsIso (S.sourceFromGlued.stalkMap x) := by
    obtain ⟨i, x, rfl⟩ := S.sourceGlueData.ι_jointly_surjective x
    have h := LocallyRingedSpace.stalkMap_congr_hom _ _ (S.source_ι_fromGlued i) x
    rw [LocallyRingedSpace.stalkMap_comp, ← IsIso.eq_comp_inv] at h
    rw [h]
    change IsIso (((Y.presheaf.stalkCongr
      (Inseparable.of_eq (congrArg (fun f ↦ f.base x) (S.source_ι_fromGlued i)))).hom ≫
        (S.sourceInclusion i).stalkMap x) ≫ _)
    haveI : IsIso ((S.sourceInclusion i).stalkMap x) :=
      Y.ofRestrict_stalkMap_isIso (S.V i).isOpenEmbedding x
    infer_instance
  haveI : IsOpenImmersion S.sourceFromGlued :=
    IsOpenImmersion.of_stalk_iso _
      (.of_continuous_injective_isOpenMap S.sourceFromGlued.base.hom.continuous
        S.sourceFromGlued_injective S.sourceFromGlued_isOpenMap)
  haveI : Epi S.sourceFromGlued.base :=
    (TopCat.epi_iff_surjective _).mpr S.sourceFromGlued_surjective
  exact IsOpenImmersion.to_iso _

/-- Incoming descent data induce a morphism to the glued locally ringed space. -/
@[stacks 01JB "incoming descent existence"]
theorem exists_hom (S : D.IncomingDescent Y) :
    ∃ h : Y ⟶ D.glued, S.IsInducedBy h := by
  have hc : ∀ i j, pullback.fst (S.sourceInclusion i) (S.sourceInclusion j) ≫
        (S.g i ≫ D.ι i) =
      pullback.snd (S.sourceInclusion i) (S.sourceInclusion j) ≫ (S.g j ≫ D.ι j) := by
    intro i j
    calc
      _ = (S.overlap i j ≫ D.f i j) ≫ D.ι i := by
        rw [S.overlap_fst, Category.assoc]
      _ = (S.overlap i j ≫ D.t i j ≫ D.f j i) ≫ D.ι j := by
        simp only [Category.assoc, D.toGlueData.glue_condition]
      _ = _ := by rw [S.overlap_snd, Category.assoc]
  let g : S.sourceGlueData.glued ⟶ D.glued :=
    Multicoequalizer.desc _ _ (fun i ↦ S.g i ≫ D.ι i) (by
      rintro ⟨i, j⟩
      simpa [sourceGlueData, MultispanShape.prod] using hc i j)
  haveI := S.sourceFromGlued_isIso
  refine ⟨inv S.sourceFromGlued ≫ g, ?_⟩
  intro i
  change S.sourceInclusion i ≫ (inv S.sourceFromGlued ≫ g) = _
  rw [← S.source_ι_fromGlued i]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact Multicoequalizer.π_desc _ _ _ _ _

end SourceCover

/-- Two morphisms to the glued space are equal when they agree on every source open of an
incoming descent datum. -/
@[ext, stacks 01JB "incoming descent extensionality"]
theorem hom_ext (S : D.IncomingDescent Y) {f g : Y ⟶ D.glued}
    (h : ∀ i, S.sourceInclusion i ≫ f = S.sourceInclusion i ≫ g) :
    f = g := by
  exact hom_ext_of_isOpenCover S.V S.isOpenCover h

/-- A global morphism induced by fixed incoming descent data is unique. -/
@[stacks 01JB]
theorem IsInducedBy.eq (S : D.IncomingDescent Y) {f g : Y ⟶ D.glued}
    (hf : S.IsInducedBy f) (hg : S.IsInducedBy g) :
    f = g := by
  apply S.hom_ext
  intro i
  exact (hf i).trans (hg i).symm

/-- Compatible incoming descent data induce a unique morphism to the glued locally ringed
space whose restriction to each source open is the prescribed local map. -/
@[stacks 01JB "incoming mapping property"]
theorem existsUnique_hom (S : D.IncomingDescent Y) :
    ∃! h : Y ⟶ D.glued, S.IsInducedBy h := by
  obtain ⟨h, hh⟩ := S.exists_hom
  exact ⟨h, hh, fun g hg ↦ hg.eq S hh⟩

end IncomingDescent

end AlgebraicGeometry.LocallyRingedSpace.GlueData
