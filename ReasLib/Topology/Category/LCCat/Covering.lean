module

public import ReasLib.Topology.Category.LCCat.Limits
public import ReasLib.CategoryTheory.Sites.Family.BaseChange
public import ReasLib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-compact covering families in `LCCat`

The covering condition is a predicate on the canonical fixed-target family owner
`SemiRepresentableFamily.Over X`.  Indexed arrows are retained only as an input presentation;
composition and base change are expressed directly on that owner.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open Set Topology

universe u v w

namespace LCCat

/-- The pair of projections of an LC pullback embeds it as the closed equalizer. -/
theorem pullback_pair_properties {P A B S : LCCat.{u}}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hpb : IsPullback p q f g) :
    IsClosedEmbedding (fun z : P.obj ↦ (p z, q z)) ∧
      Set.range (fun z : P.obj ↦ (p z, q z)) = {z : A.obj × B.obj | f z.1 = g z.2} := by
  let h : IsPullback p.hom q.hom f.hom g.hom := hpb.map toTopCat
  let e := TopCat.homeoOfIso (h.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype f.hom g.hom)
  have he₁ (z : P.obj) : (e z).1.1 = p z := by
    exact ConcreteCategory.congr_hom (show
      (h.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype f.hom g.hom).hom ≫
        TopCat.pullbackFst f.hom g.hom = p.hom from by
      simp only [Iso.trans_hom, Category.assoc,
        TopCat.pullbackIsoProdSubtype_hom_fst, h.isoPullback_hom_fst]) z
  have he₂ (z : P.obj) : (e z).1.2 = q z := by
    exact ConcreteCategory.congr_hom (show
      (h.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype f.hom g.hom).hom ≫
        TopCat.pullbackSnd f.hom g.hom = q.hom from by
      simp only [Iso.trans_hom, Category.assoc,
        TopCat.pullbackIsoProdSubtype_hom_snd, h.isoPullback_hom_snd]) z
  have he : (fun z : P.obj ↦ (p z, q z)) = Subtype.val ∘ e := by
    funext z
    exact Prod.ext (he₁ z).symm (he₂ z).symm
  have hc : IsClosed {z : A.obj × B.obj | f z.1 = g z.2} :=
    isClosed_eq (f.hom.hom.continuous.comp continuous_fst)
      (g.hom.hom.continuous.comp continuous_snd)
  rw [he]
  refine ⟨hc.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding, ?_⟩
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact (e a).2
  · intro hz
    obtain ⟨a, ha⟩ := e.surjective ⟨z, hz⟩
    exact ⟨a, congrArg Subtype.val ha⟩

end LCCat

namespace CategoryTheory.SemiRepresentableFamily.Over

variable {X : LCCat.{u}}

/-- Definition 21.31.2 (09X0): a fixed-target family in `LCCat` is a qc covering if every
point has a neighborhood contained in finitely many images of compact source subsets. -/
@[stacks 09X0]
def IsQuasiCompactCovering (𝒰 : Over X) : Prop :=
  ∀ x : X.obj, ∃ s : Finset 𝒰.index, ∃ E : ∀ i : s, Set ((𝒰.obj i.1).left.obj),
    (∀ i : s, IsCompact (E i)) ∧ (⋃ i : s, (𝒰.obj i.1).hom '' E i) ∈ 𝓝 x

namespace IsQuasiCompactCovering

/-- A qc covering supplies its finite compact-image neighborhood at a chosen point. -/
@[stacks 09X0 "finite compact-image neighborhood from a qc covering"]
theorem exists_compact_image_mem_nhds
    {𝒰 : Over X} (h : 𝒰.IsQuasiCompactCovering) (x : X.obj) :
    ∃ s : Finset 𝒰.index, ∃ E : ∀ i : s, Set ((𝒰.obj i.1).left.obj),
      (∀ i : s, IsCompact (E i)) ∧ (⋃ i : s, (𝒰.obj i.1).hom '' E i) ∈ 𝓝 x := h x

/-- A qc covering supplies an open neighborhood inside a finite compact-image union. -/
@[stacks 09X0 "open neighborhood inside a qc compact-image union"]
theorem exists_open_subset_compact_image
    {𝒰 : Over X} (h : 𝒰.IsQuasiCompactCovering) (x : X.obj) :
    ∃ s : Finset 𝒰.index, ∃ E : ∀ i : s, Set ((𝒰.obj i.1).left.obj), ∃ V : Set X.obj,
      (∀ i : s, IsCompact (E i)) ∧ IsOpen V ∧ x ∈ V ∧
        V ⊆ ⋃ i : s, (𝒰.obj i.1).hom '' E i := by
  obtain ⟨s, E, hE, hx⟩ := h x
  obtain ⟨V, hV, hopen, hxV⟩ := mem_nhds_iff.mp hx
  exact ⟨s, E, V, hE, hopen, hxV, hV⟩

/-- The owner predicate specializes to the textbook indexed-arrow formulation. -/
@[stacks 09X0 "indexed qc-covering criterion"]
theorem ofArrows_iff {I : Type v} (X_ : I → LCCat.{u}) (f : ∀ i, X_ i ⟶ X) :
    (ofArrows X_ f).IsQuasiCompactCovering ↔
      ∀ x : X.obj, ∃ s : Finset I, ∃ E : ∀ i : s, Set ((X_ i.1).obj),
        (∀ i : s, IsCompact (E i)) ∧ (⋃ i : s, f i.1 '' E i) ∈ 𝓝 x := Iff.rfl

/-- Lemma 21.31.3 (09X1), clause (1): an isomorphism gives a singleton qc covering. -/
@[stacks 09X1 "(1)"]
theorem singleton_of_isIso {X' : LCCat.{u}} (f : X' ⟶ X) [IsIso f] :
    (singleton f).IsQuasiCompactCovering := by
  intro x
  let e := TopCat.homeoOfIso (asIso f.hom)
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (e.symm x)
  refine ⟨{PUnit.unit}, fun _ ↦ K, fun _ ↦ hK, ?_⟩
  have hx : f '' K ∈ 𝓝 x := by
    have h : e '' K ∈ 𝓝 x := by
      simpa only [Homeomorph.apply_symm_apply] using e.isOpenMap.image_mem_nhds hKx
    exact h
  apply Filter.mem_of_superset hx
  intro y hy
  exact Set.mem_iUnion.mpr ⟨⟨PUnit.unit, Finset.mem_singleton_self _⟩, hy⟩

/-- A compact target subset is covered by finitely many compact source subsets. -/
theorem exists_compact_image_cover
    {𝒰 : Over X} (h : 𝒰.IsQuasiCompactCovering) {K : Set X.obj} (hK : IsCompact K) :
    ∃ s : Finset 𝒰.index, ∃ E : ∀ i : s, Set ((𝒰.obj i.1).left.obj),
      (∀ i : s, IsCompact (E i)) ∧ K ⊆ ⋃ i : s, (𝒰.obj i.1).hom '' E i := by
  classical
  choose s E hE hn using fun x : K ↦ h x
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover'
    (fun x hx ↦ ⋃ i : s ⟨x, hx⟩, (𝒰.obj i.1).hom '' E ⟨x, hx⟩ i)
    (fun x hx ↦ hn ⟨x, hx⟩)
  let r : Finset 𝒰.index := t.attach.biUnion fun x ↦ s x.1
  let F (i : r) : Set ((𝒰.obj i.1).left.obj) :=
    ⋃ x : t, ⋃ hi : i.1 ∈ s x.1, E x.1 ⟨i.1, hi⟩
  refine ⟨r, F, ?_, ?_⟩
  · intro i
    exact isCompact_iUnion fun x ↦ isCompact_iUnion fun hi ↦ hE x.1 ⟨i.1, hi⟩
  · intro y hy
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (ht hy)
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    have hir : i.1 ∈ r := Finset.mem_biUnion.mpr
      ⟨⟨x, hxt⟩, Finset.mem_attach _ _, i.2⟩
    refine Set.mem_iUnion.mpr ⟨⟨i.1, hir⟩, z, ?_, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxt⟩, Set.mem_iUnion.mpr ⟨i.2, hz⟩⟩

/-- Lemma 21.31.3 (09X1), clause (2): a qc family bound to qc families is qc. -/
@[stacks 09X1 "(2)"]
theorem bind {𝒰 : Over.{v} X}
    (𝒱 : ∀ i : 𝒰.index, Over.{w} (𝒰.obj i).left)
    (h𝒰 : 𝒰.IsQuasiCompactCovering)
    (h𝒱 : ∀ i, (𝒱 i).IsQuasiCompactCovering) :
    (𝒰.bind 𝒱).IsQuasiCompactCovering := by
  classical
  intro x
  obtain ⟨s, E, hE, hx⟩ := h𝒰 x
  let K (i : 𝒰.index) : Set ((𝒰.obj i).left.obj) :=
    if hi : i ∈ s then E ⟨i, hi⟩ else ∅
  have hK (i : 𝒰.index) : IsCompact (K i) := by
    dsimp only [K]
    split_ifs with hi
    · exact hE ⟨i, hi⟩
    · exact isCompact_empty
  choose t F hF ht using fun i ↦ (h𝒱 i).exists_compact_image_cover (hK i)
  let r := s.sigma t
  let G (ij : r) : Set (((𝒱 ij.1.1).obj ij.1.2).left.obj) :=
    F ij.1.1 ⟨ij.1.2, (Finset.mem_sigma.mp ij.2).2⟩
  refine ⟨r, G, ?_, Filter.mem_of_superset hx ?_⟩
  · intro ij
    exact hF ij.1.1 _
  · intro y hy
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    have hzK : z ∈ K i.1 := by simpa only [K, dif_pos i.2] using hz
    obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.mp (ht i.1 hzK)
    exact Set.mem_iUnion.mpr
      ⟨⟨⟨i.1, j.1⟩, Finset.mem_sigma.mpr ⟨i.2, j.2⟩⟩, a, ha, rfl⟩

/-- The indexed-arrow presentation of closure of qc coverings under composition. -/
@[stacks 09X1 "(2), indexed presentation"]
theorem ofArrows_bind {I : Type v} {J : I → Type w} {X_ : I → LCCat.{u}}
    {f : ∀ i, X_ i ⟶ X} {X__ : ∀ i, J i → LCCat.{u}}
    (g : ∀ i j, X__ i j ⟶ X_ i)
    (hf : (ofArrows X_ f).IsQuasiCompactCovering)
    (hg : ∀ i, (ofArrows (X__ i) (g i)).IsQuasiCompactCovering) :
    ((ofArrows X_ f).bind (fun i ↦ ofArrows (X__ i) (g i))).IsQuasiCompactCovering :=
  bind _ hf hg

private theorem of_isPullback_family {I : Type v} {Y : LCCat.{u}}
    {X_ : I → LCCat.{u}} (f : ∀ i, X_ i ⟶ X)
    (hf : (ofArrows X_ f).IsQuasiCompactCovering) (g : Y ⟶ X)
    {Q : I → LCCat.{u}} (p₁ : ∀ i, Q i ⟶ Y) (p₂ : ∀ i, Q i ⟶ X_ i)
    (hpb : ∀ i, IsPullback (p₁ i) (p₂ i) g (f i)) :
    (ofArrows Q p₁).IsQuasiCompactCovering := by
  change (∀ x : X.obj, ∃ s : Finset I, ∃ E : ∀ i : s, Set (X_ i.1).obj,
    (∀ i : s, IsCompact (E i)) ∧ (⋃ i : s, f i.1 '' E i) ∈ 𝓝 x) at hf
  intro y
  obtain ⟨s, E, hE, hy⟩ := hf (g y)
  obtain ⟨F, hFy, hFsub, hF⟩ := local_compact_nhds (g.hom.hom.continuous.continuousAt hy)
  let K (i : s) : Set (Q i.1).obj :=
    (fun z ↦ (p₁ i.1 z, p₂ i.1 z)) ⁻¹' (F ×ˢ E i)
  refine ⟨s, K, ?_, Filter.mem_of_superset hFy ?_⟩
  · intro i
    exact (LCCat.pullback_pair_properties (hpb i.1)).1.isCompact_preimage (hF.prod (hE i))
  · intro z hz
    obtain ⟨i, a, ha, heq⟩ := Set.mem_iUnion.mp (hFsub hz)
    have hr : (z, a) ∈ Set.range (fun b : (Q i.1).obj ↦ (p₁ i.1 b, p₂ i.1 b)) := by
      rw [(LCCat.pullback_pair_properties (hpb i.1)).2]
      exact heq.symm
    obtain ⟨b, hb⟩ := hr
    refine Set.mem_iUnion.mpr ⟨i, b, ?_, ?_⟩
    · change (p₁ i.1 b, p₂ i.1 b) ∈ F ×ˢ E i
      exact (congrArg (fun t : Y.obj × (X_ i.1).obj ↦ t ∈ F ×ˢ E i) hb).mpr ⟨hz, ha⟩
    · change p₁ i.1 b = z
      exact congrArg (fun t : Y.obj × (X_ i.1).obj ↦ t.1) hb

/-- Lemma 21.31.3 (09X1), clause (3): qc coverings are stable under base change. -/
@[stacks 09X1 "(3)"]
theorem baseChange {X' : LCCat.{u}} {𝒰 : Over X}
    (h𝒰 : 𝒰.IsQuasiCompactCovering) (φ : X' ⟶ X) :
    (𝒰.baseChange φ).IsQuasiCompactCovering := by
  exact of_isPullback_family (fun i ↦ (𝒰.obj i).hom) h𝒰 φ
    (fun i ↦ pullback.snd (𝒰.obj i).hom φ)
    (fun i ↦ pullback.fst (𝒰.obj i).hom φ)
    (fun i ↦ (IsPullback.of_hasPullback (𝒰.obj i).hom φ).flip)

/-- Any displayed pullback family of a qc covering is again a qc covering. -/
@[stacks 09X1 "pullback presentation of a qc covering"]
theorem of_isPullback {I : Type v} {Y : LCCat.{u}} {X_ : I → LCCat.{u}}
    (f : ∀ i, X_ i ⟶ X) (hf : (ofArrows X_ f).IsQuasiCompactCovering)
    (g : Y ⟶ X) {Q : I → LCCat.{u}}
    (p₁ : ∀ i, Q i ⟶ Y) (p₂ : ∀ i, Q i ⟶ X_ i)
    (hpb : ∀ i, IsPullback (p₁ i) (p₂ i) g (f i)) :
    (ofArrows Q p₁).IsQuasiCompactCovering :=
  of_isPullback_family f hf g p₁ p₂ hpb

/-- A singleton is qc covering exactly when every point has a compact-image neighborhood. -/
@[stacks 09X1 "singleton qc covering criterion"]
theorem singleton_iff {Y : LCCat.{u}} (f : X ⟶ Y) :
    (singleton f).IsQuasiCompactCovering ↔
      ∀ y : Y.obj, ∃ K : Set X.obj, IsCompact K ∧ f '' K ∈ 𝓝 y := by
  classical
  constructor
  · intro h y
    obtain ⟨s, E, hE, hy⟩ := h y
    refine ⟨⋃ i : s, E i, isCompact_iUnion hE, ?_⟩
    change (⋃ i : s, f '' E i) ∈ 𝓝 y at hy
    simpa only [Set.image_iUnion] using hy
  · intro h y
    obtain ⟨K, hK, hy⟩ := h y
    refine ⟨{PUnit.unit}, fun _ ↦ K, fun _ ↦ hK, ?_⟩
    apply Filter.mem_of_superset hy
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨PUnit.unit, Finset.mem_singleton_self _⟩, hz⟩

/-- Lemma 21.31.4 (09X5): a proper surjective morphism gives a singleton qc covering. -/
@[stacks 09X5]
theorem singleton_of_proper_surjective {Y : LCCat.{u}} (f : X ⟶ Y)
    (hf : IsProperMap f) (hsurj : Function.Surjective f) :
    (singleton f).IsQuasiCompactCovering := by
  apply (singleton_iff f).2
  intro y
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
  refine ⟨f ⁻¹' K, hf.isCompact_preimage hK, ?_⟩
  rwa [Set.image_preimage_eq K hsurj]

end IsQuasiCompactCovering

end CategoryTheory.SemiRepresentableFamily.Over

namespace LCCat

/-- Lemma 21.31.9: the morphism property of proper maps in `LCCat`. -/
@[stacks 0EZI "proper morphisms in LC"]
abbrev proper : MorphismProperty LCCat.{u} :=
  fun _ _ f ↦ IsProperMap f.hom

/-- Lemma 21.31.9 (1): proper morphisms in `LCCat` admit pullbacks. -/
@[stacks 0EZI "(1)"]
instance proper_hasPullbacks : MorphismProperty.HasPullbacks proper := by
  infer_instance

/-- Lemma 21.31.9 (2): proper morphisms in `LCCat` are stable under base change. -/
@[stacks 0EZI "(2)"]
instance proper_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange proper where
  of_isPullback {A B P S} {f} {g} {p} {q} hpb hg := by
    change IsProperMap q.hom
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨q.hom.hom.continuous, ?_⟩
    intro K hK
    have hG : IsCompact (g ⁻¹' (f '' K)) :=
      hg.isCompact_preimage (hK.image f.hom.hom.continuous)
    have hc := (pullback_pair_properties hpb).1.isCompact_preimage (hG.prod hK)
    have he : (fun z : P.obj ↦ (p z, q z)) ⁻¹' ((g ⁻¹' (f '' K)) ×ˢ K) = q ⁻¹' K := by
      ext z
      constructor
      · exact fun hz ↦ hz.2
      · intro hz
        refine ⟨?_, hz⟩
        exact ⟨q z, hz, (ConcreteCategory.congr_hom (congrArg
          (fun k : P ⟶ S ↦ k.hom) hpb.w) z).symm⟩
    rwa [he] at hc

end LCCat

end
