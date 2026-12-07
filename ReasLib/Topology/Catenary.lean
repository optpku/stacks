module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.CompleteLattice.Chain
public import Mathlib.Order.Grade
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.IrreducibleCloseds.Open
public import ReasLib.Topology.IrreducibleCloseds.Subspace

/-!
# Catenary Topological Spaces

This module owns catenarity expressed through intervals of irreducible closed subsets and its
basic transport and locality API.
-/

@[expose] public section

universe u v

open Set Order

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- The relative codimension of comparable irreducible closed subsets. The comparison proof is
used directly to select the initial element of the interval, so no auxiliary `Fact` instance is
needed. -/
noncomputable def codimBetween (T T' : IrreducibleCloseds X) (hTT' : T ≤ T') : ℕ∞ :=
  coheight (⟨T, le_rfl, hTT'⟩ : Set.Icc T T')

/-- Relative codimension is the Krull dimension of the corresponding interval. -/
theorem codimBetween_eq_krullDim {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    codimBetween T T' hTT' = krullDim (Set.Icc T T') := by
  letI : Fact (T ≤ T') := ⟨hTT'⟩
  exact coheight_bot_eq_krullDim

/-- Restrict an order isomorphism to a closed interval. -/
private def catenaryIntervalOrderIso {α : Type u} {β : Type v}
    [PartialOrder α] [PartialOrder β] (e : α ≃o β) (a b : α) :
    Set.Icc a b ≃o Set.Icc (e a) (e b) where
  toFun z := ⟨e z, e.monotone z.2.1, e.monotone z.2.2⟩
  invFun z := ⟨e.symm z, by simpa using e.symm.monotone z.2.1,
    by simpa using e.symm.monotone z.2.2⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism of irreducible closed subsets preserves relative codimension. -/
theorem codimBetween_orderIso {Y : Type v} [TopologicalSpace Y]
    (e : IrreducibleCloseds X ≃o IrreducibleCloseds Y)
    {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    codimBetween (e T) (e T') (e.monotone hTT') =
      codimBetween T T' hTT' := by
  exact coheight_orderIso (catenaryIntervalOrderIso e T T')
    (⟨T, le_rfl, hTT'⟩ : Set.Icc T T')

/-- Pull back an irreducible subset contained in the range of an inducing map. -/
private theorem catenary_isIrreducible_preimage
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) {S : Set Y}
    (hS : IsIrreducible S) (hSf : S ⊆ range f) : IsIrreducible (f ⁻¹' S) := by
  constructor
  · obtain ⟨y, hy⟩ := hS.nonempty
    obtain ⟨x, rfl⟩ := hSf hy
    exact ⟨x, hy⟩
  · intro U V hU hV hSU hSV
    obtain ⟨U', hU', rfl⟩ := hf.isOpen_iff.mp hU
    obtain ⟨V', hV', rfl⟩ := hf.isOpen_iff.mp hV
    obtain ⟨x, hxS, hxU⟩ := hSU
    obtain ⟨z, hzS, hzV⟩ := hSV
    obtain ⟨y, hyS, hyU, hyV⟩ :=
      hS.isPreirreducible U' V' hU' hV' ⟨f x, hxS, hxU⟩ ⟨f z, hzS, hzV⟩
    obtain ⟨w, rfl⟩ := hSf hyS
    exact ⟨w, hyS, hyU, hyV⟩

/-- The interval of irreducible closed subsets is unchanged by a closed embedding. -/
private noncomputable def catenaryClosedEmbeddingIntervalOrderIso
    {Y : Type v} [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsClosedEmbedding f)
    {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    Set.Icc T T' ≃o Set.Icc
      (IrreducibleCloseds.map f hf.continuous T)
      (IrreducibleCloseds.map f hf.continuous T') := by
  let m := IrreducibleCloseds.map f hf.continuous
  have hpre (A : IrreducibleCloseds X) : f ⁻¹' (m A : Set Y) = (A : Set X) := by
    change f ⁻¹' closure (f '' (A : Set X)) = (A : Set X)
    rw [← hf.isInducing.closure_eq_preimage_closure_image, A.isClosed.closure_eq]
  have hrange (B : Set.Icc (m T) (m T')) : (B.1 : Set Y) ⊆ range f := by
    intro y hy
    have hy' := B.2.2 hy
    change y ∈ closure (f '' (T' : Set X)) at hy'
    rw [(hf.isClosedMap _ T'.isClosed).closure_eq] at hy'
    exact image_subset_range f T' hy'
  let pre (B : Set.Icc (m T) (m T')) : IrreducibleCloseds X :=
    ⟨f ⁻¹' (B.1 : Set Y),
      catenary_isIrreducible_preimage hf.isInducing B.1.isIrreducible (hrange B),
      B.1.isClosed.preimage hf.continuous⟩
  have hmap (B : Set.Icc (m T) (m T')) : m (pre B) = B.1 := by
    apply SetLike.coe_injective
    change closure (f '' (f ⁻¹' (B.1 : Set Y))) = (B.1 : Set Y)
    rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left (hrange B),
      B.1.isClosed.closure_eq]
  let e : Set.Icc T T' ≃o Set.Icc (m T) (m T') :=
    { toFun := fun A => ⟨m A, IrreducibleCloseds.map_mono hf.continuous A.2.1,
        IrreducibleCloseds.map_mono hf.continuous A.2.2⟩
      invFun := fun B => ⟨pre B, by
        change (T : Set X) ⊆ f ⁻¹' (B.1 : Set Y)
        rw [← hpre T]
        exact Set.preimage_mono B.2.1, by
        change f ⁻¹' (B.1 : Set Y) ⊆ (T' : Set X)
        rw [← hpre T']
        exact Set.preimage_mono B.2.2⟩
      left_inv := fun A => by
        apply Subtype.ext
        apply SetLike.coe_injective
        exact hpre A
      right_inv := fun B => Subtype.ext (hmap B)
      map_rel_iff' := by
        intro A B
        constructor
        · intro h
          change (A.1 : Set X) ⊆ (B.1 : Set X)
          rw [← hpre A.1, ← hpre B.1]
          exact Set.preimage_mono h
        · intro h
          exact IrreducibleCloseds.map_mono hf.continuous h }
  exact e

/-- A closed embedding preserves relative codimension of comparable irreducible closed subsets. -/
theorem _root_.Topology.IsClosedEmbedding.codimBetween_map_eq
    {Y : Type v} [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsClosedEmbedding f)
    {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    codimBetween (IrreducibleCloseds.map f hf.continuous T)
        (IrreducibleCloseds.map f hf.continuous T')
        (IrreducibleCloseds.map_mono hf.continuous hTT') =
      codimBetween T T' hTT' := by
  exact coheight_orderIso (catenaryClosedEmbeddingIntervalOrderIso hf hTT')
    (⟨T, le_rfl, hTT'⟩ : Set.Icc T T')

/-- Passing from a closed subspace to the ambient space preserves relative codimension between
irreducible closed subsets of that subspace. -/
theorem codimBetween_subtype_eq_of_isClosed
    {S : Set X} (hS : IsClosed S) {T T' : IrreducibleCloseds S} (hTT' : T ≤ T') :
    codimBetween T T' hTT' =
      codimBetween
        (IrreducibleCloseds.map (Subtype.val : S → X) continuous_subtype_val T)
        (IrreducibleCloseds.map (Subtype.val : S → X) continuous_subtype_val T')
        (IrreducibleCloseds.map_mono continuous_subtype_val hTT') := by
  exact (hS.isClosedEmbedding_subtypeVal.codimBetween_map_eq hTT').symm

/-- A topological space is catenary if every comparable pair of irreducible
closed subsets has finite relative codimension and every maximal chain in that interval has the
prescribed common length. -/
@[stacks 02I1]
class CatenarySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Comparable irreducible closed subsets have finite relative codimension. -/
  finite_codimBetween {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    codimBetween T T' hTT' < ⊤
  /-- Every maximal chain in an irreducible-closed interval has the prescribed common length. -/
  maximalIrreducibleClosedChainsHaveLength {T T' : IrreducibleCloseds X}
      (hTT' : T ≤ T') (s : Set (Set.Icc T T')) (hs : IsMaxChain (· ≤ ·) s) :
      s.encard = ENat.toNat (codimBetween T T' hTT') + 1

/-- The two defining conditions bundled by `CatenarySpace`: finite relative codimension and the
prescribed cardinality of every maximal chain in each irreducible-closed interval. -/
theorem catenarySpace_iff :
    CatenarySpace X ↔
      (∀ ⦃T T' : IrreducibleCloseds X⦄ (hTT' : T ≤ T'), codimBetween T T' hTT' < ⊤) ∧
      ∀ ⦃T T' : IrreducibleCloseds X⦄ (hTT' : T ≤ T')
        (s : Set (Set.Icc T T')) (hs : IsMaxChain (· ≤ ·) s),
        s.encard = ENat.toNat (codimBetween T T' hTT') + 1 := by
  constructor
  · intro h
    exact ⟨fun _ _ hTT' => h.finite_codimBetween hTT',
      fun _ _ hTT' s hs => h.maximalIrreducibleClosedChainsHaveLength hTT' s hs⟩
  · rintro ⟨hfin, hchain⟩
    exact ⟨fun {_ _} h => hfin h, fun {_ _} h s hs => hchain h s hs⟩

/-- Catenarity transports along an order isomorphism of irreducible closed subsets. -/
theorem CatenarySpace.of_irreducibleClosedsOrderIso
    {Y : Type v} [TopologicalSpace Y]
    (hX : CatenarySpace X) (e : IrreducibleCloseds X ≃o IrreducibleCloseds Y) :
    CatenarySpace Y := by
  constructor
  · intro T T' hTT'
    have h := hX.finite_codimBetween (e.symm.monotone hTT')
    rw [codimBetween_orderIso e.symm hTT'] at h
    exact h
  · intro T T' hTT' s hs
    let eI := catenaryIntervalOrderIso e.symm T T'
    have h := hX.maximalIrreducibleClosedChainsHaveLength
      (e.symm.monotone hTT') (eI '' s) (hs.image eI)
    rw [eI.injective.encard_image] at h
    rw [codimBetween_orderIso e.symm hTT'] at h
    exact h

/-- Catenarity transports across a homeomorphism. -/
theorem _root_.Homeomorph.catenarySpace
    {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y) [CatenarySpace X] :
    CatenarySpace Y := by
  let eI : IrreducibleCloseds X ≃o IrreducibleCloseds Y :=
    { toFun := fun T => ⟨e '' (T : Set X),
        T.isIrreducible.image e e.continuous.continuousOn, e.isClosedMap _ T.isClosed⟩
      invFun := fun T => ⟨e.symm '' (T : Set Y),
        T.isIrreducible.image e.symm e.symm.continuous.continuousOn,
        e.symm.isClosedMap _ T.isClosed⟩
      left_inv := fun T => by ext x; simp
      right_inv := fun T => by ext x; simp
      map_rel_iff' := by
        intro T T'
        exact Set.image_subset_image_iff e.injective }
  exact CatenarySpace.of_irreducibleClosedsOrderIso inferInstance eI

/-- Homeomorphic spaces are catenary simultaneously. -/
theorem _root_.Homeomorph.catenarySpace_iff
    {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    CatenarySpace X ↔ CatenarySpace Y := by
  constructor
  · intro h
    letI := h
    exact e.catenarySpace
  · intro h
    letI := h
    exact e.symm.catenarySpace

/-- Maximal chains below and above an element glue to a maximal chain, sharing one point. -/
private theorem catenaryMaxChain_union {α : Type*} [PartialOrder α] (b : α)
    {s : Set (Set.Iic b)} {t : Set (Set.Ici b)}
    (hs : IsMaxChain (· ≤ ·) s) (ht : IsMaxChain (· ≤ ·) t) :
    IsMaxChain (· ≤ ·) ((Subtype.val '' s) ∪ (Subtype.val '' t)) ∧
      ((Subtype.val '' s) ∪ (Subtype.val '' t)).encard + 1 = s.encard + t.encard := by
  have hbs : b ∈ Subtype.val '' s := ⟨⊤, hs.top_mem, rfl⟩
  have hbt : b ∈ Subtype.val '' t := ⟨⊥, ht.bot_mem, rfl⟩
  constructor
  · constructor
    · apply isChain_union.mpr
      refine ⟨(show Monotone (Subtype.val : Set.Iic b → α) from fun _ _ h => h).isChain_image
        hs.isChain,
        (show Monotone (Subtype.val : Set.Ici b → α) from fun _ _ h => h).isChain_image
        ht.isChain, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      exact Or.inl (x.2.trans y.2)
    · intro c hc hsub
      have hsl : s = (Subtype.val : Set.Iic b → α) ⁻¹' c :=
        hs.2 (hc.preimage _ _ _ Subtype.val_injective (fun _ _ h => h))
          (fun x hx => hsub (Or.inl ⟨x, hx, rfl⟩))
      have htr : t = (Subtype.val : Set.Ici b → α) ⁻¹' c :=
        ht.2 (hc.preimage _ _ _ Subtype.val_injective (fun _ _ h => h))
          (fun x hx => hsub (Or.inr ⟨x, hx, rfl⟩))
      apply Set.Subset.antisymm hsub
      intro x hx
      rcases hc.total hx (hsub (Or.inl hbs)) with hxb | hbx
      · exact Or.inl ⟨⟨x, hxb⟩, by rw [hsl]; exact hx, rfl⟩
      · exact Or.inr ⟨⟨x, hbx⟩, by rw [htr]; exact hx, rfl⟩
  · have hinter : (Subtype.val '' s) ∩ (Subtype.val '' t) = {b} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, z, hz, hzy⟩
        exact le_antisymm y.2 (hzy ▸ z.2)
      · rintro rfl
        exact ⟨hbs, hbt⟩
    have hcard := Set.encard_union_add_encard_inter (Subtype.val '' s) (Subtype.val '' t)
    rw [hinter, Set.encard_singleton, Subtype.val_injective.encard_image,
      Subtype.val_injective.encard_image] at hcard
    exact hcard

namespace CatenarySpace

/-- In a catenary space, relative codimension is additive along chains of irreducible closed
subsets. -/
theorem codimBetween_additive [CatenarySpace X] {T T' T'' : IrreducibleCloseds X}
    (hTT' : T ≤ T') (hT'T'' : T' ≤ T'') :
    codimBetween T T'' (hTT'.trans hT'T'') =
      codimBetween T T' hTT' + codimBetween T' T'' hT'T'' := by
  let b : Set.Icc T T'' := ⟨T', hTT', hT'T''⟩
  let eL : Set.Icc T T' ≃o Set.Iic b :=
    { toFun := fun z => ⟨⟨z.1, z.2.1, z.2.2.trans hT'T''⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let eR : Set.Icc T' T'' ≃o Set.Ici b :=
    { toFun := fun z => ⟨⟨z.1, hTT'.trans z.2.1, z.2.2⟩, z.2.1⟩
      invFun := fun z => ⟨z.1.1, z.2, z.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let s := maxChain (α := Set.Icc T T') (· ≤ ·)
  let t := maxChain (α := Set.Icc T' T'') (· ≤ ·)
  have hs : IsMaxChain (· ≤ ·) s := maxChain_spec
  have ht : IsMaxChain (· ≤ ·) t := maxChain_spec
  obtain ⟨hmax, hcard⟩ := catenaryMaxChain_union b (hs.image eL) (ht.image eR)
  rw [CatenarySpace.maximalIrreducibleClosedChainsHaveLength
      (hTT'.trans hT'T'') _ hmax,
    eL.injective.encard_image, eR.injective.encard_image,
    CatenarySpace.maximalIrreducibleClosedChainsHaveLength hTT' s hs,
    CatenarySpace.maximalIrreducibleClosedChainsHaveLength hT'T'' t ht] at hcard
  have hn : (codimBetween T T'' (hTT'.trans hT'T'')).toNat + 1 + 1 =
      ((codimBetween T T' hTT').toNat + 1) +
        ((codimBetween T' T'' hT'T'').toNat + 1) := by
    exact_mod_cast hcard
  have heq : (codimBetween T T'' (hTT'.trans hT'T'')).toNat =
      (codimBetween T T' hTT').toNat + (codimBetween T' T'' hT'T'').toNat := by
    omega
  have hfin₁ := (CatenarySpace.finite_codimBetween hTT').ne
  have hfin₂ := (CatenarySpace.finite_codimBetween hT'T'').ne
  have hfin₃ := (CatenarySpace.finite_codimBetween (hTT'.trans hT'T'')).ne
  rw [← ENat.coe_toNat hfin₃, ← ENat.coe_toNat hfin₁, ← ENat.coe_toNat hfin₂,
    ← Nat.cast_add, Nat.cast_inj]
  exact heq

end CatenarySpace

/-- Flatten an interval in an upward closed subposet. -/
private def catenarySubtypeIntervalOrderIso {α : Type*} [PartialOrder α]
    {P : α → Prop} (hP : ∀ {a b}, a ≤ b → P a → P b) (a b : Subtype P) :
    Set.Icc a b ≃o Set.Icc a.val b.val where
  toFun z := ⟨z.1.1, z.2.1, z.2.2⟩
  invFun z := ⟨⟨z.1, hP z.2.1 a.2⟩, z.2.1, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Identify an open-subspace interval with the ambient interval. -/
private noncomputable def catenaryOpenEmbeddingIntervalOrderIso
    {Y : Type v} [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    (T T' : IrreducibleCloseds X) :
    Set.Icc T T' ≃o Set.Icc
      (IrreducibleCloseds.map f hf.continuous T)
      (IrreducibleCloseds.map f hf.continuous T') :=
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hf
  (catenaryIntervalOrderIso e T T').trans
    (catenarySubtypeIntervalOrderIso
      (fun h hne => hne.mono (Set.preimage_mono h)) (e T) (e T'))

/-- An isomorphism of intervals preserves the codimension of their endpoints. -/
private theorem catenaryCodimBetween_eq_of_intervalOrderIso
    {Y : Type v} [TopologicalSpace Y]
    {T T' : IrreducibleCloseds X} (hTT' : T ≤ T')
    {S S' : IrreducibleCloseds Y} (hSS' : S ≤ S')
    (e : Set.Icc T T' ≃o Set.Icc S S') :
    codimBetween T T' hTT' = codimBetween S S' hSS' := by
  let a : Set.Icc T T' := ⟨T, le_rfl, hTT'⟩
  let b : Set.Icc S S' := ⟨S, le_rfl, hSS'⟩
  have he : e a = b := by
    apply le_antisymm
    · have h := e.monotone (show a ≤ e.symm b from (e.symm b).2.1)
      simpa only [OrderIso.apply_symm_apply] using h
    · exact (e a).2.1
  have h := coheight_orderIso e a
  rw [he] at h
  exact h.symm

/-- Catenarity follows if every interval is isomorphic to an interval in a catenary space. -/
private theorem catenarySpace_of_intervals
    {Y : Type v} [TopologicalSpace Y] [CatenarySpace Y]
    (h : ∀ (T T' : IrreducibleCloseds X) (hTT' : T ≤ T'),
      ∃ (S S' : IrreducibleCloseds Y) (hSS' : S ≤ S'),
        Nonempty (Set.Icc T T' ≃o Set.Icc S S')) : CatenarySpace X := by
  constructor
  · intro T T' hTT'
    obtain ⟨S, S', hSS', ⟨e⟩⟩ := h T T' hTT'
    rw [catenaryCodimBetween_eq_of_intervalOrderIso hTT' hSS' e]
    exact CatenarySpace.finite_codimBetween hSS'
  · intro T T' hTT' s hs
    obtain ⟨S, S', hSS', ⟨e⟩⟩ := h T T' hTT'
    have hchain := CatenarySpace.maximalIrreducibleClosedChainsHaveLength
      hSS' (e '' s) (hs.image e)
    rw [e.injective.encard_image,
      ← catenaryCodimBetween_eq_of_intervalOrderIso hTT' hSS' e] at hchain
    exact hchain

/-- Open embeddings inherit catenarity. -/
private theorem catenarySpace_of_isOpenEmbedding
    {Y : Type v} [TopologicalSpace Y] [CatenarySpace Y]
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) : CatenarySpace X := by
  apply catenarySpace_of_intervals (Y := Y)
  intro T T' hTT'
  exact ⟨_, _, IrreducibleCloseds.map_mono hf.continuous hTT',
    ⟨catenaryOpenEmbeddingIntervalOrderIso hf T T'⟩⟩

/-- Closed embeddings inherit catenarity. -/
private theorem catenarySpace_of_isClosedEmbedding
    {Y : Type v} [TopologicalSpace Y] [CatenarySpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) : CatenarySpace X := by
  apply catenarySpace_of_intervals (Y := Y)
  intro T T' hTT'
  exact ⟨_, _, IrreducibleCloseds.map_mono hf.continuous hTT',
    ⟨catenaryClosedEmbeddingIntervalOrderIso hf hTT'⟩⟩

namespace IsOpenCover

/-- Catenarity can be checked on every member of a fixed open cover. -/
theorem catenarySpace_iff {ι : Type v} {U : ι → Opens X} (hU : IsOpenCover U) :
    CatenarySpace X ↔ ∀ i, CatenarySpace (U i) := by
  constructor
  · intro h i
    letI := h
    exact catenarySpace_of_isOpenEmbedding (U i).isOpen.isOpenEmbedding_subtypeVal
  · intro h
    have hinterval (T T' : IrreducibleCloseds X) (hTT' : T ≤ T') :
        ∃ i, ∃ (S S' : IrreducibleCloseds (U i)) (hSS' : S ≤ S'),
          Nonempty (Set.Icc T T' ≃o Set.Icc S S') := by
      obtain ⟨x, hx⟩ := T.isIrreducible.nonempty
      obtain ⟨i, hxi⟩ := hU.exists_mem x
      let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding
        (Subtype.val : U i → X) (U i).isOpen.isOpenEmbedding_subtypeVal
      let A : {V : IrreducibleCloseds X | (Subtype.val ⁻¹' (V : Set X) : Set (U i)).Nonempty} :=
        ⟨T, ⟨⟨x, hxi⟩, hx⟩⟩
      let B : {V : IrreducibleCloseds X | (Subtype.val ⁻¹' (V : Set X) : Set (U i)).Nonempty} :=
        ⟨T', ⟨⟨x, hxi⟩, hTT' hx⟩⟩
      let d := catenarySubtypeIntervalOrderIso
        (fun h hne => hne.mono (Set.preimage_mono h)) A B
      exact ⟨i, e.symm A, e.symm B, e.symm.monotone hTT',
        ⟨d.symm.trans (catenaryIntervalOrderIso e.symm A B)⟩⟩
    constructor
    · intro T T' hTT'
      obtain ⟨i, S, S', hSS', ⟨e⟩⟩ := hinterval T T' hTT'
      letI := h i
      rw [catenaryCodimBetween_eq_of_intervalOrderIso hTT' hSS' e]
      exact CatenarySpace.finite_codimBetween hSS'
    · intro T T' hTT' s hs
      obtain ⟨i, S, S', hSS', ⟨e⟩⟩ := hinterval T T' hTT'
      letI := h i
      have hchain := CatenarySpace.maximalIrreducibleClosedChainsHaveLength
        hSS' (e '' s) (hs.image e)
      rw [e.injective.encard_image,
        ← catenaryCodimBetween_eq_of_intervalOrderIso hTT' hSS' e] at hchain
      exact hchain

end IsOpenCover

/-- A topological space is catenary if and only if it has an open covering by
catenary open subspaces. -/
@[stacks 02I2 "catenarity is local for an open covering"]
theorem catenarySpace_iff_hasOpenCoverByCatenarySpaces :
    CatenarySpace X ↔
      ∃ (ι : Type v) (U : ι → Opens X), IsOpenCover U ∧ ∀ i, CatenarySpace (U i) := by
  constructor
  · intro h
    have hU : IsOpenCover (fun _ : ULift.{v} Unit => (⊤ : Opens X)) := by
      simp [IsOpenCover]
    exact ⟨ULift.{v} Unit, _, hU, hU.catenarySpace_iff.mp h⟩
  · rintro ⟨ι, U, hU, h⟩
    exact hU.catenarySpace_iff.mpr h

/-- Every locally closed subspace of a catenary topological space is catenary. -/
@[stacks 02I2 "locally closed subspaces of catenary spaces are catenary"]
protected theorem _root_.IsLocallyClosed.catenarySpace [CatenarySpace X] {Y : Set X}
    (hY : IsLocallyClosed Y) : CatenarySpace Y := by
  letI : CatenarySpace (closure Y) :=
    catenarySpace_of_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
  have hopen : IsOpen ((Subtype.val : closure Y → X) ⁻¹' Y) :=
    hY.isOpen_preimage_val_closure
  letI : CatenarySpace ((Subtype.val : closure Y → X) ⁻¹' Y) :=
    catenarySpace_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal
  let e : ((Subtype.val : closure Y → X) ⁻¹' Y) ≃ₜ Y :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, subset_closure x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.catenarySpace

/-- Every bundled open subspace of a catenary space inherits the canonical catenary instance. -/
instance instCatenarySpaceOpens (U : Opens X) [CatenarySpace X] : CatenarySpace U :=
  U.isOpen.isLocallyClosed.catenarySpace

/-- A natural-valued rank increasing by one on covers counts every maximal chain. -/
private theorem catenaryMaxChain_card_of_rank {α : Type*} [PartialOrder α] [BoundedOrder α]
    (r : α → ℕ) (hr : StrictMono r)
    (hcov : ∀ {a b}, a ⋖ b → r b = r a + 1) (hbot : r ⊥ = 0)
    {s : Set α} (hs : IsMaxChain (· ≤ ·) s) : s.encard = (r ⊤ : ℕ∞) + 1 := by
  classical
  let f := Flag.ofIsMaxChain s hs
  have hm : StrictMono (fun x : f => r x.val) := fun _ _ h => hr h
  let g : f → Fin (r ⊤ + 1) := fun x => ⟨r x.val, Nat.lt_succ_of_le (hr.monotone le_top)⟩
  letI : Finite f := Finite.of_injective g (fun a b h => hm.injective (congrArg Fin.val h))
  letI : Fintype f := Fintype.ofFinite f
  let n := Fintype.card f - 1
  have hn : Fintype.card f = n + 1 := by
    have hpos : 0 < Fintype.card f := Fintype.card_pos_iff.mpr ⟨⊥⟩
    dsimp [n]
    omega
  let e : Fin (n + 1) ≃o f := Fintype.orderIsoFinOfCardEq f hn
  have hzero : r (e 0) = 0 := by
    rw [show e 0 = ⊥ from e.map_bot]
    exact hbot
  have hstep (i : Fin n) : r (e i.succ) = r (e i.castSucc) + 1 := by
    apply hcov
    apply Flag.coe_covBy_coe.mpr
    apply (apply_covBy_apply_iff e).mpr
    constructor
    · exact i.castSucc_lt_succ
    · intro z hz₁ hz₂
      have h₁ : i.val < z.val := hz₁
      have h₂ : z.val < i.val + 1 := hz₂
      omega
  have hval (i : Fin (n + 1)) : r (e i) = i.val := by
    induction i using Fin.induction with
    | zero => exact hzero
    | succ i ih => rw [hstep i, ih]; rfl
  have htop : r ⊤ = n := by
    have h := hval (Fin.last n)
    have he : e (Fin.last n) = ⊤ := e.map_top
    rw [he] at h
    exact h
  calc
    s.encard = (Fintype.card f : ℕ∞) := (Set.coe_fintypeCard (f : Set α)).symm
    _ = (r ⊤ : ℕ∞) + 1 := by rw [hn, htop]; simp

/-- A proper inclusion of irreducible closed subsets has positive relative codimension. -/
private theorem catenaryCodimBetween_pos {X : Type*} [TopologicalSpace X]
    {T T' : IrreducibleCloseds X} (h : T < T') : 0 < codimBetween T T' h.le := by
  apply coheight_pos.mpr
  intro hmax
  exact h.not_ge (hmax (show (⟨T, le_rfl, h.le⟩ : Icc T T') ≤ ⟨T', h.le, le_rfl⟩ from h.le))

/-- A covering inclusion of irreducible closed subsets has relative codimension one. -/
private theorem catenaryCodimBetween_of_covBy {X : Type*} [TopologicalSpace X]
    {T T' : IrreducibleCloseds X} (h : T ⋖ T') : codimBetween T T' h.le = 1 := by
  letI : BoundedOrder (Set.Icc T T') :=
    { bot := ⟨T, le_rfl, h.le⟩
      bot_le := fun z => z.2.1
      top := ⟨T', h.le, le_rfl⟩
      le_top := fun z => z.2.2 }
  letI : IsSimpleOrder (Set.Icc T T') :=
    { exists_pair_ne := ⟨⊥, ⊤, fun he => h.ne (congrArg Subtype.val he)⟩
      eq_bot_or_eq_top := fun z => (h.eq_or_eq z.2.1 z.2.2).imp Subtype.ext Subtype.ext }
  apply WithBot.coe_injective
  exact (codimBetween_eq_krullDim h.le).trans krullDim_of_isSimpleOrder

/-- Finite additive relative codimension gives a rank on each irreducible-closed interval. -/
private theorem catenarySpace_of_finite_additive {X : Type*} [TopologicalSpace X]
    (hfin : ∀ ⦃T T' : IrreducibleCloseds X⦄ (hTT' : T ≤ T'), codimBetween T T' hTT' < ⊤)
    (hadd : ∀ ⦃T T' T'' : IrreducibleCloseds X⦄ (hTT' : T ≤ T') (hT'T'' : T' ≤ T''),
      codimBetween T T'' (hTT'.trans hT'T'') =
        codimBetween T T' hTT' + codimBetween T' T'' hT'T'') : CatenarySpace X := by
  constructor
  · intro T T' hTT'
    exact hfin hTT'
  · intro T T' hTT' s hs
    letI : BoundedOrder (Set.Icc T T') :=
      { bot := ⟨T, le_rfl, hTT'⟩
        bot_le := fun z => z.2.1
        top := ⟨T', hTT', le_rfl⟩
        le_top := fun z => z.2.2 }
    let r : Set.Icc T T' → ℕ := fun z => (codimBetween T z.val z.2.1).toNat
    have hr (z : Set.Icc T T') : (r z : ℕ∞) = codimBetween T z.val z.2.1 :=
      ENat.coe_toNat (hfin z.2.1).ne
    have hstrict : StrictMono r := by
      intro a b hab
      have hpos := catenaryCodimBetween_pos (show a.val < b.val from hab)
      have he := hadd a.2.1 (show a.val ≤ b.val from hab.le)
      rw [← hr a, ← hr b] at he
      have hd := ENat.coe_toNat (hfin (show a.val ≤ b.val from hab.le)).ne
      rw [← hd] at he hpos
      norm_cast at he hpos
      omega
    have hcov : ∀ {a b : Set.Icc T T'}, a ⋖ b → r b = r a + 1 := by
      intro a b hab
      have hcov' : a.val ⋖ b.val := by
        apply covBy_of_eq_or_eq (show a.val < b.val from hab.lt)
        intro c hac hcb
        have hc := hab.eq_or_eq (c := ⟨c, a.2.1.trans hac, hcb.trans b.2.2⟩) hac hcb
        exact hc.imp (congrArg Subtype.val) (congrArg Subtype.val)
      have he := hadd a.2.1 hab.le
      rw [catenaryCodimBetween_of_covBy hcov', ← hr a, ← hr b] at he
      exact_mod_cast he
    have hbot : r ⊥ = 0 := by
      have hzero : codimBetween T T le_rfl = 0 := by
        apply coheight_eq_zero.mpr
        intro z hz
        exact z.2.2
      exact congrArg ENat.toNat hzero
    exact catenaryMaxChain_card_of_rank r hstrict hcov hbot hs


/-- A topological space is catenary if and only if relative codimension between
comparable irreducible closed subsets is finite and additive along chains. -/
@[stacks 02I6]
theorem catenarySpace_iff_finite_codimBetween_and_codimBetween_additive :
    CatenarySpace X ↔
      (∀ ⦃T T' : IrreducibleCloseds X⦄ (hTT' : T ≤ T'), codimBetween T T' hTT' < ⊤) ∧
      (∀ ⦃T T' T'' : IrreducibleCloseds X⦄
          (hTT' : T ≤ T') (hT'T'' : T' ≤ T''),
          codimBetween T T'' (hTT'.trans hT'T'') =
            codimBetween T T' hTT' + codimBetween T' T'' hT'T'') := by
  constructor
  · intro h
    letI := h
    exact ⟨fun {_ _} hTT' => CatenarySpace.finite_codimBetween hTT',
      fun {_ _ _} hTT' hT'T'' => CatenarySpace.codimBetween_additive hTT' hT'T''⟩
  · rintro ⟨hfin, hadd⟩
    exact catenarySpace_of_finite_additive hfin hadd

end TopologicalSpace
