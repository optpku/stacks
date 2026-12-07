module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Bounded Cohomological Spectral Sequences

@stack 0BDU
@stack 0BDV

This file contains regularity, coregularity, and boundedness conditions for a cohomological
spectral sequence.  These conditions depend only on the spectral sequence itself.  The cycle and
boundary stabilization criteria use the page-filtration owner after reindexing an arbitrary
initial page as page one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

namespace Page
namespace One

/-- Forgetting the zeroth page views a cohomological spectral sequence starting at zero as the
same spectral sequence starting at page one. -/
@[stacks 0BDU "page-one presentation"]
abbrev ofZero (E : CohomologicalSpectralSequence C 0) :
    SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  SpectralSequence.Page.One.ofZero E

/-- Reindexing a page `r ≥ 1` from an initial page `r₀` produces a page at least `r₀`. -/
theorem le_reindexedPage (r₀ r : ℤ) (hr : 1 ≤ r) : r₀ ≤ r₀ + r - 1 := by
  omega

/-- Consecutive page indices remain consecutive after shifting the initial page. -/
theorem reindexedPage_succ (r₀ : ℤ) {r s : ℤ} (hrs : r + 1 = s) :
    r₀ + r - 1 + 1 = r₀ + s - 1 := by
  omega

/-- Reindex a cohomological spectral sequence from its initial page as a spectral sequence
starting at page one. -/
@[stacks 0BDU "page-one presentation"]
abbrev ofInitial (E : CohomologicalSpectralSequence C r₀) :
    SpectralSequence C
      (fun r ↦ ComplexShape.up' (⟨r₀ + r - 1, 1 - (r₀ + r - 1)⟩ : ℤ × ℤ)) 1 where
  page r hr := E.page (r₀ + r - 1) (le_reindexedPage r₀ r hr)
  iso r r' pq hrr' hr := E.iso (r₀ + r - 1) (r₀ + r' - 1) pq
    (reindexedPage_succ r₀ hrr') (le_reindexedPage r₀ r hr)

/-- The positive page-one index corresponding to a page `r` of a spectral sequence starting at
`r₀`. -/
theorem index_pos (r₀ r : ℤ) (hr : r₀ ≤ r) :
    0 < Int.toNat (r - r₀ + 1) := by
  omega

/-- The positive page-one index corresponding to a page `r ≥ r₀`. -/
@[stacks 0BDU "positive reindexed page index"]
def index (r₀ r : ℤ) (hr : r₀ ≤ r) : ℕ+ :=
  ⟨Int.toNat (r - r₀ + 1), index_pos r₀ r hr⟩

end One

namespace Initial

/-- The support of the initial page on the antidiagonal of total degree `n`. -/
@[stacks 0BDU "initial-page antidiagonal support"]
def antidiagonalSupport (E : CohomologicalSpectralSequence C r₀) (n : ℤ) : Set ℤ :=
  {p : ℤ | ¬ IsZero ((E.page r₀).X (p, n - p))}

end Initial
end Page

/-- A successor page is still at least the initial page. -/
theorem le_page_succ {r₀ r : ℤ} (hr : r₀ ≤ r) : r₀ ≤ r + 1 := by
  omega

namespace Page.One

/-- Reindexing the initial page gives the first positive page. -/
@[simp]
theorem index_initial (r₀ : ℤ) :
    index r₀ r₀ le_rfl = 1 := by
  apply Subtype.ext
  simp [index]

/-- Reindexing commutes with advancing to the next page. -/
@[simp]
theorem index_succ {r₀ r : ℤ} (hr : r₀ ≤ r) :
    index r₀ (r + 1) (le_page_succ hr) = index r₀ r hr + 1 := by
  apply Subtype.ext
  change Int.toNat (r + 1 - r₀ + 1) = Int.toNat (r - r₀ + 1) + 1
  omega

end Page.One

/-- The cycle piece `Z_r^{p,q}` viewed as a subobject of the initial-page entry. -/
@[stacks 0BDU "cycle filtration from an arbitrary initial page"]
abbrev cycle (E : CohomologicalSpectralSequence C r₀) (pq : ℤ × ℤ)
    (r : ℤ) (hr : r₀ ≤ r) :=
  (Page.One.ofInitial E).cycle pq (Page.One.index r₀ r hr)

/-- The boundary piece `B_r^{p,q}` viewed as a subobject of the initial-page entry. -/
@[stacks 0BDU "boundary filtration from an arbitrary initial page"]
abbrev boundary (E : CohomologicalSpectralSequence C r₀) (pq : ℤ × ℤ)
    (r : ℤ) (hr : r₀ ≤ r) :=
  (Page.One.ofInitial E).boundary pq (Page.One.index r₀ r hr)

/-- A cohomological spectral sequence is regular when every outgoing differential eventually
vanishes at every bidegree. -/
@[stacks 0BDU]
def IsRegular (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    (E.page r).d (p, q) (p + r, q - r + 1) = 0

/-- A cohomological spectral sequence is coregular when every incoming differential eventually
vanishes at every bidegree. -/
@[stacks 0BDU]
def IsCoregular (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    (E.page r).d (p - r, q + r - 1) (p, q) = 0

/-- A cohomological spectral sequence is bounded when every initial-page antidiagonal has finite
support. -/
@[stacks 0BDU]
def IsBounded (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, (Page.Initial.antidiagonalSupport E n).Finite

/-- A cohomological spectral sequence is bounded below when, on every initial-page antidiagonal,
the entries vanish for all sufficiently large first indices. -/
@[stacks 0BDU]
def IsBoundedBelow (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, ∃ b : ℤ, ∀ ⦃p : ℤ⦄, b ≤ p → IsZero ((E.page r₀).X (p, n - p))

/-- A cohomological spectral sequence is bounded above when, on every initial-page antidiagonal,
the entries vanish for all sufficiently small first indices. -/
@[stacks 0BDU]
def IsBoundedAbove (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, ∃ b : ℤ, ∀ ⦃p : ℤ⦄, p ≤ b → IsZero ((E.page r₀).X (p, n - p))

/-- Bounded-below spectral sequences are exactly those whose initial-page antidiagonal supports
are bounded above. -/
theorem isBoundedBelow_iff_bddAbove (E : CohomologicalSpectralSequence C r₀) :
    IsBoundedBelow E ↔ ∀ n : ℤ, BddAbove (Page.Initial.antidiagonalSupport E n) := by
  classical
  constructor
  · intro h n
    obtain ⟨b, hb⟩ := h n
    refine ⟨b, ?_⟩
    intro p hp
    by_contra hpb
    exact hp (hb (by omega))
  · intro h n
    obtain ⟨b, hb⟩ := h n
    refine ⟨b + 1, ?_⟩
    intro p hp
    by_contra hz
    have hpb := hb hz
    omega

/-- Bounded-above spectral sequences are exactly those whose initial-page antidiagonal supports
are bounded below. -/
theorem isBoundedAbove_iff_bddBelow (E : CohomologicalSpectralSequence C r₀) :
    IsBoundedAbove E ↔ ∀ n : ℤ, BddBelow (Page.Initial.antidiagonalSupport E n) := by
  classical
  constructor
  · intro h n
    obtain ⟨b, hb⟩ := h n
    refine ⟨b, ?_⟩
    intro p hp
    by_contra hbp
    exact hp (hb (by omega))
  · intro h n
    obtain ⟨b, hb⟩ := h n
    refine ⟨b - 1, ?_⟩
    intro p hp
    by_contra hz
    have hbp := hb hz
    omega

/-- A cycle stage stays unchanged exactly when the outgoing page differential vanishes. -/
theorem Page.One.cycle_eq_succ_iff {κ : Type*} {c : ℤ → ComplexShape κ}
    (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) :
    E.cycle pq r = E.cycle pq (r + 1) ↔ (E.positivePage r).dFrom pq = 0 := by
  rw [SpectralSequence.Cycle.succ_eq_pullback]
  constructor
  · intro h
    have hp : (Subobject.pullback (E.cycleToPage pq r)).obj
        (kernelSubobject ((E.positivePage r).dFrom pq)) = ⊤ := by
      apply Subobject.map_obj_injective (E.cycle pq r).arrow
      rw [Subobject.map_top, Subobject.mk_arrow]
      exact h.symm
    have hf := (pullback_factors_iff (E.cycleToPage pq r)
      (kernelSubobject ((E.positivePage r).dFrom pq)) (𝟙 _)).mp
        (by rw [hp]; exact Subobject.top_factors _)
    have hz := (kernelSubobject_factors_iff _ _).mp hf
    apply (cancel_epi (E.cycleToPage pq r)).mp
    simpa using hz
  · intro h
    rw [h, kernelSubobject_zero, Subobject.pullback_top,
      Subobject.map_top, Subobject.mk_arrow]

/-- The kernel of the recursive page projection is the recursive boundary stage. -/
theorem Page.One.cycleToPage_comp_eq_zero_iff (P : HomologyPageTower C) (r : ℕ+)
    {A : C} (f : A ⟶ (P.cycle r : C)) :
    f ≫ P.cycleToPage r = 0 ↔ (P.boundary r).Factors (f ≫ (P.cycle r).arrow) := by
  constructor
  · intro h
    apply (HomologyPageTower.cycleStage_toPage_comp_eq_zero_iff P r.natPred f).mp
    apply zero_of_comp_mono (eqToIso (congrArg P.page (PNat.succPNat_natPred r))).hom
    simpa only [HomologyPageTower.cycleToPage, Category.assoc] using h
  · intro h
    have hz := (HomologyPageTower.cycleStage_toPage_comp_eq_zero_iff P r.natPred f).mpr h
    simp only [HomologyPageTower.cycleToPage, ← Category.assoc, hz, zero_comp]

/-- A boundary stage stays unchanged exactly when the incoming page differential vanishes. -/
theorem Page.One.boundary_eq_succ_iff {κ : Type*} {c : ℤ → ComplexShape κ}
    (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) :
    E.boundary pq r = E.boundary pq (r + 1) ↔ (E.positivePage r).dTo pq = 0 := by
  let P := E.homologyPageTower pq
  let T := (Subobject.pullback (E.cycleToPage pq r)).obj
    (imageSubobject ((E.positivePage r).dTo pq))
  have hnext : E.boundary pq (r + 1) =
      Subobject.mk (T.arrow ≫ (E.cycle pq r).arrow) := by
    rw [SpectralSequence.Boundary.succ_eq_pullback]
    change (Subobject.map (E.cycle pq r).arrow).obj T = _
    have hm := congrArg (Subobject.map (E.cycle pq r).arrow).obj (Subobject.mk_arrow T)
    simpa only [Subobject.map_mk] using hm.symm
  constructor
  · intro h
    have hb : (P.boundary r).Factors (T.arrow ≫ (P.cycle r).arrow) := by
      change (E.boundary pq r).Factors _
      rw [h, hnext]
      exact Subobject.mk_factors_self _
    have hz := (Page.One.cycleToPage_comp_eq_zero_iff P r T.arrow).mpr hb
    have hw := (Subobject.isPullback (E.cycleToPage pq r)
      (imageSubobject ((E.positivePage r).dTo pq))).w
    haveI : Epi (Subobject.pullbackπ (E.cycleToPage pq r)
        (imageSubobject ((E.positivePage r).dTo pq))) :=
      Abelian.epi_fst_of_isLimit _ _ (Subobject.isPullback _ _).isLimit
    have hi : (imageSubobject ((E.positivePage r).dTo pq)).arrow = 0 :=
      zero_of_epi_comp _ (hw.trans hz)
    rw [← imageSubobject_arrow_comp ((E.positivePage r).dTo pq), hi, comp_zero]
  · intro h
    apply le_antisymm (SpectralSequence.Boundary.le_succ E pq r)
    rw [hnext]
    have hz : T.arrow ≫ P.cycleToPage r = 0 := by
      change T.arrow ≫ E.cycleToPage pq r = 0
      rw [← (Subobject.isPullback (E.cycleToPage pq r)
        (imageSubobject ((E.positivePage r).dTo pq))).w]
      have hi : (imageSubobject ((E.positivePage r).dTo pq)).arrow = 0 :=
        zero_of_epi_comp (factorThruImageSubobject ((E.positivePage r).dTo pq))
          (by simpa only [imageSubobject_arrow_comp] using h)
      rw [hi, comp_zero]
    have hb := (Page.One.cycleToPage_comp_eq_zero_iff P r T.arrow).mp hz
    exact Subobject.mk_le_of_comm ((P.boundary r).factorThru _ hb)
      ((P.boundary r).factorThru_arrow _ hb)

/-- The page-one index recovers the original integer page after shifting back. -/
theorem Page.One.reindexed_index {r : ℤ} (hr : r₀ ≤ r) :
    r₀ + (Page.One.index r₀ r hr : ℤ) - 1 = r := by
  dsimp [Page.One.index]
  omega

/-- Vanishing of a page differential is preserved by the initial-page reindexing. -/
theorem Page.One.reindexed_d_eq_zero_iff (E : CohomologicalSpectralSequence C r₀)
    (pq pq' : ℤ × ℤ) (i : ℕ+) (r : ℤ) (hr : r₀ ≤ r)
    (hi : r₀ + (i : ℤ) - 1 = r) :
    ((Page.One.ofInitial E).positivePage i).d pq pq' = 0 ↔
      (E.page r hr).d pq pq' = 0 := by
  subst r
  rfl

/-- Single-step cycle stabilization at an arbitrary initial page. -/
theorem cycle_eq_succ_iff (E : CohomologicalSpectralSequence C r₀)
    (p q r : ℤ) (hr : r₀ ≤ r) :
    E.cycle (p, q) r hr = E.cycle (p, q) (r + 1) (le_page_succ hr) ↔
      (E.page r hr).d (p, q) (p + r, q - r + 1) = 0 := by
  change (Page.One.ofInitial E).cycle (p, q) (Page.One.index r₀ r hr) =
    (Page.One.ofInitial E).cycle (p, q)
      (Page.One.index r₀ (r + 1) (le_page_succ hr)) ↔ _
  rw [Page.One.index_succ hr, Page.One.cycle_eq_succ_iff]
  let F := Page.One.ofInitial E
  let i := Page.One.index r₀ r hr
  have hi : r₀ + (i : ℤ) - 1 = r := Page.One.reindexed_index hr
  have hrel : (ComplexShape.up' (⟨r₀ + (i : ℤ) - 1,
      1 - (r₀ + (i : ℤ) - 1)⟩ : ℤ × ℤ)).Rel
      (p, q) (p + r, q - r + 1) := by
    change (p, q) + (r₀ + (i : ℤ) - 1, 1 - (r₀ + (i : ℤ) - 1)) = _
    ext <;> dsimp <;> omega
  change (F.positivePage i).dFrom (p, q) = 0 ↔ _
  rw [(F.positivePage i).dFrom_eq hrel]
  constructor
  · intro h
    have h' := congrArg (fun f => f ≫ ((F.positivePage i).xNextIso hrel).hom) h
    apply (Page.One.reindexed_d_eq_zero_iff E (p, q) (p + r, q - r + 1) i r hr hi).mp
    simpa using h'
  · intro h
    have hd := (Page.One.reindexed_d_eq_zero_iff E
      (p, q) (p + r, q - r + 1) i r hr hi).mpr h
    change (F.positivePage i).d (p, q) (p + r, q - r + 1) = 0 at hd
    rw [hd, zero_comp]

/-- Single-step boundary stabilization at an arbitrary initial page. -/
theorem boundary_eq_succ_iff (E : CohomologicalSpectralSequence C r₀)
    (p q r : ℤ) (hr : r₀ ≤ r) :
    E.boundary (p, q) r hr = E.boundary (p, q) (r + 1) (le_page_succ hr) ↔
      (E.page r hr).d (p - r, q + r - 1) (p, q) = 0 := by
  change (Page.One.ofInitial E).boundary (p, q) (Page.One.index r₀ r hr) =
    (Page.One.ofInitial E).boundary (p, q)
      (Page.One.index r₀ (r + 1) (le_page_succ hr)) ↔ _
  rw [Page.One.index_succ hr, Page.One.boundary_eq_succ_iff]
  let F := Page.One.ofInitial E
  let i := Page.One.index r₀ r hr
  have hi : r₀ + (i : ℤ) - 1 = r := Page.One.reindexed_index hr
  have hrel : (ComplexShape.up' (⟨r₀ + (i : ℤ) - 1,
      1 - (r₀ + (i : ℤ) - 1)⟩ : ℤ × ℤ)).Rel
      (p - r, q + r - 1) (p, q) := by
    change (p - r, q + r - 1) +
      (r₀ + (i : ℤ) - 1, 1 - (r₀ + (i : ℤ) - 1)) = _
    ext <;> dsimp <;> omega
  change (F.positivePage i).dTo (p, q) = 0 ↔ _
  rw [(F.positivePage i).dTo_eq hrel]
  constructor
  · intro h
    have h' := congrArg (fun f => ((F.positivePage i).xPrevIso hrel).inv ≫ f) h
    apply (Page.One.reindexed_d_eq_zero_iff E (p - r, q + r - 1) (p, q) i r hr hi).mp
    simpa using h'
  · intro h
    have hd := (Page.One.reindexed_d_eq_zero_iff E
      (p - r, q + r - 1) (p, q) i r hr hi).mpr h
    change (F.positivePage i).d (p - r, q + r - 1) (p, q) = 0 at hd
    rw [hd, comp_zero]

/-- Regularity is equivalent to eventual stabilization of every cycle piece. -/
@[stacks 0BDV]
theorem IsRegular.iff_eventually_cycle_eq (E : CohomologicalSpectralSequence C r₀) :
    IsRegular E ↔
      ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
        E.cycle (p, q) r hr = E.cycle (p, q) (r + 1) (le_page_succ hr) := by
  constructor
  · intro h p q
    obtain ⟨b, hb⟩ := h p q
    exact ⟨b, fun _ hr hbr => (cycle_eq_succ_iff E p q _ hr).mpr (hb hr hbr)⟩
  · intro h p q
    obtain ⟨b, hb⟩ := h p q
    exact ⟨b, fun _ hr hbr => (cycle_eq_succ_iff E p q _ hr).mp (hb hr hbr)⟩

/-- Coregularity is equivalent to eventual stabilization of every boundary piece. -/
@[stacks 0BDV]
theorem IsCoregular.iff_eventually_boundary_eq (E : CohomologicalSpectralSequence C r₀) :
    IsCoregular E ↔
      ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
        E.boundary (p, q) r hr = E.boundary (p, q) (r + 1) (le_page_succ hr) := by
  constructor
  · intro h p q
    obtain ⟨b, hb⟩ := h p q
    exact ⟨b, fun _ hr hbr => (boundary_eq_succ_iff E p q _ hr).mpr (hb hr hbr)⟩
  · intro h p q
    obtain ⟨b, hb⟩ := h p q
    exact ⟨b, fun _ hr hbr => (boundary_eq_succ_iff E p q _ hr).mp (hb hr hbr)⟩

/-- A cohomological spectral sequence is bounded exactly when it is bounded below and bounded
above. -/
@[stacks 0BDV]
theorem IsBounded.iff_below_and_above
    (E : CohomologicalSpectralSequence C r₀) :
    IsBounded E ↔ IsBoundedBelow E ∧ IsBoundedAbove E := by
  rw [isBoundedBelow_iff_bddAbove, isBoundedAbove_iff_bddBelow]
  simp only [IsBounded, Set.finite_iff_bddBelow_bddAbove]
  constructor
  · intro h
    exact ⟨fun n ↦ (h n).2, fun n ↦ (h n).1⟩
  · rintro ⟨hAbove, hBelow⟩ n
    exact ⟨hBelow n, hAbove n⟩

/-- Vanishing of an initial-page entry propagates to the same entry on every later page. -/
theorem Page.isZero_of_initial (E : CohomologicalSpectralSequence C r₀)
    {pq : ℤ × ℤ} {r : ℤ} (h₀ : IsZero ((E.page r₀).X pq)) (hr : r₀ ≤ r) :
    IsZero ((E.page r).X pq) := by
  induction r, hr using Int.leInduction with
  | base => exact h₀
  | succ r hr ih =>
    exact IsZero.of_iso
      (((E.page r hr).sc pq).isZero_homology_of_isZero_X₂ ih)
      (E.iso r (r + 1) pq rfl hr).symm

/-- A bounded-below cohomological spectral sequence is regular. -/
@[stacks 0BDV]
theorem IsBoundedBelow.isRegular {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBoundedBelow E) : IsRegular E := by
  intro p q
  obtain ⟨b, hb⟩ := hE (p + q + 1)
  refine ⟨b - p, ?_⟩
  intro r hr hbr
  have hzero : IsZero ((E.page r₀).X (p + r, q - r + 1)) := by
    have heq : p + q + 1 - (p + r) = q - r + 1 := by omega
    simpa only [heq] using hb (p := p + r) (by omega)
  exact (Page.isZero_of_initial E hzero hr).eq_of_tgt _ _

/-- A bounded-above cohomological spectral sequence is coregular. -/
@[stacks 0BDV]
theorem IsBoundedAbove.isCoregular {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBoundedAbove E) : IsCoregular E := by
  intro p q
  obtain ⟨b, hb⟩ := hE (p + q - 1)
  refine ⟨p - b, ?_⟩
  intro r hr hbr
  have hzero : IsZero ((E.page r₀).X (p - r, q + r - 1)) := by
    have heq : p + q - 1 - (p - r) = q + r - 1 := by omega
    simpa only [heq] using hb (p := p - r) (by omega)
  exact (Page.isZero_of_initial E hzero hr).eq_of_src _ _

namespace IsBounded

/-- A bounded cohomological spectral sequence is bounded below. -/
@[stacks 0BDV "lower boundedness of a bounded spectral sequence"]
theorem isBoundedBelow {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBounded E) : IsBoundedBelow E := by
  exact (iff_below_and_above E).mp hE |>.1

/-- A bounded cohomological spectral sequence is bounded above. -/
@[stacks 0BDV "upper boundedness of a bounded spectral sequence"]
theorem isBoundedAbove {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBounded E) : IsBoundedAbove E := by
  exact (iff_below_and_above E).mp hE |>.2

/-- A bounded cohomological spectral sequence is regular. -/
@[stacks 0BDV "regularity of a bounded spectral sequence"]
theorem isRegular {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBounded E) : IsRegular E := by
  exact hE.isBoundedBelow.isRegular

/-- A bounded cohomological spectral sequence is coregular. -/
@[stacks 0BDV "coregularity of a bounded spectral sequence"]
theorem isCoregular {E : CohomologicalSpectralSequence C r₀}
    (hE : IsBounded E) : IsCoregular E := by
  exact hE.isBoundedAbove.isCoregular

end IsBounded

section StartsAtZero

/-- A positive page number is a valid page of a cohomological spectral sequence starting at
zero. -/
theorem zero_le_of_one_le {r : ℤ} (hr : 1 ≤ r) : 0 ≤ r := by
  omega

/-- A positive-page sequence with equal consecutive terms is constant on that tail. -/
theorem Page.One.eq_on_tail {α : Type*} (f : ℕ+ → α) (b : ℕ+)
    (h : ∀ r : ℕ+, b ≤ r → f r = f (r + 1)) :
    ∀ r : ℕ+, b ≤ r → f r = f b := by
  intro r
  induction r using PNat.recOn with
  | one =>
      intro hb
      have he : b = 1 := le_antisymm hb one_le
      rw [he]
  | succ r ih =>
      intro hr
      by_cases hb : b ≤ r
      · exact (h r hb).symm.trans (ih hb)
      · have he : b = r + 1 := by
          apply Subtype.ext
          change (b : ℕ) = (r : ℕ) + 1
          change (b : ℕ) ≤ (r : ℕ) + 1 at hr
          change ¬ (b : ℕ) ≤ (r : ℕ) at hb
          omega
        rw [he]

/-- Once both recursive filtrations stabilize, their quotient is the infinity page. -/
theorem Page.One.page_iso_infinity_of_stable
    [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (P : HomologyPageTower C) (b : ℕ+)
    (hc : ∀ r : ℕ+, b ≤ r → P.cycle r = P.cycle (r + 1))
    (hb : ∀ r : ℕ+, b ≤ r → P.boundary r = P.boundary (r + 1)) :
    Nonempty (P.page b ≅ P.infinityPage) := by
  have hZ : P.cycleInfinity = P.cycle b := by
    apply le_antisymm (iInf_le _ b)
    apply le_iInf
    intro r
    by_cases hr : b ≤ r
    · exact (Page.One.eq_on_tail P.cycle b hc r hr).ge
    · exact HomologyPageTower.Cycle.antitone P (le_of_not_ge hr)
  have hB : P.boundaryInfinity = P.boundary b := by
    apply le_antisymm _ (le_iSup _ b)
    apply iSup_le
    intro r
    by_cases hr : b ≤ r
    · exact (Page.One.eq_on_tail P.boundary b hb r hr).le
    · exact HomologyPageTower.Boundary.monotone P (le_of_not_ge hr)
  have hQ : P.pageQuotient b = P.infinityPage := by
    dsimp only [HomologyPageTower.pageQuotient, HomologyPageTower.infinityPage]
    rw [hZ, hB]
  exact ⟨(HomologyPageTower.PageQuotient.pageIso P b).symm ≪≫ eqToIso hQ⟩

/-- A bounded cohomological spectral sequence starting at page zero stabilizes at every fixed
bidegree: beyond any prescribed lower bound, some page object is isomorphic to `E∞`. -/
theorem IsBounded.exists_page_iso_infinity
    [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (E : CohomologicalSpectralSequence C 0) (hbounded : IsBounded E)
    (pq : ℤ × ℤ)
    (lower : ℤ) :
    ∃ (N : ℤ) (hN : 1 ≤ N), lower ≤ N ∧
      Nonempty
        (((E.page N (zero_le_of_one_le hN)).X pq) ≅
          (Page.One.ofZero E).infinityPage pq) := by
  rcases pq with ⟨p, q⟩
  obtain ⟨bc, hc⟩ := hbounded.isRegular p q
  obtain ⟨bb, hb⟩ := hbounded.isCoregular p q
  let b : ℕ+ := ⟨(max lower (max bc bb)).toNat + 1, by omega⟩
  have hbpos : 1 ≤ (b : ℤ) := by
    have hpos := b.pos
    omega
  have hlower : lower ≤ (b : ℤ) := by dsimp [b]; omega
  refine ⟨(b : ℤ), hbpos, hlower, ?_⟩
  let F := Page.One.ofZero E
  apply Page.One.page_iso_infinity_of_stable (F.homologyPageTower (p, q)) b
  · intro r hr
    apply (Page.One.cycle_eq_succ_iff F (p, q) r).mpr
    have hcast : (b : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have hbc : bc ≤ (r : ℤ) := by dsimp [b] at hcast; omega
    have hrzero : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (Nat.zero_le (r : ℕ))
    have hrel : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
        (p, q) (p + (r : ℤ), q - (r : ℤ) + 1) := by
      change (p, q) + ((r : ℤ), 1 - (r : ℤ)) = _
      ext <;> dsimp <;> omega
    change (E.page (r : ℤ) hrzero).dFrom (p, q) = 0
    rw [(E.page (r : ℤ) hrzero).dFrom_eq hrel, hc hrzero hbc, zero_comp]
  · intro r hr
    apply (Page.One.boundary_eq_succ_iff F (p, q) r).mpr
    have hcast : (b : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have hbb : bb ≤ (r : ℤ) := by dsimp [b] at hcast; omega
    have hrzero : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (Nat.zero_le (r : ℕ))
    have hrel : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
        (p - (r : ℤ), q + (r : ℤ) - 1) (p, q) := by
      change (p - (r : ℤ), q + (r : ℤ) - 1) + ((r : ℤ), 1 - (r : ℤ)) = _
      ext <;> dsimp <;> omega
    change (E.page (r : ℤ) hrzero).dTo (p, q) = 0
    rw [(E.page (r : ℤ) hrzero).dTo_eq hrel, hb hrzero hbb, comp_zero]

end StartsAtZero

end CohomologicalSpectralSequence
end CategoryTheory
