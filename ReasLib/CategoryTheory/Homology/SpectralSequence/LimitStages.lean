module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

/-!
# Limit Stages of a Spectral Sequence

@stack 012Q

Ordinary spectral-sequence limit stages are the coordinatewise specialization of the neutral
`HomologyPageTower.LimitStages` API.  This file keeps the `pq`-indexed surface convenient for
spectral-sequence consumers without duplicating the universal-property machinery.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

/-- Proof-free eventual boundary and cycle data for every graded entry of a spectral sequence.
The one-entry owner is `HomologyPageTower.LimitStages.Data`. -/
@[stacks 012Q "eventual boundary and cycle data"]
abbrev LimitStages.Data (E : SpectralSequence C c 1) :=
  ∀ pq : κ, HomologyPageTower.LimitStages.Data (E.homologyPageTower pq)

/-- Complete eventual boundary and cycle data for every graded entry of a spectral sequence.
The one-entry owner is `HomologyPageTower.LimitStages`. -/
@[stacks 012Q "eventual boundary and cycle limit stages"]
abbrev LimitStages (E : SpectralSequence C c 1) :=
  ∀ pq : κ, HomologyPageTower.LimitStages (E.homologyPageTower pq)

namespace LimitStages.Data

variable {E : SpectralSequence C c 1}

/-- The eventual boundary at one grading. -/
@[stacks 012Q "eventual boundary at a spectral-sequence grading"]
abbrev boundary (L : LimitStages.Data E) (pq : κ) : Subobject (E.pageObject pq 1) :=
  (L pq).boundary

/-- The eventual cycle at one grading. -/
@[stacks 012Q "eventual cycle at a spectral-sequence grading"]
abbrev cycle (L : LimitStages.Data E) (pq : κ) : Subobject (E.pageObject pq 1) :=
  (L pq).cycle

/-- The proof-free infinity-page representative selected by data at one grading. -/
@[stacks 012Q "infinity page from explicit limit-stage data"]
noncomputable abbrev infinityPage (L : LimitStages.Data E) (pq : κ) : C :=
  (L pq).infinityPage

namespace InfinityPage

/-- The canonical projection from the selected eventual cycle to the proof-free infinity-page
representative at one grading. -/
@[stacks 012Q "explicit limit-stage infinity-page projection"]
noncomputable abbrev π (L : LimitStages.Data E) (pq : κ) :
    (L.cycle pq : C) ⟶ L.infinityPage pq :=
  HomologyPageTower.LimitStages.Data.InfinityPage.π (L pq)

end InfinityPage

/-- The bigraded infinity-page object selected by explicit limit-stage data. -/
@[stacks 012Q "infinity page from explicit limit stages"]
noncomputable abbrev infinityPageObject (L : LimitStages.Data E) : GradedObject κ C :=
  fun pq ↦ L.infinityPage pq

end LimitStages.Data

namespace LimitStages

variable {E : SpectralSequence C c 1}

/-- A constant boundary tail is already the least upper bound of all positive stages.
No completeness assumption on the subobject lattice is needed. -/
theorem boundary_isLUB_of_stable (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+)
    (h : ∀ s : ℕ+, r ≤ s → E.boundary pq s = E.boundary pq r) :
    IsLUB (Set.range (E.boundary pq)) (E.boundary pq r) := by
  constructor
  · rintro _ ⟨s, rfl⟩
    rcases le_total r s with hrs | hsr
    · exact (h s hrs).le
    · exact Boundary.monotone E pq hsr
  · intro B hB
    exact hB (Set.mem_range_self r)

/-- A constant cycle tail is already the greatest lower bound of all positive stages. -/
theorem cycle_isGLB_of_stable (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+)
    (h : ∀ s : ℕ+, r ≤ s → E.cycle pq s = E.cycle pq r) :
    IsGLB (Set.range (E.cycle pq)) (E.cycle pq r) := by
  constructor
  · rintro _ ⟨s, rfl⟩
    rcases le_total r s with hrs | hsr
    · exact (h s hrs).ge
    · exact Cycle.antitone E pq hsr
  · intro Z hZ
    exact hZ (Set.mem_range_self r)

/-- Limit stages with literal finite-stage data, for a specified common stable page.
The stability hypotheses supply only the extremal laws; no stage or subobject is selected. -/
def of_stable (E : SpectralSequence C c 1) (r : ℕ+)
    (hB : ∀ pq s, r ≤ s → E.boundary pq s = E.boundary pq r)
    (hZ : ∀ pq s, r ≤ s → E.cycle pq s = E.cycle pq r) : LimitStages E :=
  fun pq ↦
    { boundary := E.boundary pq r
      cycle := E.cycle pq r
      boundary_isLUB := boundary_isLUB_of_stable E pq r (hB pq)
      cycle_isGLB := cycle_isGLB_of_stable E pq r (hZ pq) }

/-- Forget the universal-property proofs from complete spectral-sequence limit stages. -/
@[stacks 012Q "proof-free spectral-sequence limit-stage data"]
abbrev toData (L : LimitStages E) : LimitStages.Data E :=
  fun pq ↦ (L pq).toData

/-- The selected eventual boundary at one grading. -/
@[stacks 012Q "spectral-sequence limit boundary"]
abbrev boundary (L : LimitStages E) (pq : κ) : Subobject (E.pageObject pq 1) :=
  (L pq).boundary

/-- The selected eventual cycle at one grading. -/
@[stacks 012Q "spectral-sequence limit cycle"]
abbrev cycle (L : LimitStages E) (pq : κ) : Subobject (E.pageObject pq 1) :=
  (L pq).cycle

/-- Every finite boundary stage is contained in the selected eventual boundary. -/
@[stacks 012Q "finite boundary stage into spectral-sequence limit stage"]
theorem boundary_stage_le (L : LimitStages E) (pq : κ) (r : ℕ+) :
    E.boundary pq r ≤ L.boundary pq := by
  exact HomologyPageTower.LimitStages.boundary_stage_le (L pq) r

/-- The selected eventual boundary is below every common upper bound of finite boundary stages. -/
@[stacks 012Q "least spectral-sequence boundary limit stage"]
theorem boundary_least (L : LimitStages E) (pq : κ) (B : Subobject (E.pageObject pq 1))
    (hB : ∀ r : ℕ+, E.boundary pq r ≤ B) :
    L.boundary pq ≤ B := by
  exact HomologyPageTower.LimitStages.boundary_least (L pq) B hB

/-- The selected eventual cycle is contained in every finite cycle stage. -/
@[stacks 012Q "spectral-sequence limit cycle into a finite cycle stage"]
theorem cycle_le_stage (L : LimitStages E) (pq : κ) (r : ℕ+) :
    L.cycle pq ≤ E.cycle pq r := by
  exact HomologyPageTower.LimitStages.cycle_le_stage (L pq) r

/-- Every common lower bound of finite cycle stages is below the selected eventual cycle. -/
@[stacks 012Q "greatest spectral-sequence cycle limit stage"]
theorem cycle_greatest (L : LimitStages E) (pq : κ) (Z : Subobject (E.pageObject pq 1))
    (hZ : ∀ r : ℕ+, Z ≤ E.cycle pq r) :
    Z ≤ L.cycle pq := by
  exact HomologyPageTower.LimitStages.cycle_greatest (L pq) Z hZ

/-- The selected eventual boundary is contained in the selected eventual cycle. -/
@[stacks 012Q "spectral-sequence limit boundary contained in cycle"]
theorem boundary_le_cycle (L : LimitStages E) (pq : κ) :
    L.boundary pq ≤ L.cycle pq := by
  exact HomologyPageTower.LimitStages.boundary_le_cycle (L pq)

/-- Eventual boundaries are independent of the complete limit-stage package. -/
@[stacks 012Q "uniqueness of eventual boundaries"]
theorem boundary_eq (L L' : LimitStages E) (pq : κ) :
    L.boundary pq = L'.boundary pq := by
  exact HomologyPageTower.LimitStages.boundary_eq (L pq) (L' pq)

/-- Eventual cycles are independent of the complete limit-stage package. -/
@[stacks 012Q "uniqueness of eventual cycles"]
theorem cycle_eq (L L' : LimitStages E) (pq : κ) :
    L.cycle pq = L'.cycle pq := by
  exact HomologyPageTower.LimitStages.cycle_eq (L pq) (L' pq)

/-- Complete spectral-sequence limit-stage packages are unique. -/
@[stacks 012Q "uniqueness of complete limit stages"]
theorem eq (L L' : LimitStages E) : L = L' := by
  funext pq
  exact HomologyPageTower.LimitStages.eq (L pq) (L' pq)

/-- The proof-free infinity-page representative selected by complete limit-stage data. -/
@[stacks 012Q "infinity page from complete limit stages"]
noncomputable abbrev infinityPage (L : LimitStages E) (pq : κ) : C :=
  L.toData.infinityPage pq

/-- The bigraded proof-free infinity page selected by complete limit-stage data. -/
@[stacks 012Q "bigraded infinity page from complete limit stages"]
noncomputable abbrev infinityPageObject (L : LimitStages E) : GradedObject κ C :=
  L.toData.infinityPageObject

namespace InfinityPage

/-- The canonical projection from a complete limit stage to its infinity-page representative. -/
@[stacks 012Q "limit-stage infinity-page projection"]
noncomputable abbrev π (L : LimitStages E) (pq : κ) :
    (L.cycle pq : C) ⟶ L.infinityPage pq :=
  LimitStages.Data.InfinityPage.π L.toData pq

end InfinityPage

/-- The proof-free infinity-page representative is isomorphic to the textbook quotient
`Z∞ / B∞` once the derived boundary containment is used. -/
@[stacks 012Q "infinity-page quotient comparison"]
theorem infinityPage_isIsomorphic (L : LimitStages E) (pq : κ) :
    IsIsomorphic (L.infinityPage pq)
      (cokernel (Subobject.ofLE (L.boundary pq) (L.cycle pq) (L.boundary_le_cycle pq))) := by
  exact HomologyPageTower.LimitStages.infinityPage_isIsomorphic (L pq)

/-- The specified comparison from the canonical intersection quotient to the textbook quotient.
This is the cokernel map induced by the equality `B ⊓ Z = B`; its hom is therefore fixed by the
selected cycle and boundary representatives. -/
noncomputable def infinityPageIso (L : LimitStages E) (pq : κ) :
    L.infinityPage pq ≅
      cokernel (Subobject.ofLE (L.boundary pq) (L.cycle pq) (L.boundary_le_cycle pq)) := by
  exact cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (inf_eq_left.mpr (L.boundary_le_cycle pq)))
    (Iso.refl _) (by
      apply (cancel_mono (L.cycle pq).arrow).1
      simp [Subobject.isoOfEq])

set_option backward.isDefEq.respectTransparency false in
/-- The auxiliary textbook-quotient comparison preserves the cycle projection. -/
@[reassoc]
theorem infinityPageIso_π (L : LimitStages E) (pq : κ) :
    InfinityPage.π L pq ≫ (infinityPageIso L pq).hom =
      cokernel.π (Subobject.ofLE (L.boundary pq) (L.cycle pq) (L.boundary_le_cycle pq)) := by
  change cokernel.π (Subobject.ofLE (L.boundary pq ⊓ L.cycle pq) (L.cycle pq)
      _root_.inf_le_right) ≫ (infinityPageIso L pq).hom = _
  simp only [infinityPageIso, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc,
    Iso.refl_hom, Category.id_comp]

/-- A constant tail of finite boundaries equals the specified least upper bound. -/
theorem boundary_eq_of_stable (L : LimitStages E) (pq : κ) (r : ℕ+)
    (h : ∀ s : ℕ+, r ≤ s → E.boundary pq s = E.boundary pq r) :
    L.boundary pq = E.boundary pq r := by
  apply le_antisymm
  · apply L.boundary_least
    intro s
    rcases le_total r s with hrs | hsr
    · exact (h s hrs).le
    · exact Boundary.monotone E pq hsr
  · exact L.boundary_stage_le pq r

/-- A constant tail of finite cycles equals the specified greatest lower bound. -/
theorem cycle_eq_of_stable (L : LimitStages E) (pq : κ) (r : ℕ+)
    (h : ∀ s : ℕ+, r ≤ s → E.cycle pq s = E.cycle pq r) :
    L.cycle pq = E.cycle pq r := by
  apply le_antisymm (L.cycle_le_stage pq r)
  apply L.cycle_greatest
  intro s
  rcases le_total r s with hrs | hsr
  · exact (h s hrs).ge
  · exact Cycle.antitone E pq hsr

/-- Transport of the finite quotient along the specified equalities of representatives.
Both arrows are cokernel maps of the subobject isomorphisms induced by those equalities. -/
noncomputable def stableQuotientIso (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : L.boundary pq = E.boundary pq r) (hZ : L.cycle pq = E.cycle pq r) :
    (E.homologyPageTower pq).pageQuotient r ≅ L.infinityPage pq :=
  cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (congrArg₂ (fun B Z : Subobject (E.pageObject pq 1) ↦ B ⊓ Z)
      hB.symm hZ.symm))
    (Subobject.isoOfEq _ _ hZ.symm) (by
      apply (cancel_mono (L.cycle pq).arrow).1
      simp [Subobject.isoOfEq])

@[reassoc]
theorem π_stableQuotientIso (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : L.boundary pq = E.boundary pq r) (hZ : L.cycle pq = E.cycle pq r) :
    (E.homologyPageTower pq).pageQuotientπ r ≫ (stableQuotientIso L pq r hB hZ).hom =
      (Subobject.isoOfEq _ _ hZ.symm).hom ≫ InfinityPage.π L pq := by
  exact cokernel.π_desc _ _ _

/-- The fixed comparison from a specified stable page to the actual infinity page.
The inverse of the recursive page presentation is justified by its proved cokernel universal
property, rather than an existential isomorphism assertion. -/
noncomputable def stablePageIso (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : L.boundary pq = E.boundary pq r) (hZ : L.cycle pq = E.cycle pq r) :
    E.pageObject pq r ≅ L.infinityPage pq :=
  (HomologyPageTower.PageQuotient.pageIso (E.homologyPageTower pq) r).symm ≪≫
    stableQuotientIso L pq r hB hZ

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends the specified finite cycle class to its same eventual cycle class. -/
@[reassoc]
theorem cycleToPage_stablePageIso (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : L.boundary pq = E.boundary pq r) (hZ : L.cycle pq = E.cycle pq r) :
    E.cycleToPage pq r ≫ (stablePageIso L pq r hB hZ).hom =
      (Subobject.isoOfEq _ _ hZ.symm).hom ≫ InfinityPage.π L pq := by
  dsimp only [SpectralSequence.cycleToPage]
  rw [← HomologyPageTower.PageQuotient.π_pageIso (E.homologyPageTower pq) r]
  simp only [stablePageIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, π_stableQuotientIso]

/-- The projection formula determines the stable-page comparison uniquely. -/
theorem stablePageIso_hom_ext (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : L.boundary pq = E.boundary pq r) (hZ : L.cycle pq = E.cycle pq r)
    {f : E.pageObject pq r ⟶ L.infinityPage pq}
    (hf : E.cycleToPage pq r ≫ f =
      (Subobject.isoOfEq _ _ hZ.symm).hom ≫ InfinityPage.π L pq) :
    f = (stablePageIso L pq r hB hZ).hom := by
  apply (cancel_epi (E.cycleToPage pq r)).1
  exact hf.trans (cycleToPage_stablePageIso L pq r hB hZ).symm

/-- No page index is selected: a supplied stable tail determines its comparison. -/
noncomputable def stablePageIsoOfTail (L : LimitStages E) (pq : κ) (r : ℕ+)
    (hB : ∀ s : ℕ+, r ≤ s → E.boundary pq s = E.boundary pq r)
    (hZ : ∀ s : ℕ+, r ≤ s → E.cycle pq s = E.cycle pq r) :
    E.pageObject pq r ≅ L.infinityPage pq :=
  stablePageIso L pq r (L.boundary_eq_of_stable pq r hB) (L.cycle_eq_of_stable pq r hZ)

/-- The actual infinity-page map induced by a spectral-sequence morphism. -/
noncomputable def map {E' : SpectralSequence C c 1} (f : E ⟶ E')
    (L : LimitStages E) (M : LimitStages E') (pq : κ) :
    L.infinityPage pq ⟶ M.infinityPage pq :=
  HomologyPageTower.LimitStages.map (HomologyTower.map f pq) (L pq) (M pq)

/-- The induced infinity-page map preserves the specified cycle classes. -/
@[reassoc]
theorem π_map {E' : SpectralSequence C c 1} (f : E ⟶ E')
    (L : LimitStages E) (M : LimitStages E') (pq : κ) :
    InfinityPage.π L pq ≫ map f L M pq =
      HomologyPageTower.LimitStages.cycleMap (HomologyTower.map f pq) (L pq) (M pq) ≫
        InfinityPage.π M pq :=
  HomologyPageTower.LimitStages.π_map (HomologyTower.map f pq) (L pq) (M pq)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the same stable-page comparison at both endpoints. -/
theorem stablePageIso_naturality {E' : SpectralSequence C c 1} (f : E ⟶ E')
    (L : LimitStages E) (M : LimitStages E') (pq : κ) (r : ℕ+)
    (hBL : L.boundary pq = E.boundary pq r) (hZL : L.cycle pq = E.cycle pq r)
    (hBM : M.boundary pq = E'.boundary pq r) (hZM : M.cycle pq = E'.cycle pq r) :
    (stablePageIso L pq r hBL hZL).hom ≫ map f L M pq =
      (f.positivePage r).f pq ≫ (stablePageIso M pq r hBM hZM).hom := by
  apply (cancel_epi (E.cycleToPage pq r)).1
  simp only [← Category.assoc]
  rw [cycleToPage_stablePageIso, Category.assoc, π_map]
  rw [← Cycle.toPage_naturality, Category.assoc, cycleToPage_stablePageIso]
  suffices (Subobject.isoOfEq _ _ hZL.symm).hom ≫
      HomologyPageTower.LimitStages.cycleMap (HomologyTower.map f pq) (L pq) (M pq) =
      Cycle.map f pq r ≫ (Subobject.isoOfEq _ _ hZM.symm).hom by
    simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ InfinityPage.π M pq) this
  apply (cancel_mono (M.cycle pq).arrow).1
  simp [Category.assoc, Subobject.isoOfEq, Cycle.map_arrow]

set_option backward.isDefEq.respectTransparency false in
/-- The transition between two pages with the same cycle and boundary representatives is
induced by their subobject equalities and the original recursive page presentations. -/
noncomputable def stablePageTransition (E : SpectralSequence C c 1) (pq : κ) (r s : ℕ+)
    (hB : E.boundary pq r = E.boundary pq s) (hZ : E.cycle pq r = E.cycle pq s) :
    E.pageObject pq r ≅ E.pageObject pq s :=
  (HomologyPageTower.PageQuotient.pageIso (E.homologyPageTower pq) r).symm ≪≫
    cokernel.mapIso _ _
      (Subobject.isoOfEq _ _ (congrArg₂ (fun B Z : Subobject (E.pageObject pq 1) ↦ B ⊓ Z)
        hB hZ))
      (Subobject.isoOfEq _ _ hZ) (by
        apply (cancel_mono (E.cycle pq s).arrow).1
        simp [Subobject.isoOfEq, SpectralSequence.cycle,
          SpectralSequence.boundary]) ≪≫
    HomologyPageTower.PageQuotient.pageIso (E.homologyPageTower pq) s

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cycleToPage_stablePageTransition (E : SpectralSequence C c 1) (pq : κ) (r s : ℕ+)
    (hB : E.boundary pq r = E.boundary pq s) (hZ : E.cycle pq r = E.cycle pq s) :
    E.cycleToPage pq r ≫ (stablePageTransition E pq r s hB hZ).hom =
      (Subobject.isoOfEq _ _ hZ).hom ≫ E.cycleToPage pq s := by
  dsimp only [SpectralSequence.cycleToPage]
  rw [← HomologyPageTower.PageQuotient.π_pageIso (E.homologyPageTower pq) r]
  simp only [stablePageTransition, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  simp only [HomologyPageTower.pageQuotientπ, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc_assoc]
  simpa only [Category.assoc, HomologyPageTower.pageQuotientπ] using
    congrArg (fun t ↦ (Subobject.isoOfEq _ _ hZ).hom ≫ t)
      (HomologyPageTower.PageQuotient.π_pageIso (E.homologyPageTower pq) s)

@[simp]
theorem stablePageTransition_refl (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) :
    (stablePageTransition E pq r r rfl rfl).hom = 𝟙 _ := by
  apply (cancel_epi (E.cycleToPage pq r)).1
  rw [cycleToPage_stablePageTransition]
  simp [Subobject.isoOfEq]

/-- The representative transports agree for three stable stages, independently of the
intermediate page. -/
theorem stablePageTransition_trans (E : SpectralSequence C c 1) (pq : κ) (r s t : ℕ+)
    (hBrs : E.boundary pq r = E.boundary pq s) (hZrs : E.cycle pq r = E.cycle pq s)
    (hBst : E.boundary pq s = E.boundary pq t) (hZst : E.cycle pq s = E.cycle pq t) :
    (stablePageTransition E pq r s hBrs hZrs).hom ≫
        (stablePageTransition E pq s t hBst hZst).hom =
      (stablePageTransition E pq r t (hBrs.trans hBst) (hZrs.trans hZst)).hom := by
  apply (cancel_epi (E.cycleToPage pq r)).1
  rw [← Category.assoc, cycleToPage_stablePageTransition, Category.assoc,
    cycleToPage_stablePageTransition, cycleToPage_stablePageTransition]
  suffices (Subobject.isoOfEq _ _ hZrs).hom ≫ (Subobject.isoOfEq _ _ hZst).hom =
      (Subobject.isoOfEq _ _ (hZrs.trans hZst)).hom by
    simpa only [Category.assoc] using congrArg (fun a ↦ a ≫ E.cycleToPage pq t) this
  apply (cancel_mono (E.cycle pq t).arrow).1
  simp [Subobject.isoOfEq]

/-- Changing the specified stable page commutes with its comparison to the infinity page. -/
theorem stablePageTransition_comp (L : LimitStages E) (pq : κ) (r s : ℕ+)
    (hBr : L.boundary pq = E.boundary pq r) (hZr : L.cycle pq = E.cycle pq r)
    (hBs : L.boundary pq = E.boundary pq s) (hZs : L.cycle pq = E.cycle pq s) :
    (stablePageTransition E pq r s (hBr.symm.trans hBs) (hZr.symm.trans hZs)).hom ≫
        (stablePageIso L pq s hBs hZs).hom = (stablePageIso L pq r hBr hZr).hom := by
  apply (cancel_epi (E.cycleToPage pq r)).1
  rw [← Category.assoc, cycleToPage_stablePageTransition, Category.assoc,
    cycleToPage_stablePageIso, cycleToPage_stablePageIso]
  suffices (Subobject.isoOfEq _ _ (hZr.symm.trans hZs)).hom ≫
      (Subobject.isoOfEq _ _ hZs.symm).hom = (Subobject.isoOfEq _ _ hZr.symm).hom by
    simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ InfinityPage.π L pq) this
  apply (cancel_mono (L.cycle pq).arrow).1
  simp [Subobject.isoOfEq]

end LimitStages

section Canonical

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The canonical complete subobject lattice gives coordinatewise spectral-sequence limit stages. -/
@[stacks 012Q "canonical limit stages"]
noncomputable def canonicalLimitStages (E : SpectralSequence C c 1) : LimitStages E :=
  fun pq ↦ HomologyPageTower.LimitStages.canonical (E.homologyPageTower pq)

/-- The boundary component of canonical spectral-sequence limit stages is the existing
supremum-defined eventual boundary. -/
@[simp, stacks 012Q "canonical spectral-sequence limit boundary"]
theorem canonicalLimitStages_boundary (E : SpectralSequence C c 1) (pq : κ) :
    (canonicalLimitStages E).boundary pq = E.boundaryInfinity pq := by
  rfl

/-- The cycle component of canonical spectral-sequence limit stages is the existing
infimum-defined eventual cycle. -/
@[simp, stacks 012Q "canonical spectral-sequence limit cycle"]
theorem canonicalLimitStages_cycle (E : SpectralSequence C c 1) (pq : κ) :
    (canonicalLimitStages E).cycle pq = E.cycleInfinity pq := by
  rfl

/-- The infinity-page entry from canonical spectral-sequence limit stages is the existing
canonical infinity-page entry. -/
@[simp, stacks 012Q "canonical spectral-sequence infinity page"]
theorem canonicalLimitStages_infinityPage (E : SpectralSequence C c 1) (pq : κ) :
    (canonicalLimitStages E).infinityPage pq = E.infinityPage pq := by
  rfl

end Canonical

end SpectralSequence
end CategoryTheory
