module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Data.PNat.Order
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.ShortComplex.Cycles
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

/-!
# Homology Page Towers and Their Quotient Presentations

A `HomologyPageTower` records page objects in an abelian category, the cycle and boundary
subobjects on each page, and the canonical quotient comparison with the next page.  The module
constructs once and for all the induced cycle and boundary filtrations inside the first page.
The core definitions are kept here so that quotient, morphism, and limit modules have acyclic
dependencies; `PageTower` reexports all three layers. This owner applies equally to graded entries of ordinary spectral sequences and to ungraded
spectral sequences whose differential is shifted by an autoequivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A tower in which every next page is the quotient of the current page cycles by its
boundaries.  The comparison map is retained explicitly, since it is the map used by recursive
cycle and boundary constructions. -/
@[stacks 011O, stacks 0AMI]
structure HomologyPageTower where
  /-- The object on positive page `r`. -/
  page (r : ℕ+) : C
  /-- The cycle subobject on page `r`. -/
  pageCycle (r : ℕ+) : Subobject (page r)
  /-- The boundary subobject on page `r`. -/
  pageBoundary (r : ℕ+) : Subobject (page r)
  /-- Page boundaries are contained in page cycles. -/
  pageBoundary_le_pageCycle (r : ℕ+) : pageBoundary r ≤ pageCycle r
  /-- The canonical map from page cycles to the next page. -/
  toNext (r : ℕ+) : (pageCycle r : C) ⟶ page (r + 1)
  /-- The page-boundary inclusion is killed by the map to the next page. -/
  pageBoundary_toNext_zero (r : ℕ+) :
    Subobject.ofLE (pageBoundary r) (pageCycle r) (pageBoundary_le_pageCycle r) ≫
      toNext r = 0
  /-- The map induced from the page quotient to the next page is an isomorphism. -/
  isIso_descToNext (r : ℕ+) :
    IsIso
      (cokernel.desc
        (Subobject.ofLE (pageBoundary r) (pageCycle r) (pageBoundary_le_pageCycle r))
        (toNext r) (pageBoundary_toNext_zero r))

namespace HomologyPageTower

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ## Homology on one page -/

/-- The homology of page `r`, namely its cycles modulo its boundaries. -/
@[stacks 011O, stacks 0AMI "page homology"]
noncomputable def pageHomology (P : HomologyPageTower C) (r : ℕ+) : C :=
  cokernel
    (Subobject.ofLE (P.pageBoundary r) (P.pageCycle r)
      (P.pageBoundary_le_pageCycle r))

/-- The projection from page cycles to page homology. -/
@[stacks 011O, stacks 0AMI "page homology projection"]
noncomputable abbrev pageHomologyπ (P : HomologyPageTower C) (r : ℕ+) :
    (P.pageCycle r : C) ⟶ P.pageHomology r :=
  cokernel.π
    (Subobject.ofLE (P.pageBoundary r) (P.pageCycle r)
      (P.pageBoundary_le_pageCycle r))

namespace PageHomology

/-- The canonical comparison from the homology quotient on page `r` to page `r + 1`. -/
@[stacks 011O, stacks 0AMI "page homology comparison"]
noncomputable def toNext (P : HomologyPageTower C) (r : ℕ+) :
    P.pageHomology r ⟶ P.page (r + 1) :=
  cokernel.desc _ (P.toNext r) (P.pageBoundary_toNext_zero r)

/-- The local homology quotient is canonically isomorphic to the next page. -/
instance toNext_isIso (P : HomologyPageTower C) (r : ℕ+) :
    IsIso (toNext P r) :=
  P.isIso_descToNext r

/-- The projection to local homology followed by the next-page comparison is `toNext`. -/
@[reassoc (attr := simp)]
theorem π_toNext (P : HomologyPageTower C) (r : ℕ+) :
    P.pageHomologyπ r ≫ toNext P r = P.toNext r := by
  exact cokernel.π_desc _ _ _

end PageHomology

/-! ## Recursive cycle and boundary stages -/

/-- The positive page index `n + 1` corresponding to a zero-based recursive stage. -/
abbrev pageIndex (n : ℕ) : ℕ+ :=
  Nat.succPNat n

/-- A recursive cycle stage inside the first page, together with its canonical map to the
corresponding page object. -/
@[stacks 011O, stacks 0AMI "recursive cycle stage"]
structure CycleStage (P : HomologyPageTower C) (n : ℕ) where
  /-- The cycle subobject `Z_{n+1} ≤ P.page 1`. -/
  cycle : Subobject (P.page 1)
  /-- The canonical epimorphism `Z_{n+1} ⟶ P.page (n+1)`. -/
  toPage : (cycle : C) ⟶ P.page (pageIndex n)

namespace CycleStage

/-- Pull the current page cycles back to a recursive cycle stage. -/
def pulledCycles {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    Subobject (stage.cycle : C) :=
  (Subobject.pullback stage.toPage).obj (P.pageCycle (pageIndex n))

/-- Regard the pulled-back cycles as a subobject of the ambient first page, using the canonical
composite-arrow representative. -/
def nextCycle {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    Subobject (P.page 1) :=
  Subobject.mk (stage.pulledCycles.arrow ≫ stage.cycle.arrow)

/-- The canonical composite-arrow representative agrees with mapping the pulled-back cycles
along the current cycle inclusion. -/
theorem nextCycle_eq_map {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    stage.nextCycle = (Subobject.map stage.cycle.arrow).obj stage.pulledCycles := by
  simpa only [nextCycle, Subobject.map_mk] using
    congrArg (Subobject.map stage.cycle.arrow).obj (Subobject.mk_arrow stage.pulledCycles)

/-- The canonical map from the next recursive cycle stage to the next page object. -/
noncomputable def nextToPage {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    (stage.nextCycle : C) ⟶ P.page (pageIndex (n + 1)) :=
  (Subobject.underlyingIso (stage.pulledCycles.arrow ≫ stage.cycle.arrow)).hom ≫
    Subobject.pullbackπ stage.toPage (P.pageCycle (pageIndex n)) ≫
      P.toNext (pageIndex n)

/-- Advance a recursive cycle stage by one page. -/
noncomputable def next {P : HomologyPageTower C} {n : ℕ}
    (stage : CycleStage P n) : CycleStage P (n + 1) where
  cycle := stage.nextCycle
  toPage := stage.nextToPage

/-- Pull the current page boundaries back to a recursive cycle stage. -/
def pulledBoundaries {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    Subobject (stage.cycle : C) :=
  (Subobject.pullback stage.toPage).obj (P.pageBoundary (pageIndex n))

/-- Map the pulled-back boundaries into the ambient first page. -/
def nextBoundary {P : HomologyPageTower C} {n : ℕ} (stage : CycleStage P n) :
    Subobject (P.page 1) :=
  (Subobject.map stage.cycle.arrow).obj stage.pulledBoundaries

end CycleStage

/-- The recursively constructed cycle stages inside the first page. -/
@[stacks 011O, stacks 0AMI "recursive cycle-stage construction"]
noncomputable def cycleStage (P : HomologyPageTower C) : (n : ℕ) → CycleStage P n
  | 0 =>
      { cycle := ⊤
        toPage := (⊤ : Subobject (P.page 1)).arrow }
  | n + 1 => (P.cycleStage n).next

/-- The zero-based recursive boundary stages inside the first page. -/
@[stacks 011O, stacks 0AMI "recursive boundary-stage construction"]
noncomputable def boundaryStage (P : HomologyPageTower C) : ℕ → Subobject (P.page 1)
  | 0 => ⊥
  | n + 1 => (P.cycleStage n).nextBoundary

/-- The cycle subobject `Z_r` inside the first page of a homology page tower. -/
@[stacks 011O, stacks 0AMI]
abbrev cycle (P : HomologyPageTower C) (r : ℕ+) : Subobject (P.page 1) :=
  (P.cycleStage r.natPred).cycle

/-- The boundary subobject `B_r` inside the first page of a homology page tower. -/
@[stacks 011O, stacks 0AMI]
abbrev boundary (P : HomologyPageTower C) (r : ℕ+) : Subobject (P.page 1) :=
  P.boundaryStage r.natPred

/-- The first cycle subobject is the top subobject. -/
theorem cycle_one (P : HomologyPageTower C) : P.cycle 1 = ⊤ := by
  rfl

/-- The first boundary subobject is the bottom subobject. -/
theorem boundary_one (P : HomologyPageTower C) : P.boundary 1 = ⊥ := by
  rfl

/-- Every recursive boundary stage is contained in the corresponding cycle stage. -/
theorem boundary_le_cycle (P : HomologyPageTower C) (r : ℕ+) :
    P.boundary r ≤ P.cycle r := by
  change P.boundaryStage r.natPred ≤ (P.cycleStage r.natPred).cycle
  cases h : r.natPred with
  | zero => exact bot_le
  | succ n =>
      change (P.cycleStage n).nextBoundary ≤ (P.cycleStage n).nextCycle
      rw [CycleStage.nextCycle_eq_map]
      exact (Subobject.map _).monotone
        ((Subobject.pullback _).monotone (P.pageBoundary_le_pageCycle _))

/-! ## Pullback to a homology presentation -/

/-- The zero-based cycle filtration on a short-complex presentation of the first page of a
homology page tower. -/
@[stacks 0AMK, stacks 011Z "predecessor cycle filtration"]
noncomputable def preimageCycle (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) : ℕ → Subobject S.X₂
  | 0 => ⊤
  | n + 1 => ShortComplex.Cycles.preimageOfIso S e (P.cycle (pageIndex n))

/-- The zero-based boundary filtration on a short-complex presentation of the first page of a
homology page tower. -/
@[stacks 0AMK, stacks 011Z "predecessor boundary filtration"]
noncomputable def preimageBoundary (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) : ℕ → Subobject S.X₂
  | 0 => ⊥
  | n + 1 => ShortComplex.Cycles.preimageOfIso S e (P.boundary (pageIndex n))

/-- The initial pulled-back cycle stage is the whole middle object. -/
@[simp]
theorem preimageCycle_zero (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) :
    P.preimageCycle S e 0 = ⊤ := by
  rfl

/-- A positive pulled-back cycle stage is the preimage of the corresponding recursive cycle
stage on the first page. -/
@[simp]
theorem preimageCycle_succ (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) (n : ℕ) :
    P.preimageCycle S e (n + 1) =
      ShortComplex.Cycles.preimageOfIso S e (P.cycle (pageIndex n)) := by
  rfl

/-- The initial pulled-back boundary stage is zero. -/
@[simp]
theorem preimageBoundary_zero (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) :
    P.preimageBoundary S e 0 = ⊥ := by
  rfl

/-- A positive pulled-back boundary stage is the preimage of the corresponding recursive
boundary stage on the first page. -/
@[simp]
theorem preimageBoundary_succ (P : HomologyPageTower C) (S : ShortComplex C) [S.HasHomology]
    (e : P.page 1 ≅ S.homology) (n : ℕ) :
    P.preimageBoundary S e (n + 1) =
      ShortComplex.Cycles.preimageOfIso S e (P.boundary (pageIndex n)) := by
  rfl

/-- The canonical map from `Z_r` to page `r`. -/
@[stacks 011O, stacks 0AMI "recursive cycle-to-page map"]
noncomputable def cycleToPage (P : HomologyPageTower C) (r : ℕ+) :
    (P.cycle r : C) ⟶ P.page r :=
  (P.cycleStage r.natPred).toPage ≫
    (eqToIso (congrArg P.page (PNat.succPNat_natPred r))).hom

namespace Cycle

/-- The canonical map to page `r` from any subobject identified with the recursive cycle stage.
The identifying equality is explicit because it changes the source object of the morphism. -/
@[stacks 011O, stacks 0AMI "cycle-to-page map from an equal presentation"]
noncomputable def toPageOf (P : HomologyPageTower C) (r : ℕ+)
    {Z : Subobject (P.page 1)} (hZ : P.cycle r = Z) :
    (Z : C) ⟶ P.page r :=
  (Subobject.isoOfEq _ _ hZ.symm).hom ≫ P.cycleToPage r

/-- The map from an equal presentation of a recursive cycle stage is independent of the equality
witness. -/
@[stacks 011O, stacks 0AMI "cycle-to-page proof irrelevance"]
theorem toPageOf_proof_irrel (P : HomologyPageTower C) (r : ℕ+)
    {Z : Subobject (P.page 1)} (hZ hZ' : P.cycle r = Z) :
    toPageOf P r hZ = toPageOf P r hZ' := by
  rfl

/-- A map from a presentation `Z` of the recursive cycle stage to page `r` is canonical when it
is the map `toPageOf` for some explicit identification `P.cycle r = Z`. -/
@[stacks 011O, stacks 0AMI "cycle-to-page map specification"]
def IsToPageOf (P : HomologyPageTower C) (r : ℕ+) (Z : Subobject (P.page 1))
    (q : (Z : C) ⟶ P.page r) : Prop :=
  ∃ hZ : P.cycle r = Z, q = toPageOf P r hZ

/-- The canonical map from an explicitly identified cycle presentation satisfies
`IsToPageOf`. -/
@[stacks 011O, stacks 0AMI "canonical cycle-to-page map specification"]
theorem toPageOf_isToPageOf (P : HomologyPageTower C) (r : ℕ+)
    {Z : Subobject (P.page 1)} (hZ : P.cycle r = Z) :
    IsToPageOf P r Z (toPageOf P r hZ) := by
  exact ⟨hZ, rfl⟩

namespace IsToPageOf

/-- Two maps satisfying the canonical cycle-to-page specification are equal. -/
@[stacks 011O, stacks 0AMI "cycle-to-page map uniqueness"]
theorem unique {P : HomologyPageTower C} {r : ℕ+} {Z : Subobject (P.page 1)}
    {q q' : (Z : C) ⟶ P.page r}
    (hq : IsToPageOf P r Z q) (hq' : IsToPageOf P r Z q') :
    q = q' := by
  obtain ⟨hZ, rfl⟩ := hq
  obtain ⟨hZ', rfl⟩ := hq'
  rfl

end IsToPageOf

/-- The cycle-to-page map from the recursive cycle stage itself is the canonical cycle-to-page
map. -/
@[simp, stacks 011O, stacks 0AMI "cycle-to-page self presentation"]
theorem toPageOf_self (P : HomologyPageTower C) (r : ℕ+) :
    toPageOf P r rfl = P.cycleToPage r := by
  simp [toPageOf, Subobject.isoOfEq]

/-- On the first page, `cycleToPage` is the cycle inclusion. -/
theorem toPage_one (P : HomologyPageTower C) :
    P.cycleToPage 1 = (P.cycle 1).arrow := by
  change (⊤ : Subobject (P.page 1)).arrow ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The successor cycle is the pullback of the current page cycles, mapped into page one. -/
theorem succ_eq_pullback (P : HomologyPageTower C) (r : ℕ+) :
    P.cycle (r + 1) =
      (Subobject.map (P.cycle r).arrow).obj
        ((Subobject.pullback (P.cycleToPage r)).obj (P.pageCycle r)) := by
  obtain ⟨n, rfl⟩ := Equiv.pnatEquivNat.symm.surjective r
  change P.cycle (pageIndex (n + 1)) =
    (Subobject.map (P.cycle (pageIndex n)).arrow).obj
      ((Subobject.pullback (P.cycleToPage (pageIndex n))).obj (P.pageCycle (pageIndex n)))
  simpa only [cycle, cycleToPage, pageIndex, Nat.natPred_succPNat,
    eqToIso_refl, Iso.refl_hom, Category.comp_id, cycleStage, CycleStage.next,
    CycleStage.pulledCycles] using (P.cycleStage n).nextCycle_eq_map

/-- The canonical map from `Z_r` to page `r` is an epimorphism. -/
instance toPage_epi (P : HomologyPageTower C) (r : ℕ+) :
    Epi (P.cycleToPage r) := by
  have h (n : ℕ) : Epi (P.cycleStage n).toPage := by
    induction n with
    | zero =>
        change Epi (⊤ : Subobject (P.page 1)).arrow
        infer_instance
    | succ n ih =>
        haveI := ih
        haveI : Epi (P.toNext (pageIndex n)) := by
          haveI : Epi (P.pageHomologyπ (pageIndex n)) :=
            inferInstanceAs (Epi (cokernel.π _))
          haveI := PageHomology.toNext_isIso P (pageIndex n)
          rw [← PageHomology.π_toNext P (pageIndex n)]
          infer_instance
        haveI : Epi (Subobject.pullbackπ (P.cycleStage n).toPage
            (P.pageCycle (pageIndex n))) :=
          Abelian.epi_fst_of_isLimit _ _ (Subobject.isPullback _ _).isLimit
        change Epi (P.cycleStage n).nextToPage
        dsimp only [CycleStage.nextToPage]
        exact epi_comp' (inferInstanceAs (Epi (Subobject.underlyingIso _).hom))
          (epi_comp' ‹Epi (Subobject.pullbackπ (P.cycleStage n).toPage
            (P.pageCycle (pageIndex n)))› ‹Epi (P.toNext (pageIndex n))›)
  haveI := h r.natPred
  dsimp only [cycleToPage]
  infer_instance

end Cycle

/-! The kernel characterization below follows directly from the local quotient and the
recursive pullback construction. -/

omit [Abelian C] in
private theorem mapFactors {X Y A : C} (i : X ⟶ Y) [Mono i]
    (S : Subobject X) (f : A ⟶ X) :
    ((Subobject.map i).obj S).Factors (f ≫ i) ↔ S.Factors f := by
  have hm : (Subobject.map i).obj S = Subobject.mk (S.arrow ≫ i) := by
    calc
      _ = (Subobject.map i).obj (Subobject.mk S.arrow) :=
        congrArg (Subobject.map i).obj (Subobject.mk_arrow S).symm
      _ = _ := Subobject.map_mk _ _
  rw [hm, Subobject.mk_factors_iff, Subobject.factors_iff S f]
  change (∃ g : A ⟶ (S : C), g ≫ (S.arrow ≫ i) = f ≫ i) ↔
    ∃ g : A ⟶ (S : C), g ≫ S.arrow = f
  simp only [← Category.assoc, cancel_mono i]

set_option backward.isDefEq.respectTransparency false in
private theorem pageToNext_zero_iff (P : HomologyPageTower C) (r : ℕ+)
    {A : C} (f : A ⟶ (P.pageCycle r : C)) :
    f ≫ P.toNext r = 0 ↔ (P.pageBoundary r).Factors (f ≫ (P.pageCycle r).arrow) := by
  let i := Subobject.ofLE (P.pageBoundary r) (P.pageCycle r) (P.pageBoundary_le_pageCycle r)
  have hker := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)
  haveI := PageHomology.toNext_isIso P r
  constructor
  · intro hf
    have hπ : f ≫ P.pageHomologyπ r = 0 := by
      apply (cancel_mono (PageHomology.toNext P r)).mp
      simpa only [Category.assoc, PageHomology.π_toNext, zero_comp] using hf
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hker f hπ
    change l ≫ i = f at hl
    apply (Subobject.factors_iff _ _).mpr
    refine ⟨l, ?_⟩
    change l ≫ (P.pageBoundary r).arrow = f ≫ (P.pageCycle r).arrow
    rw [← hl]
    simp [i, Category.assoc]
  · intro hf
    obtain ⟨l, hl⟩ := (Subobject.factors_iff _ _).mp hf
    change l ≫ (P.pageBoundary r).arrow = f ≫ (P.pageCycle r).arrow at hl
    have hi : l ≫ i = f := by
      apply (cancel_mono (P.pageCycle r).arrow).mp
      simpa only [i, Category.assoc, Subobject.ofLE_arrow] using hl
    rw [← hi]
    simp only [i, Category.assoc, P.pageBoundary_toNext_zero, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem nextToPage_zero_iff {P : HomologyPageTower C} {n : ℕ}
    (stage : CycleStage P n) {A : C} (f : A ⟶ (stage.nextCycle : C)) :
    f ≫ stage.nextToPage = 0 ↔ stage.nextBoundary.Factors (f ≫ stage.nextCycle.arrow) := by
  let e := Subobject.underlyingIso (stage.pulledCycles.arrow ≫ stage.cycle.arrow)
  have hArrow : f ≫ stage.nextCycle.arrow =
      ((f ≫ e.hom) ≫ stage.pulledCycles.arrow) ≫ stage.cycle.arrow := by
    simp [e, Category.assoc, CycleStage.nextCycle]
  calc
    _ ↔ (P.pageBoundary (pageIndex n)).Factors
        (((f ≫ e.hom) ≫ Subobject.pullbackπ stage.toPage (P.pageCycle (pageIndex n))) ≫
          (P.pageCycle (pageIndex n)).arrow) := by
      simpa only [CycleStage.nextToPage, e, Category.assoc] using
        pageToNext_zero_iff P (pageIndex n)
          ((f ≫ e.hom) ≫ Subobject.pullbackπ stage.toPage (P.pageCycle (pageIndex n)))
    _ ↔ stage.pulledBoundaries.Factors ((f ≫ e.hom) ≫ stage.pulledCycles.arrow) := by
      rw [CycleStage.pulledBoundaries, pullback_factors_iff]
      change (P.pageBoundary (pageIndex n)).Factors
          (((f ≫ e.hom) ≫ Subobject.pullbackπ stage.toPage (P.pageCycle (pageIndex n))) ≫
            (P.pageCycle (pageIndex n)).arrow) ↔
        (P.pageBoundary (pageIndex n)).Factors
          (((f ≫ e.hom) ≫ ((Subobject.pullback stage.toPage).obj
            (P.pageCycle (pageIndex n))).arrow) ≫ stage.toPage)
      rw [Category.assoc, (Subobject.isPullback stage.toPage
        (P.pageCycle (pageIndex n))).w, ← Category.assoc]
    _ ↔ _ := by
      rw [hArrow]
      exact (mapFactors stage.cycle.arrow stage.pulledBoundaries
        ((f ≫ e.hom) ≫ stage.pulledCycles.arrow)).symm

private theorem stageToPage_zero_iff (P : HomologyPageTower C) (n : ℕ)
    {A : C} (f : A ⟶ ((P.cycleStage n).cycle : C)) :
    f ≫ (P.cycleStage n).toPage = 0 ↔
      (P.boundaryStage n).Factors (f ≫ (P.cycleStage n).cycle.arrow) := by
  cases n with
  | zero =>
      change f ≫ (⊤ : Subobject (P.page 1)).arrow = 0 ↔
        (⊥ : Subobject (P.page 1)).Factors (f ≫ (⊤ : Subobject (P.page 1)).arrow)
      exact (Subobject.bot_factors_iff_zero _).symm
  | succ n => exact nextToPage_zero_iff (P.cycleStage n) f

set_option backward.isDefEq.respectTransparency false in
private theorem cycleToPage_zero_iff (P : HomologyPageTower C) (r : ℕ+)
    {A : C} (f : A ⟶ (P.cycle r : C)) :
    f ≫ P.cycleToPage r = 0 ↔ (P.boundary r).Factors (f ≫ (P.cycle r).arrow) := by
  obtain ⟨n, rfl⟩ := Equiv.pnatEquivNat.symm.surjective r
  change f ≫ ((P.cycleStage n).toPage ≫ 𝟙 _) = 0 ↔
    (P.boundaryStage n).Factors (f ≫ (P.cycleStage n).cycle.arrow)
  simpa only [Category.comp_id] using stageToPage_zero_iff P n f


/-- A map to a recursive cycle stage is killed by its page map exactly when its ambient
composite factors through the recursive boundary stage. -/
theorem cycleStage_toPage_comp_eq_zero_iff (P : HomologyPageTower C) (n : ℕ)
    {A : C} (f : A ⟶ ((P.cycleStage n).cycle : C)) :
    f ≫ (P.cycleStage n).toPage = 0 ↔
      (P.boundaryStage n).Factors (f ≫ (P.cycleStage n).cycle.arrow) := by
  exact stageToPage_zero_iff P n f

namespace Boundary

/-- The successor boundary is the pullback of the current page boundaries, mapped into page one. -/
theorem succ_eq_pullback (P : HomologyPageTower C) (r : ℕ+) :
    P.boundary (r + 1) =
      (Subobject.map (P.cycle r).arrow).obj
        ((Subobject.pullback (P.cycleToPage r)).obj (P.pageBoundary r)) := by
  obtain ⟨n, rfl⟩ := Equiv.pnatEquivNat.symm.surjective r
  change P.boundary (pageIndex (n + 1)) =
    (Subobject.map (P.cycle (pageIndex n)).arrow).obj
      ((Subobject.pullback (P.cycleToPage (pageIndex n))).obj (P.pageBoundary (pageIndex n)))
  simp only [boundary, cycle, cycleToPage, pageIndex, Nat.natPred_succPNat,
    eqToIso_refl, Iso.refl_hom, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The map from `Z_r` to page `r` kills the included boundary subobject `B_r`. -/
theorem toPage_zero (P : HomologyPageTower C) (r : ℕ+) :
    Subobject.ofLE (P.boundary r) (P.cycle r) (P.boundary_le_cycle r) ≫
      P.cycleToPage r = 0 := by
  apply (cycleToPage_zero_iff P r _).mpr
  simpa only [Subobject.ofLE_arrow] using Subobject.factors_self (P.boundary r)

/-- The map from `Z_r` to page `r` kills the intersection of the boundary and cycle stages.
This is the proof shape required by the proof-free intersection-quotient representative. -/
@[stacks 011O, stacks 0AMI "recursive intersection quotient vanishing"]
theorem intersection_toPage_zero (P : HomologyPageTower C) (r : ℕ+) :
    Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0 := by
  rw [← Subobject.ofLE_comp_ofLE (P.boundary r ⊓ P.cycle r) (P.boundary r)
    (P.cycle r) inf_le_left (P.boundary_le_cycle r), Category.assoc,
    toPage_zero, comp_zero]

end Boundary

namespace CycleStage

/-- Every recursive stage map is an epimorphism. -/
instance toPage_epi (P : HomologyPageTower C) (n : ℕ) :
    Epi (P.cycleStage n).toPage := by
  have h := Cycle.toPage_epi P (pageIndex n)
  change Epi ((P.cycleStage n).toPage ≫ 𝟙 _) at h
  simpa only [Category.comp_id] using h

end CycleStage

/-! ## Recursive page quotients -/

/-- The proof-free recursive page quotient `Z_r / (B_r ⊓ Z_r)`.  The intrinsic containment
theorem identifies it with the textbook quotient `Z_r / B_r` without making its concrete carrier
depend on deferred proof data. -/
@[stacks 011O, stacks 0AMI "recursive page quotient"]
noncomputable def pageQuotient (P : HomologyPageTower C) (r : ℕ+) : C :=
  Subobject.intersectionQuotient (P.boundary r) (P.cycle r)

/-- The canonical projection from `Z_r` to the proof-free recursive page quotient. -/
@[stacks 011O, stacks 0AMI "recursive page quotient projection"]
noncomputable abbrev pageQuotientπ (P : HomologyPageTower C) (r : ℕ+) :
    (P.cycle r : C) ⟶ P.pageQuotient r :=
  Subobject.IntersectionQuotient.π (P.boundary r) (P.cycle r)

namespace PageQuotient

/-- The map from the proof-free page quotient to page `r` induced by `cycleToPage`.  Its
explicit vanishing witness keeps this concrete map independent of deferred filtration proofs. -/
@[stacks 011O, stacks 0AMI "recursive page quotient comparison"]
noncomputable def toPage (P : HomologyPageTower C) (r : ℕ+)
    (h_zero : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0) :
    P.pageQuotient r ⟶ P.page r :=
  Subobject.IntersectionQuotient.desc (P.boundary r) (P.cycle r) (P.cycleToPage r) h_zero

/-- The recursive page-quotient comparison is independent of the proof that its boundary-cycle
intersection vanishes. -/
@[stacks 011O, stacks 0AMI "recursive page quotient comparison proof irrelevance"]
theorem toPage_proof_irrel (P : HomologyPageTower C) (r : ℕ+)
    (h_zero h_zero' : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r)
      _root_.inf_le_right ≫ P.cycleToPage r = 0) :
    toPage P r h_zero = toPage P r h_zero' := by
  rfl

/-- The quotient projection followed by its comparison to page `r` is `cycleToPage`. -/
@[reassoc (attr := simp)]
theorem π_toPage (P : HomologyPageTower C) (r : ℕ+)
    (h_zero : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0) :
    P.pageQuotientπ r ≫ toPage P r h_zero = P.cycleToPage r := by
  exact cokernel.π_desc _ _ _

/-- A map from the recursive page quotient to page `r` is canonical when precomposition with
the quotient projection recovers the cycle-to-page map.  This property keeps downstream
statements independent of the vanishing witness required to construct `toPage`. -/
@[stacks 011O, stacks 0AMI "recursive page quotient comparison specification"]
def IsToPage (P : HomologyPageTower C) (r : ℕ+)
    (q : P.pageQuotient r ⟶ P.page r) : Prop :=
  P.pageQuotientπ r ≫ q = P.cycleToPage r

/-- The descended recursive page-quotient comparison satisfies its intrinsic specification. -/
@[stacks 011O, stacks 0AMI "canonical recursive page quotient comparison specification"]
theorem toPage_isToPage (P : HomologyPageTower C) (r : ℕ+)
    (h_zero : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0) :
    IsToPage P r (toPage P r h_zero) := by
  exact π_toPage P r h_zero

namespace IsToPage

/-- Two maps from a recursive page quotient satisfying the canonical comparison specification
are equal. -/
@[stacks 011O, stacks 0AMI "uniqueness of recursive page quotient comparison"]
theorem unique {P : HomologyPageTower C} {r : ℕ+}
    {q q' : P.pageQuotient r ⟶ P.page r}
    (hq : IsToPage P r q) (hq' : IsToPage P r q') :
    q = q' := by
  apply coequalizer.hom_ext
  exact hq.trans hq'.symm

end IsToPage

set_option backward.isDefEq.respectTransparency false in
/-- The literal quotient comparison to page `r` is an isomorphism. -/
@[stacks 011O, stacks 0AMI "recursive page quotient isomorphism"]
theorem toPage_isIso (P : HomologyPageTower C) (r : ℕ+)
    (h_zero : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0) :
    IsIso (toPage P r h_zero) := by
  let i := Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) inf_le_right
  have hker : IsLimit (KernelFork.ofι i h_zero) := by
    apply KernelFork.IsLimit.ofι'
    intro A f hf
    have hb := (cycleToPage_zero_iff P r f).mp hf
    have hInf : (P.boundary r ⊓ P.cycle r).Factors (f ≫ (P.cycle r).arrow) := by
      rw [inf_eq_left.mpr (P.boundary_le_cycle r)]
      exact hb
    refine ⟨(P.boundary r ⊓ P.cycle r).factorThru _ hInf, ?_⟩
    apply (cancel_mono (P.cycle r).arrow).mp
    simp [i, Category.assoc]
  have hcol := Abelian.epiIsCokernelOfKernel _ hker
  let e := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel i) hcol
  have he : PageQuotient.toPage P r h_zero = e.hom := by
    apply coequalizer.hom_ext
    change cokernel.π i ≫ PageQuotient.toPage P r h_zero = cokernel.π i ≫ e.hom
    rw [PageQuotient.π_toPage]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel i)
      hcol WalkingParallelPair.one).symm
  rw [he]
  infer_instance

/-- The proof-free recursive page quotient is isomorphic to the literal textbook quotient
`Z_r / B_r`. -/
@[stacks 011O, stacks 0AMI "recursive page quotient cokernel comparison"]
theorem isIsomorphicCokernel (P : HomologyPageTower C) (r : ℕ+) :
    IsIsomorphic (P.pageQuotient r)
      (cokernel
        (Subobject.ofLE (P.boundary r) (P.cycle r) (P.boundary_le_cycle r))) := by
  refine ⟨cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (inf_eq_left.mpr (P.boundary_le_cycle r)))
    (Iso.refl _) ?_⟩
  apply (cancel_mono (P.cycle r).arrow).mp
  simp [Subobject.isoOfEq]

/-- The recursive page quotient is isomorphic to page `r`. -/
@[stacks 011O, stacks 0AMI "recursive page quotient presentation"]
theorem isIsomorphic (P : HomologyPageTower C) (r : ℕ+) :
    IsIsomorphic (P.pageQuotient r) (P.page r) := by
  let h := Boundary.intersection_toPage_zero P r
  letI := toPage_isIso P r h
  exact ⟨asIso (toPage P r h)⟩

/-- Package an explicitly supplied isomorphism witness for the literal page quotient. -/
@[stacks 011O, stacks 0AMI "recursive page quotient iso"]
noncomputable def isoOf (P : HomologyPageTower C) (r : ℕ+)
    (h_zero : Subobject.ofLE (P.boundary r ⊓ P.cycle r) (P.cycle r) _root_.inf_le_right ≫
      P.cycleToPage r = 0)
    (h_iso : IsIso (toPage P r h_zero)) :
    P.pageQuotient r ≅ P.page r :=
  @asIso C _ _ _ (toPage P r h_zero) h_iso

/-- The canonical identification of the recursive quotient with its page.  The vanishing
and invertibility proofs are supplied by the recursive construction. -/
@[stacks 011O, stacks 0AMI "canonical recursive page quotient iso"]
noncomputable def pageIso (P : HomologyPageTower C) (r : ℕ+) :
    P.pageQuotient r ≅ P.page r :=
  isoOf P r (Boundary.intersection_toPage_zero P r)
    (toPage_isIso P r (Boundary.intersection_toPage_zero P r))

/-- The canonical quotient identification recovers the specified map on cycles. -/
@[reassoc (attr := simp)]
theorem π_pageIso (P : HomologyPageTower C) (r : ℕ+) :
    P.pageQuotientπ r ≫ (pageIso P r).hom = P.cycleToPage r := by
  exact π_toPage P r (Boundary.intersection_toPage_zero P r)

end PageQuotient

/-! ## Filtration order -/

namespace Cycle

/-- Successor cycle subobjects form a descending chain. -/
theorem succ_le (P : HomologyPageTower C) (r : ℕ+) :
    P.cycle (r + 1) ≤ P.cycle r := by
  rw [succ_eq_pullback]
  calc
    _ ≤ (Subobject.map (P.cycle r).arrow).obj ⊤ := (Subobject.map _).monotone le_top
    _ = P.cycle r := by rw [Subobject.map_top, Subobject.mk_arrow]

/-- The cycle filtration is antitone in the page index. -/
theorem antitone (P : HomologyPageTower C) :
    ∀ ⦃r s : ℕ+⦄, r ≤ s → P.cycle s ≤ P.cycle r := by
  intro r s hrs
  have h : Antitone (fun n : ℕ => P.cycle (pageIndex n)) :=
    antitone_nat_of_succ_le (fun n => succ_le P (pageIndex n))
  simpa only [pageIndex, PNat.succPNat_natPred] using h (PNat.natPred_monotone hrs)

end Cycle

namespace Boundary

set_option backward.isDefEq.respectTransparency false in
/-- Successor boundary subobjects form an ascending chain. -/
theorem le_succ (P : HomologyPageTower C) (r : ℕ+) :
    P.boundary r ≤ P.boundary (r + 1) := by
  rw [Boundary.succ_eq_pullback]
  apply Subobject.le_of_factors
  let i := Subobject.ofLE (P.boundary r) (P.cycle r) (P.boundary_le_cycle r)
  have h0 : i ≫ P.cycleToPage r = 0 := toPage_zero P r
  have hf : ((Subobject.pullback (P.cycleToPage r)).obj (P.pageBoundary r)).Factors i :=
    pullback_factors _ _ i (by rw [h0]; exact Subobject.factors_zero)
  have hm := (mapFactors (P.cycle r).arrow _ i).mpr hf
  simpa only [i, Subobject.ofLE_arrow] using hm

/-- The boundary filtration is monotone in the page index. -/
theorem monotone (P : HomologyPageTower C) :
    ∀ ⦃r s : ℕ+⦄, r ≤ s → P.boundary r ≤ P.boundary s := by
  intro r s hrs
  have h : Monotone (fun n : ℕ => P.boundary (pageIndex n)) :=
    monotone_nat_of_le_succ (fun n => le_succ P (pageIndex n))
  simpa only [pageIndex, PNat.succPNat_natPred] using h (PNat.natPred_monotone hrs)

/-- Every boundary stage is contained in every cycle stage. -/
theorem le_cycle (P : HomologyPageTower C) (r s : ℕ+) :
    P.boundary r ≤ P.cycle s := by
  rcases le_total r s with hrs | hsr
  · exact (monotone P hrs).trans (P.boundary_le_cycle s)
  · exact (P.boundary_le_cycle r).trans (Cycle.antitone P hsr)

end Boundary


end HomologyPageTower

end CategoryTheory
