module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization
import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Single-row and single-column degeneration

A bounded convergent realization whose second page is concentrated in one row or one column has
only one graded piece in each relevant total degree.  The resulting comparison with the
cohomology of the underlying filtered complex is independent of any derived-functor
presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace PageTwo

/-- The second page of a realization is concentrated in row `q` when every entry off that row
is zero. -/
@[stacks 012U "second page concentrated in one row"]
def IsConcentratedInRow (S : Realization (C := C)) (q : ℤ) : Prop :=
  ∀ p q' : ℤ, q' ≠ q → IsZero ((S.sequence.page 2).X (p, q'))

/-- The second page of a realization is concentrated in column `p` when every entry off that
column is zero. -/
@[stacks 012U "second page concentrated in one column"]
def IsConcentratedInColumn (S : Realization (C := C)) (p : ℤ) : Prop :=
  ∀ p' q : ℤ, p' ≠ p → IsZero ((S.sequence.page 2).X (p', q))

end PageTwo

namespace Degeneration

/-- Vanishing off the specified row persists on every page from page two onward. -/
theorem row_isZero (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) {r : ℤ} (hr : 2 ≤ r)
    (p q' : ℤ) (hq : q' ≠ q) :
    IsZero ((S.sequence.page r (by omega)).X (p, q')) := by
  induction r, hr using Int.leInduction with
  | base => exact h p q' hq
  | succ r hr ih =>
    exact IsZero.of_iso
      (((S.sequence.page r (by omega)).sc (p, q')).isZero_homology_of_isZero_X₂ ih)
      (S.sequence.iso r (r + 1) (p, q') rfl (by omega)).symm

/-- Vanishing off the specified column persists on every page from page two onward. -/
theorem column_isZero (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) {r : ℤ} (hr : 2 ≤ r)
    (p' q : ℤ) (hp : p' ≠ p) :
    IsZero ((S.sequence.page r (by omega)).X (p', q)) := by
  induction r, hr using Int.leInduction with
  | base => exact h p' q hp
  | succ r hr ih =>
    exact IsZero.of_iso
      (((S.sequence.page r (by omega)).sc (p', q)).isZero_homology_of_isZero_X₂ ih)
      (S.sequence.iso r (r + 1) (p', q) rfl (by omega)).symm

/-- Every differential from page two onward vanishes under single-row support. -/
theorem row_d_eq_zero (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) {r : ℤ} (hr : 2 ≤ r)
    (a b : ℤ × ℤ) : (S.sequence.page r (by omega)).d a b = 0 := by
  by_cases ha : a.2 = q
  · by_cases hb : b.2 = q
    · apply (S.sequence.page r (by omega)).shape
      intro hab
      change a + (r, 1 - r) = b at hab
      have he := congrArg _root_.Prod.snd hab
      dsimp at he
      omega
    · exact (row_isZero S h hr b.1 b.2 hb).eq_of_tgt _ _
  · exact (row_isZero S h hr a.1 a.2 ha).eq_of_src _ _

/-- Every differential from page two onward vanishes under single-column support. -/
theorem column_d_eq_zero (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) {r : ℤ} (hr : 2 ≤ r)
    (a b : ℤ × ℤ) : (S.sequence.page r (by omega)).d a b = 0 := by
  by_cases ha : a.1 = p
  · by_cases hb : b.1 = p
    · apply (S.sequence.page r (by omega)).shape
      intro hab
      change a + (r, 1 - r) = b at hab
      have he := congrArg _root_.Prod.fst hab
      dsimp at he
      omega
    · exact (column_isZero S h hr b.1 b.2 hb).eq_of_tgt _ _
  · exact (column_isZero S h hr a.1 a.2 ha).eq_of_src _ _

/-- Zero differentials give constant boundary and cycle tails at the specified second page. -/
theorem stages_eq_two (S : Realization (C := C))
    (hd : ∀ (r : ℤ) (hr : 2 ≤ r) (a b : ℤ × ℤ),
      (S.sequence.page r (by omega)).d a b = 0) (pq : ℤ × ℤ) :
    (∀ s : ℕ+, 2 ≤ s →
      (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq s =
        (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq 2) ∧
    (∀ s : ℕ+, 2 ≤ s →
      (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq s =
        (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq 2) := by
  constructor
  · apply CohomologicalSpectralSequence.Page.One.eq_on_tail
    intro r hr
    apply (CohomologicalSpectralSequence.Page.One.boundary_eq_succ_iff _ pq r).mpr
    exact hd r (by exact_mod_cast hr) _ _
  · apply CohomologicalSpectralSequence.Page.One.eq_on_tail
    intro r hr
    apply (CohomologicalSpectralSequence.Page.One.cycle_eq_succ_iff _ pq r).mpr
    exact hd r (by exact_mod_cast hr) _ _

/-- The literal second stages are the boundary supremum and cycle infimum in the row case. -/
theorem rowLimitStages_laws (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (pq : ℤ × ℤ) :
    IsLUB (Set.range ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq))
      ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq 2) ∧
    IsGLB (Set.range ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq))
      ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq 2) := by
  have ht := stages_eq_two S (fun _ hr ↦ row_d_eq_zero S h hr) pq
  exact ⟨CategoryTheory.SpectralSequence.LimitStages.boundary_isLUB_of_stable _ pq 2 ht.1,
    CategoryTheory.SpectralSequence.LimitStages.cycle_isGLB_of_stable _ pq 2 ht.2⟩

/-- The literal second stages are the boundary supremum and cycle infimum in the column case. -/
theorem columnLimitStages_laws (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (pq : ℤ × ℤ) :
    IsLUB (Set.range ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq))
      ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq 2) ∧
    IsGLB (Set.range ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq))
      ((CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq 2) := by
  have ht := stages_eq_two S (fun _ hr ↦ column_d_eq_zero S h hr) pq
  exact ⟨CategoryTheory.SpectralSequence.LimitStages.boundary_isLUB_of_stable _ pq 2 ht.1,
    CategoryTheory.SpectralSequence.LimitStages.cycle_isGLB_of_stable _ pq 2 ht.2⟩

/-- Row limit stages whose data are exactly the second boundary and cycle. -/
def rowLimitStages (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) : S.LimitStages :=
  fun pq ↦
    { boundary := (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq 2
      cycle := (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq 2
      boundary_isLUB := (rowLimitStages_laws S h pq).1
      cycle_isGLB := (rowLimitStages_laws S h pq).2 }

/-- Column limit stages whose data are exactly the second boundary and cycle. -/
def columnLimitStages (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) : S.LimitStages :=
  fun pq ↦
    { boundary := (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary pq 2
      cycle := (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle pq 2
      boundary_isLUB := (columnLimitStages_laws S h pq).1
      cycle_isGLB := (columnLimitStages_laws S h pq).2 }

/-- The fixed comparison from actual graded cohomology to the second page in the row case.
Both factors use the given association and literal second-stage representatives. -/
def rowGradedToPageTwoIso (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (n p : ℤ) :
    (S.filtered.inducedCohomologyFiltration n).gradedPiece p ≅
      (S.sequence.page 2).X (p, n - p) :=
  S.gradedToInfinityIso (rowLimitStages S h) n p ≪≫
    (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
      (rowLimitStages S h) (p, n - p) 2 rfl rfl).symm

/-- The fixed comparison from actual graded cohomology to the second page in the column case. -/
def columnGradedToPageTwoIso (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (n i : ℤ) :
    (S.filtered.inducedCohomologyFiltration n).gradedPiece i ≅
      (S.sequence.page 2).X (i, n - i) :=
  S.gradedToInfinityIso (columnLimitStages S h) n i ≪≫
    (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
      (columnLimitStages S h) (i, n - i) 2 rfl rfl).symm

open FilteredComplex.Cohomology.Convergence in
/-- The fixed row comparison sends a stage cycle to its specified eventual class and then
through the second-page quotient presentation. -/
theorem cyclesToGraded_rowGradedToPageTwoIso (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (n p : ℤ) :
    StableQuotient.cyclesToGraded S.filtered n p ≫ (rowGradedToPageTwoIso S h n p).hom =
      StableQuotient.stageCyclesToStrict S.filtered n p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_limit S.limitRepresentatives n p) ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives
          (rowLimitStages S h) n p ≫
        HomologyPageTower.LimitStages.InfinityPage.π ((rowLimitStages S h) (p, n - p)) ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
          (rowLimitStages S h) (p, n - p) 2 rfl rfl).inv := by
  simp only [rowGradedToPageTwoIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, S.cyclesToGraded_gradedToInfinityIso]
  simp only [Category.assoc]

open FilteredComplex.Cohomology.Convergence in
/-- The fixed column comparison uses the same stage-cycle representative descent. -/
theorem cyclesToGraded_columnGradedToPageTwoIso (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (n i : ℤ) :
    StableQuotient.cyclesToGraded S.filtered n i ≫ (columnGradedToPageTwoIso S h n i).hom =
      StableQuotient.stageCyclesToStrict S.filtered n i ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_limit S.limitRepresentatives n i) ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives
          (columnLimitStages S h) n i ≫
        HomologyPageTower.LimitStages.InfinityPage.π ((columnLimitStages S h) (i, n - i)) ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
          (columnLimitStages S h) (i, n - i) 2 rfl rfl).inv := by
  simp only [columnGradedToPageTwoIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, S.cyclesToGraded_gradedToInfinityIso]
  simp only [Category.assoc]

/-- Naturality of the fixed row comparison for a map of realizations. -/
theorem rowGradedToPageTwoIso_naturality {S T : Realization (C := C)} (f : Map S T)
    {q : ℤ} (hS : PageTwo.IsConcentratedInRow S q)
    (hT : PageTwo.IsConcentratedInRow T q) (n p : ℤ) :
    (rowGradedToPageTwoIso S hS n p).hom ≫ (f.sequenceMap.hom 2).f (p, n - p) =
      FilteredComplex.Cohomology.Convergence.StableQuotient.gradedMap f.filteredMap n p ≫
        (rowGradedToPageTwoIso T hT n p).hom := by
  let uS := CategoryTheory.SpectralSequence.LimitStages.stablePageIso
    (rowLimitStages S hS) (p, n - p) 2 rfl rfl
  let uT := CategoryTheory.SpectralSequence.LimitStages.stablePageIso
    (rowLimitStages T hT) (p, n - p) 2 rfl rfl
  have hn := CategoryTheory.SpectralSequence.LimitStages.stablePageIso_naturality
    (CategoryTheory.SpectralSequence.FromPage.map zero_le_one f.sequenceMap)
    (rowLimitStages S hS) (rowLimitStages T hT) (p, n - p) 2 rfl rfl rfl rfl
  change uS.hom ≫ f.infinityPageMap _ _ n p =
    (f.sequenceMap.hom 2).f (p, n - p) ≫ uT.hom at hn
  apply (cancel_mono uT.hom).1
  change (((S.gradedToInfinityIso _ n p).hom ≫ uS.inv) ≫ _) ≫ uT.hom =
    (_ ≫ ((T.gradedToInfinityIso _ n p).hom ≫ uT.inv)) ≫ uT.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hn, ← Category.assoc uS.inv, Iso.inv_hom_id, Category.id_comp]
  exact f.gradedToInfinityIso_naturality _ _ n p

/-- Naturality of the fixed column comparison for a map of realizations. -/
theorem columnGradedToPageTwoIso_naturality {S T : Realization (C := C)} (f : Map S T)
    {p : ℤ} (hS : PageTwo.IsConcentratedInColumn S p)
    (hT : PageTwo.IsConcentratedInColumn T p) (n i : ℤ) :
    (columnGradedToPageTwoIso S hS n i).hom ≫ (f.sequenceMap.hom 2).f (i, n - i) =
      FilteredComplex.Cohomology.Convergence.StableQuotient.gradedMap f.filteredMap n i ≫
        (columnGradedToPageTwoIso T hT n i).hom := by
  let uS := CategoryTheory.SpectralSequence.LimitStages.stablePageIso
    (columnLimitStages S hS) (i, n - i) 2 rfl rfl
  let uT := CategoryTheory.SpectralSequence.LimitStages.stablePageIso
    (columnLimitStages T hT) (i, n - i) 2 rfl rfl
  have hn := CategoryTheory.SpectralSequence.LimitStages.stablePageIso_naturality
    (CategoryTheory.SpectralSequence.FromPage.map zero_le_one f.sequenceMap)
    (columnLimitStages S hS) (columnLimitStages T hT) (i, n - i) 2 rfl rfl rfl rfl
  change uS.hom ≫ f.infinityPageMap _ _ n i =
    (f.sequenceMap.hom 2).f (i, n - i) ≫ uT.hom at hn
  apply (cancel_mono uT.hom).1
  change (((S.gradedToInfinityIso _ n i).hom ≫ uS.inv) ≫ _) ≫ uT.hom =
    (_ ≫ ((T.gradedToInfinityIso _ n i).hom ≫ uT.inv)) ≫ uT.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hn, ← Category.assoc uS.inv, Iso.inv_hom_id, Category.id_comp]
  exact f.gradedToInfinityIso_naturality _ _ n i

/-- The actual cohomology filtration has no graded piece away from the row's total-degree
coordinate. -/
theorem row_gradedPiece_isZero (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (n p : ℤ) (hp : p ≠ n - q) :
    IsZero ((S.filtered.inducedCohomologyFiltration n).gradedPiece p) := by
  exact (h p (n - p) (by omega)).of_iso (rowGradedToPageTwoIso S h n p)

/-- The actual cohomology filtration has no graded piece away from the specified column. -/
theorem column_gradedPiece_isZero (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (n i : ℤ) (hi : i ≠ p) :
    IsZero ((S.filtered.inducedCohomologyFiltration n).gradedPiece i) := by
  exact (h i (n - i) hi).of_iso (columnGradedToPageTwoIso S h n i)

/-- A zero graded piece forces the consecutive subobjects to coincide. -/
theorem stage_eq_of_gradedPiece_isZero {A : C} (F : DecreasingFiltration A) (i : ℤ)
    (h : IsZero (F.gradedPiece i)) : F.stage (i + 1) = F.stage i := by
  let f := F.succInclusion i
  haveI : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (h.eq_of_tgt _ _)
  haveI : IsIso f := isIso_of_mono_of_epi f
  exact Subobject.eq_of_comm (asIso f) (F.succInclusion_arrow i)

/-- An interval of zero graded pieces gives equal endpoint stages. -/
theorem stages_eq_of_gradedPiece_isZero {A : C} (F : DecreasingFiltration A)
    {a b : ℤ} (hab : a ≤ b)
    (h : ∀ i : ℤ, a ≤ i → i < b → IsZero (F.gradedPiece i)) :
    F.stage a = F.stage b := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (fun i hai hib ↦ h i hai (by omega))).trans
      (stage_eq_of_gradedPiece_isZero F b (h b hab (by omega))).symm

/-- In a finite filtration with one possible nonzero graded piece, its two stages are top
and bottom. The endpoint witnesses are eliminated only in this proposition. -/
theorem singleGradedPiece_stages {A : C} (F : DecreasingFiltration A)
    (hfinite : IndexedFiltration.IsFinite F) (p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i)) :
    F.stage p = ⊤ ∧ F.stage (p + 1) = ⊥ := by
  obtain ⟨a, b, ha, hb⟩ := hfinite
  constructor
  · by_cases hap : a ≤ p
    · exact (stages_eq_of_gradedPiece_isZero F hap
        (fun i _ hip ↦ h i (by omega))).symm.trans ha
    · apply top_unique
      rw [← ha]
      exact F.antitone (by omega)
  · by_cases hpb : p + 1 ≤ b
    · exact (stages_eq_of_gradedPiece_isZero F hpb
        (fun i hpi _ ↦ h i (by omega))).trans hb
    · apply bot_unique
      rw [← hb]
      exact F.antitone (by omega)

/-- The arrow of the unique nonzero stage is invertible by the finite-filtration argument. -/
theorem singleGradedPiece_stage_isIso {A : C} (F : DecreasingFiltration A)
    (hfinite : IndexedFiltration.IsFinite F) (p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i)) : IsIso (F.stage p).arrow := by
  exact (Subobject.isIso_arrow_iff_eq_top _).mpr (singleGradedPiece_stages F hfinite p h).1

/-- The projection onto the unique graded piece is invertible because the next stage is zero. -/
theorem singleGradedPiece_projection_isIso {A : C} (F : DecreasingFiltration A)
    (hfinite : IndexedFiltration.IsFinite F) (p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i)) :
    IsIso (cokernel.π (F.succInclusion p)) := by
  have hz : IsZero (F.stage (p + 1) : C) := by
    rw [(singleGradedPiece_stages F hfinite p h).2]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  have hf : F.succInclusion p = 0 := hz.eq_of_src _ _
  rw [hf]
  infer_instance

/-- The specified comparison uses the actual stage arrow and cokernel projection.
Both invertibility certificates above are proved; no isomorphism is chosen from existence. -/
def singleGradedPieceIso {A : C} (F : DecreasingFiltration A)
    (hfinite : IndexedFiltration.IsFinite F) (p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i)) : A ≅ F.gradedPiece p := by
  letI := singleGradedPiece_stage_isIso F hfinite p h
  letI := singleGradedPiece_projection_isIso F hfinite p h
  exact (asIso (F.stage p).arrow).symm ≪≫ asIso (cokernel.π (F.succInclusion p))

/-- The unique-piece comparison is fixed by the actual stage projection. -/
@[reassoc]
theorem singleGradedPieceIso_π {A : C} (F : DecreasingFiltration A)
    (hfinite : IndexedFiltration.IsFinite F) (p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i)) :
    (F.stage p).arrow ≫ (singleGradedPieceIso F hfinite p h).hom =
      cokernel.π (F.succInclusion p) := by
  letI := singleGradedPiece_stage_isIso F hfinite p h
  letI := singleGradedPiece_projection_isIso F hfinite p h
  simp [singleGradedPieceIso, ← Category.assoc]

/-- Naturality of the same unique-piece comparison, given the stage and quotient squares. -/
theorem singleGradedPieceIso_naturality {A B : C}
    (F : DecreasingFiltration A) (G : DecreasingFiltration B)
    (hF : IndexedFiltration.IsFinite F) (hG : IndexedFiltration.IsFinite G) (p : ℤ)
    (hzF : ∀ i : ℤ, i ≠ p → IsZero (F.gradedPiece i))
    (hzG : ∀ i : ℤ, i ≠ p → IsZero (G.gradedPiece i))
    (f : A ⟶ B) (u : (F.stage p : C) ⟶ (G.stage p : C))
    (g : F.gradedPiece p ⟶ G.gradedPiece p)
    (hu : u ≫ (G.stage p).arrow = (F.stage p).arrow ≫ f)
    (hg : cokernel.π (F.succInclusion p) ≫ g = u ≫ cokernel.π (G.succInclusion p)) :
    (singleGradedPieceIso F hF p hzF).hom ≫ g =
      f ≫ (singleGradedPieceIso G hG p hzG).hom := by
  letI := singleGradedPiece_stage_isIso F hF p hzF
  apply (cancel_epi (F.stage p).arrow).1
  calc
    (F.stage p).arrow ≫ ((singleGradedPieceIso F hF p hzF).hom ≫ g) =
        cokernel.π (F.succInclusion p) ≫ g := by
      rw [← Category.assoc, singleGradedPieceIso_π]
    _ = u ≫ cokernel.π (G.succInclusion p) := hg
    _ = (F.stage p).arrow ≫ (f ≫ (singleGradedPieceIso G hG p hzG).hom) := by
      rw [← singleGradedPieceIso_π G hG p hzG, ← Category.assoc, hu, Category.assoc]

/-- The row edge fixed by the actual finite cohomology filtration and representative descent. -/
def rowEdgeIso (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (p : ℤ) :
    S.filtered.underlying.homology (p + q) ≅ (S.sequence.page 2).X (p, q) :=
  singleGradedPieceIso (S.filtered.inducedCohomologyFiltration (p + q))
    (S.finite (p + q)) p (fun i hi ↦ row_gradedPiece_isZero S h (p + q) i (by omega)) ≪≫
    rowGradedToPageTwoIso S h (p + q) p ≪≫
    eqToIso (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega))

/-- The column edge uses the same finite-filtration and representative constructions. -/
def columnEdgeIso (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (q : ℤ) :
    S.filtered.underlying.homology (p + q) ≅ (S.sequence.page 2).X (p, q) :=
  singleGradedPieceIso (S.filtered.inducedCohomologyFiltration (p + q))
    (S.finite (p + q)) p (fun i hi ↦ column_gradedPiece_isZero S h (p + q) i hi) ≪≫
    columnGradedToPageTwoIso S h (p + q) p ≪≫
    eqToIso (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega))

/-- Invertibility of the specified row edge. -/
theorem rowEdgeIso_isIso (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (p : ℤ) : IsIso (rowEdgeIso S h p).hom := by
  infer_instance

/-- Invertibility of the specified column edge. -/
theorem columnEdgeIso_isIso (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (q : ℤ) : IsIso (columnEdgeIso S h q).hom := by
  infer_instance

/-- The row edge on the actual cohomology-filtration stage is the quotient class followed by
the already specified representative comparison. -/
@[reassoc]
theorem rowEdgeIso_stage (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (p : ℤ) :
    ((S.filtered.inducedCohomologyFiltration (p + q)).stage p).arrow ≫
        (rowEdgeIso S h p).hom =
      cokernel.π ((S.filtered.inducedCohomologyFiltration (p + q)).succInclusion p) ≫
        (rowGradedToPageTwoIso S h (p + q) p).hom ≫
        eqToHom (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega)) := by
  simp only [rowEdgeIso, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, ← Category.assoc, singleGradedPieceIso_π]
  simp only [Category.assoc]

/-- The column edge has the analogous specified stage-projection formula. -/
@[reassoc]
theorem columnEdgeIso_stage (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (q : ℤ) :
    ((S.filtered.inducedCohomologyFiltration (p + q)).stage p).arrow ≫
        (columnEdgeIso S h q).hom =
      cokernel.π ((S.filtered.inducedCohomologyFiltration (p + q)).succInclusion p) ≫
        (columnGradedToPageTwoIso S h (p + q) p).hom ≫
        eqToHom (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega)) := by
  simp only [columnEdgeIso, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, ← Category.assoc, singleGradedPieceIso_π]
  simp only [Category.assoc]

open FilteredComplex.Cohomology.Convergence in
/-- A stage cycle's actual cohomology class maps to its graded class. -/
theorem singleGradedPieceIso_cyclesToGraded (S : Realization (C := C)) (n p : ℤ)
    (h : ∀ i : ℤ, i ≠ p → IsZero ((S.filtered.inducedCohomologyFiltration n).gradedPiece i)) :
    ((S.filtered.stage p).homologyπ n ≫ S.filtered.cohomologyMap p n) ≫
        (singleGradedPieceIso _ (S.finite n) p h).hom =
      StableQuotient.cyclesToGraded S.filtered n p := by
  have hp := singleGradedPieceIso_π _ (S.finite n) p h
  change (imageSubobject (S.filtered.cohomologyMap p n)).arrow ≫
    (singleGradedPieceIso _ (S.finite n) p h).hom =
      cokernel.π ((S.filtered.inducedCohomologyFiltration n).succInclusion p) at hp
  rw [← imageSubobject_arrow_comp (S.filtered.cohomologyMap p n)]
  simpa only [Category.assoc, StableQuotient.cyclesToGraded] using
    congrArg (fun z ↦ (S.filtered.stage p).homologyπ n ≫
      factorThruImageSubobject (S.filtered.cohomologyMap p n) ≫ z) hp

open FilteredComplex.Cohomology.Convergence in
/-- The row edge on actual stage-cycle representatives is the fixed limit class followed by
the inverse second-page quotient presentation. -/
theorem rowEdgeIso_cycles (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (p : ℤ) :
    ((S.filtered.stage p).homologyπ (p + q) ≫ S.filtered.cohomologyMap p (p + q)) ≫
        (rowEdgeIso S h p).hom =
      StableQuotient.stageCyclesToStrict S.filtered (p + q) p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_limit S.limitRepresentatives (p + q) p) ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives
          (rowLimitStages S h) (p + q) p ≫
        HomologyPageTower.LimitStages.InfinityPage.π ((rowLimitStages S h) (p, (p + q) - p)) ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
          (rowLimitStages S h) (p, (p + q) - p) 2 rfl rfl).inv ≫
        eqToHom (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega)) := by
  simp only [rowEdgeIso, Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [singleGradedPieceIso_cyclesToGraded, cyclesToGraded_rowGradedToPageTwoIso]
  simp only [Category.assoc]

open FilteredComplex.Cohomology.Convergence in
/-- The column edge uses the same actual stage-cycle representative rule. -/
theorem columnEdgeIso_cycles (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (q : ℤ) :
    ((S.filtered.stage p).homologyπ (p + q) ≫ S.filtered.cohomologyMap p (p + q)) ≫
        (columnEdgeIso S h q).hom =
      StableQuotient.stageCyclesToStrict S.filtered (p + q) p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_limit S.limitRepresentatives (p + q) p) ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives
          (columnLimitStages S h) (p + q) p ≫
        HomologyPageTower.LimitStages.InfinityPage.π ((columnLimitStages S h) (p, (p + q) - p)) ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso
          (columnLimitStages S h) (p, (p + q) - p) 2 rfl rfl).inv ≫
        eqToHom (congrArg (fun j ↦ (S.sequence.page 2).X (p, j)) (by omega)) := by
  simp only [columnEdgeIso, Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [singleGradedPieceIso_cyclesToGraded, cyclesToGraded_columnGradedToPageTwoIso]
  simp only [Category.assoc]

open FilteredComplex.Cohomology.Convergence in
/-- Naturality of the finite-filtration comparison on actual cohomology. -/
theorem cohomology_singleGradedPieceIso_naturality {S T : Realization (C := C)}
    (f : Map S T) (n p : ℤ)
    (hS : ∀ i : ℤ, i ≠ p → IsZero ((S.filtered.inducedCohomologyFiltration n).gradedPiece i))
    (hT : ∀ i : ℤ, i ≠ p → IsZero ((T.filtered.inducedCohomologyFiltration n).gradedPiece i)) :
    (singleGradedPieceIso _ (S.finite n) p hS).hom ≫
        StableQuotient.gradedMap f.filteredMap n p =
      HomologicalComplex.homologyMap (S.filtered.underlyingMap f.filteredMap) n ≫
        (singleGradedPieceIso _ (T.finite n) p hT).hom := by
  apply singleGradedPieceIso_naturality _ _ (S.finite n) (T.finite n) p hS hT
    _ (StableQuotient.cohomologyStageMap f.filteredMap n p) _
  · exact StableQuotient.cohomologyStageMap_arrow f.filteredMap n p
  · simp only [StableQuotient.gradedMap, cokernel.map, cokernel.π_desc]

/-- Naturality of the same row edge at both endpoints of a realization map. -/
theorem rowEdgeIso_naturality {S T : Realization (C := C)} (f : Map S T) {q : ℤ}
    (hS : PageTwo.IsConcentratedInRow S q) (hT : PageTwo.IsConcentratedInRow T q) (p : ℤ) :
    (rowEdgeIso S hS p).hom ≫ (f.sequenceMap.hom 2).f (p, q) =
      HomologicalComplex.homologyMap (S.filtered.underlyingMap f.filteredMap) (p + q) ≫
        (rowEdgeIso T hT p).hom := by
  have hzS := fun i (hi : i ≠ p) ↦ row_gradedPiece_isZero S hS (p + q) i (by omega)
  have hzT := fun i (hi : i ≠ p) ↦ row_gradedPiece_isZero T hT (p + q) i (by omega)
  have hn := cohomology_singleGradedPieceIso_naturality f (p + q) p hzS hzT
  have hg := rowGradedToPageTwoIso_naturality f hS hT (p + q) p
  have hc :
      ((singleGradedPieceIso _ (S.finite (p + q)) p hzS).hom ≫
        (rowGradedToPageTwoIso S hS (p + q) p).hom) ≫
          (f.sequenceMap.hom 2).f (p, (p + q) - p) =
      HomologicalComplex.homologyMap (S.filtered.underlyingMap f.filteredMap) (p + q) ≫
        ((singleGradedPieceIso _ (T.finite (p + q)) p hzT).hom ≫
          (rowGradedToPageTwoIso T hT (p + q) p).hom) := by
    rw [Category.assoc, hg, ← Category.assoc, hn, Category.assoc]
  simp only [rowEdgeIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [← eqToHom_naturality (fun j ↦ (f.sequenceMap.hom 2).f (p, j))
    (show (p + q) - p = q by omega)]
  simp only [← Category.assoc]
  rw [hc]
  simp only [Category.assoc]

/-- Naturality of the same column edge at both endpoints of a realization map. -/
theorem columnEdgeIso_naturality {S T : Realization (C := C)} (f : Map S T) {p : ℤ}
    (hS : PageTwo.IsConcentratedInColumn S p)
    (hT : PageTwo.IsConcentratedInColumn T p) (q : ℤ) :
    (columnEdgeIso S hS q).hom ≫ (f.sequenceMap.hom 2).f (p, q) =
      HomologicalComplex.homologyMap (S.filtered.underlyingMap f.filteredMap) (p + q) ≫
        (columnEdgeIso T hT q).hom := by
  have hzS := fun i (hi : i ≠ p) ↦ column_gradedPiece_isZero S hS (p + q) i hi
  have hzT := fun i (hi : i ≠ p) ↦ column_gradedPiece_isZero T hT (p + q) i hi
  have hn := cohomology_singleGradedPieceIso_naturality f (p + q) p hzS hzT
  have hg := columnGradedToPageTwoIso_naturality f hS hT (p + q) p
  have hc :
      ((singleGradedPieceIso _ (S.finite (p + q)) p hzS).hom ≫
        (columnGradedToPageTwoIso S hS (p + q) p).hom) ≫
          (f.sequenceMap.hom 2).f (p, (p + q) - p) =
      HomologicalComplex.homologyMap (S.filtered.underlyingMap f.filteredMap) (p + q) ≫
        ((singleGradedPieceIso _ (T.finite (p + q)) p hzT).hom ≫
          (columnGradedToPageTwoIso T hT (p + q) p).hom) := by
    rw [Category.assoc, hg, ← Category.assoc, hn, Category.assoc]
  simp only [columnEdgeIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [← eqToHom_naturality (fun j ↦ (f.sequenceMap.hom 2).f (p, j))
    (show (p + q) - p = q by omega)]
  simp only [← Category.assoc]
  rw [hc]
  simp only [Category.assoc]

/-- In a single-row realization, cohomology in total degree `p + q` is isomorphic to the unique
second-page entry in that degree. -/
@[stacks 012U "single-row degeneration"]
theorem row (S : Realization (C := C)) {q : ℤ}
    (h : PageTwo.IsConcentratedInRow S q) (p : ℤ) :
    IsIsomorphic (S.filtered.underlying.homology (p + q))
      ((S.sequence.page 2).X (p, q)) := ⟨rowEdgeIso S h p⟩

/-- In a single-column realization, cohomology in total degree `p + q` is isomorphic to the
unique second-page entry in that degree. -/
@[stacks 012U "single-column degeneration"]
theorem column (S : Realization (C := C)) {p : ℤ}
    (h : PageTwo.IsConcentratedInColumn S p) (q : ℤ) :
    IsIsomorphic (S.filtered.underlying.homology (p + q))
      ((S.sequence.page 2).X (p, q)) := ⟨columnEdgeIso S h q⟩

end Degeneration

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
