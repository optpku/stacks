module

public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Presentation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageZeroColumn
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Spectral Sequences Associated to Filtered Complexes

This file packages the zeroth-page comparison, the resulting first-page comparison, the
canonical identifications `E₀^{p,q} = grᵖ K^{p+q}` and `E₁^{p,q} = H^{p+q}(grᵖ K)` of the
explicit `Zᵣ/Bᵣ` representatives, and the association of a cohomological spectral sequence to a
filtered complex, whose initial-page comparisons are required to be these canonical ones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-- A chosen comparison between the zeroth page of a spectral sequence and the reindexed
graded-piece complexes of a filtered complex. Each column is a complex in its own right, so the
columnwise form avoids imposing an artificial definitional realization of the full zeroth page. -/
@[stacks 012M "zeroth-page comparison with graded pieces"]
structure Page.Zero.Comparison (K : FilteredComplex C)
    (E : CohomologicalSpectralSequence C 0) where
  /-- The comparison of the column at filtration degree `p`. -/
  columnIso : ∀ p : ℤ, E.pageZeroColumn p ≅ GradedPiece.Column.complex K p

/-- The representation-independent proposition that the zeroth page of `E` is the graded-piece
complex of `K`. -/
@[stacks 012M "zeroth page is the graded-piece complex"]
def Page.Zero.IsGradedPiece (K : FilteredComplex C)
    (E : CohomologicalSpectralSequence C 0) : Prop :=
  Nonempty (Page.Zero.Comparison K E)

/-- A chosen zeroth-page comparison witnesses the corresponding representation-independent
property. -/
@[stacks 012M "zeroth-page comparison witnesses the graded-piece property"]
theorem Page.Zero.Comparison.isGradedPiece
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Zero.Comparison K E) :
    Page.Zero.IsGradedPiece K E := sorry

/-- A zeroth-page comparison induces the usual identification of the first-page objects with
the cohomology of the graded-piece complexes. -/
@[stacks 012M "first-page comparison from a zeroth-page comparison"]
noncomputable def Page.One.iso
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Zero.Comparison K E) (p q : ℤ) :
    (E.page 1).X (p, q) ≅ (K.gradedPiece p).homology (p + q) :=
  (E.iso 0 1 (p, q)).symm ≪≫
    (CohomologicalSpectralSequence.PageZeroColumn.homologyIso E p q).symm ≪≫
    HomologicalComplex.homologyMapIso (A.columnIso p) q ≪≫
    GradedPiece.Column.homologyIso K p q

/-! ## Canonical identifications of the initial explicit pages -/

/-- In filtration degree `p`, the whole stage `Fᵖ Kⁿ` lies in the zeroth cycle representative
`Z₀^p = (Fᵖ Kⁿ ∩ d⁻¹(Fᵖ Kⁿ⁺¹)) + Fᵖ⁺¹ Kⁿ`, because the differential preserves the filtration. -/
@[stacks 012M "the zeroth cycle representative is the whole stage"]
theorem Page.Zero.stage_le_cycle (K : FilteredComplex C) (n p : ℤ) :
    (K.X n).filtration.stage p ≤ Page.Representative.cycle K 0 n p := by
  have h : (K.X n).filtration.stage p ≤
      (Subobject.pullback (K.d n (n + 1)).hom).obj ((K.X (n + 1)).filtration.stage p) :=
    Subobject.le_of_factors (pullback_factors _ _ _ ((K.d n (n + 1)).preserves p))
  change (K.X n).filtration.stage p ≤
    ((K.X n).filtration.stage p ⊓
      (Subobject.pullback (K.d n (n + 1)).hom).obj
        ((K.X (n + 1)).filtration.stage (p + ((0 : ℕ) : ℤ)))) ⊔
      (K.X n).filtration.stage (p + 1)
  simp only [Nat.cast_zero, add_zero]
  exact (le_inf le_rfl h).trans _root_.le_sup_left

/-- The stage `Fᵖ Kⁿ` mapped to the zeroth explicit page kills `Fᵖ⁺¹ Kⁿ`, which is contained in
the zeroth boundary representative. -/
@[stacks 012M "the next stage vanishes on the zeroth page"]
theorem Page.Zero.succInclusion_comp_eq_zero (K : FilteredComplex C) (n p : ℤ) :
    (K.X n).filtration.succInclusion p ≫
        Subobject.ofLE ((K.X n).filtration.stage p) (Page.Representative.cycle K 0 n p)
          (Page.Zero.stage_le_cycle K n p) ≫
        Page.Representative.toQuotient K 0 n p = 0 := by
  let N := (K.X n).filtration.stage (p + 1)
  let Z := Page.Representative.cycle K 0 n p
  let B := Page.Representative.boundary K 0 n p
  have hN : N ≤ B ⊓ Z := le_inf _root_.le_sup_right _root_.le_sup_right
  change Subobject.ofLE N ((K.X n).filtration.stage p) _ ≫
    Subobject.ofLE ((K.X n).filtration.stage p) Z _ ≫
    cokernel.π (Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right) = 0
  rw [← Category.assoc, Subobject.ofLE_comp_ofLE]
  rw [← Subobject.ofLE_comp_ofLE N (B ⊓ Z) Z hN _root_.inf_le_right,
    Category.assoc, cokernel.condition, comp_zero]

/-- The canonical map `grᵖ Kⁿ = Fᵖ Kⁿ / Fᵖ⁺¹ Kⁿ ⟶ Z₀^p / B₀^p` induced by the inclusion of the
stage into the zeroth cycle representative. This is the identification
`E₀^{p,q} = grᵖ K^{p+q}` of Stacks 012M on the explicit representatives. -/
@[stacks 012M "zeroth explicit page is the graded piece"]
noncomputable def Page.Zero.gradedPieceToQuotient (K : FilteredComplex C) (n p : ℤ) :
    (K.gradedPiece p).X n ⟶ Page.Representative.quotient K 0 n p :=
  cokernel.desc ((K.X n).filtration.succInclusion p)
    (Subobject.ofLE ((K.X n).filtration.stage p) (Page.Representative.cycle K 0 n p)
        (Page.Zero.stage_le_cycle K n p) ≫
      Page.Representative.toQuotient K 0 n p)
    (Page.Zero.succInclusion_comp_eq_zero K n p)

/-- The first cycle representative `Z₁^p = (Fᵖ Kⁿ ∩ d⁻¹(Fᵖ⁺¹ Kⁿ⁺¹)) + Fᵖ⁺¹ Kⁿ` lies in the
stage `Fᵖ Kⁿ`. -/
@[stacks 012M "the first cycle representative lies in the stage"]
theorem Page.One.cycle_le_stage (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.cycle K 1 n p ≤ (K.X n).filtration.stage p := by
  exact sup_le _root_.inf_le_left ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1))

/-- The class in `grᵖ Kⁿ` of an element of `Z₁^p`. -/
@[stacks 012M "graded class of a first-page cycle representative"]
noncomputable def Page.One.cycleToGradedPiece (K : FilteredComplex C) (n p : ℤ) :
    (Page.Representative.cycle K 1 n p : C) ⟶ (K.gradedPiece p).X n :=
  Subobject.ofLE (Page.Representative.cycle K 1 n p) ((K.X n).filtration.stage p)
      (Page.One.cycle_le_stage K n p) ≫
    cokernel.π ((K.X n).filtration.succInclusion p)

/-- Elements of `Z₁^p` have differential in `Fᵖ⁺¹`, so their graded classes are cycles of the
graded-piece complex. -/
@[stacks 012M "first-page cycle representatives give graded-piece cycles"]
theorem Page.One.cycleToGradedPiece_comp_d (K : FilteredComplex C) (n p : ℤ) :
    Page.One.cycleToGradedPiece K n p ≫ (K.gradedPiece p).d n (n + 1) = 0 := sorry

/-- The cohomology class in `Hⁿ(grᵖ K)` of an element of `Z₁^p`. -/
@[stacks 012M "cohomology class of a first-page cycle representative"]
noncomputable def Page.One.cycleToHomology (K : FilteredComplex C) (n p : ℤ) :
    (Page.Representative.cycle K 1 n p : C) ⟶ (K.gradedPiece p).homology n :=
  (K.gradedPiece p).liftCycles (Page.One.cycleToGradedPiece K n p) (n + 1)
      (CochainComplex.next ℤ n) (Page.One.cycleToGradedPiece_comp_d K n p) ≫
    (K.gradedPiece p).homologyπ n

/-- Classes in `B₁^p = (Fᵖ Kⁿ ∩ d(Fᵖ Kⁿ⁻¹)) + Fᵖ⁺¹ Kⁿ` are graded-piece boundaries. -/
@[stacks 012M "first-page boundaries vanish in graded-piece cohomology"]
theorem Page.One.intersection_comp_cycleToHomology (K : FilteredComplex C) (n p : ℤ) :
    Subobject.ofLE (Page.Representative.boundary K 1 n p ⊓ Page.Representative.cycle K 1 n p)
        (Page.Representative.cycle K 1 n p) _root_.inf_le_right ≫
      Page.One.cycleToHomology K n p = 0 := sorry

/-- The canonical map `Z₁^p / B₁^p ⟶ Hⁿ(grᵖ K)` sending a first-page cycle representative to
its graded cohomology class. This is the identification `E₁^{p,q} = H^{p+q}(grᵖ K)` of
Stacks 012M on the explicit representatives. -/
@[stacks 012M "first explicit page is graded-piece cohomology"]
noncomputable def Page.One.quotientToHomology (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.quotient K 1 n p ⟶ (K.gradedPiece p).homology n :=
  Subobject.IntersectionQuotient.desc _ _ (Page.One.cycleToHomology K n p)
    (Page.One.intersection_comp_cycleToHomology K n p)

/-! ## Canonical passage from one page to the next -/

/-- A strict cycle for the next page is a cycle representative for the current page. -/
@[stacks 012M "successor strict cycles lie in the current cycle representative"]
theorem Page.Representative.successor_strictCycle_le_cycle
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.strictCycle K (r + 1) n p ≤
      Page.Representative.cycle K r n p := by
  apply le_trans (b := Page.Representative.strictCycle K r n p)
  · apply inf_le_inf_left
    apply (Subobject.pullback (K.d n (n + 1)).hom).monotone
    exact (K.X (n + 1)).filtration.stage_mono (by omega)
  · exact _root_.le_sup_left

/-- The current-page class of a strict successor-page cycle, expressed in a chosen
representative presentation. -/
@[stacks 012M "successor cycle class in the current page"]
noncomputable def Page.Presentation.successorCycleToPage
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (p q : ℤ) :
    (Page.Representative.strictCycle K (r + 1) (p + q) p : C) ⟶
      (E.page r).X (p, q) :=
  Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r (p + q) p) ≫
    Page.Representative.toQuotient K r (p + q) p ≫ (A.entryIso r p q).inv

/-- The differential of a supplied presentation is the fixed quotient differential. -/
theorem Page.Presentation.differential_transport
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    Page.Differential.transport K E A.pageIso r n p =
      Page.Representative.differential K r n p := by
  obtain ⟨h, hd⟩ := A.isRepresentation r n p
  letI := Page.Representative.strictToQuotient_epi K r n p
  apply (cancel_epi (Page.Representative.strictToQuotient K r n p)).1
  apply (cancel_mono (eqToHom (Page.Representative.quotient_succ K r n p))).1
  rw [Page.Representative.strictToQuotient_differential]
  simpa only [Category.assoc] using hd.trans
    (Page.Representative.strictD_quotient_succ K r n p h).symm

/-- The class of an enlarged cycle in the specified page entry. -/
def Page.Presentation.cycleToPage
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle K r n p : C) ⟶ (E.page r).X (p, n - p) :=
  Page.Representative.toQuotient K r n p ≫ (A.pageIso r n p).inv

instance Page.Presentation.cycleToPage_epi
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    Epi (A.cycleToPage r n p) := by
  letI : Epi (Page.Representative.toQuotient K r n p) := coequalizer.π_epi
  dsimp only [Page.Presentation.cycleToPage]
  infer_instance

/-- A page class vanishes precisely on its ambient boundary representative. -/
theorem Page.Presentation.cycleToPage_comp_eq_zero_iff
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K r n p : C)) :
    x ≫ A.cycleToPage r n p = 0 ↔
      (Page.Representative.boundary K r n p).Factors
        (x ≫ (Page.Representative.cycle K r n p).arrow) := by
  change x ≫ (Page.Representative.toQuotient K r n p ≫ (A.pageIso r n p).inv) = 0 ↔ _
  rw [← Category.assoc,
    ← (zero_comp : (0 : T ⟶ Page.Representative.quotient K r n p) ≫ (A.pageIso r n p).inv = 0),
    cancel_mono]
  exact ⟨Page.Representative.comp_toQuotient_factors_boundary K r n p x,
    Page.Representative.comp_toQuotient_eq_zero K r n p x⟩

/-- On representatives, the page-cycle kernel is precisely the next enlarged cycle. -/
theorem Page.Presentation.cycleToPage_factors_pageCycle_iff
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K r n p : C)) :
    (kernelSubobject ((E.page r).dFrom (p, n - p))).Factors (x ≫ A.cycleToPage r n p) ↔
      (Page.Representative.cycle K (r + 1) n p).Factors
        (x ≫ (Page.Representative.cycle K r n p).arrow) := by
  have hrel : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
      (p, n - p) (p + r, n + 1 - (p + r)) := by
    change (p, n - p) + ((r : ℤ), 1 - (r : ℤ)) = _
    ext <;> dsimp <;> omega
  rw [(E.page r).kernel_from_eq_kernel hrel, kernelSubobject_factors_iff]
  rw [← cancel_mono (A.pageIso r (n + 1) (p + r)).hom]
  simp only [Page.Presentation.cycleToPage, Category.assoc, zero_comp]
  change x ≫ Page.Representative.toQuotient K r n p ≫
    Page.Differential.transport K E A.pageIso r n p = 0 ↔ _
  rw [A.differential_transport]
  exact Page.Representative.comp_differential_eq_zero_iff K r n p x

set_option backward.isDefEq.respectTransparency false in
/-- Strict successor-page cycles give cycles of the current-page differential. This uses
the differential representation carried by the presentation. -/
@[stacks 012M "successor representative classes are current-page cycles"]
theorem Page.Presentation.successorCycleToPage_comp_d
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (p q : ℤ) (j : ℤ × ℤ) :
    A.successorCycleToPage r p q ≫ (E.page r).d (p, q) j = 0 := by
  have htotal (n p : ℤ) :
      (Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p) ≫
        Page.Representative.toQuotient K r n p ≫ (A.pageIso r n p).inv) ≫
        (E.page r).d (p, n - p) (p + r, n + 1 - (p + r)) = 0 := by
    apply (cancel_mono (A.pageIso r (n + 1) (p + r)).hom).1
    rw [zero_comp]
    simp only [Category.assoc]
    change Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p) ≫
      Page.Representative.toQuotient K r n p ≫
        Page.Differential.transport K E A.pageIso r n p = 0
    rw [A.differential_transport]
    exact Page.Representative.successor_comp_differential K r n p _
  by_cases hj : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel (p, q) j
  · have hj' : (p, q) + ((r : ℤ), 1 - (r : ℤ)) = j := hj
    have hfst := congrArg _root_.Prod.fst hj'
    have hsnd := congrArg _root_.Prod.snd hj'
    have heq : j = (p + r, p + q + 1 - (p + r)) := by
      ext <;> dsimp at hfst hsnd ⊢ <;> omega
    rw [heq]
    have H (q' : ℤ) (hq' : p + q - p = q') :
        (Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r (p + q) p) ≫
          Page.Representative.toQuotient K r (p + q) p ≫ (A.pageIso r (p + q) p).inv ≫
          eqToHom (congrArg (fun t : ℤ ↦ (E.page r).X (p, t)) hq')) ≫
          (E.page r).d (p, q') (p + r, p + q + 1 - (p + r)) = 0 := by
      subst q'
      simpa only [eqToHom_refl, Category.comp_id] using htotal (p + q) p
    simpa only [Page.Presentation.successorCycleToPage, Page.Presentation.entryIso,
      Iso.trans_inv, Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc] using
      H q (by omega)
  · rw [(E.page r).shape _ _ hj, comp_zero]

/-- The homology class on page `r` of a strict `(r+1)`-cycle. The map is constructed from
the inclusion of representatives, the supplied page comparison, and the canonical homology
projection; it does not select a comparison isomorphism from an existence assertion. -/
@[stacks 012M "successor cycle class in current-page homology"]
noncomputable def Page.Presentation.successorCycleToHomology
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (p q : ℤ) :
    (Page.Representative.strictCycle K (r + 1) (p + q) p : C) ⟶
      (E.page r).homology (p, q) :=
  (E.page r).liftCycles (A.successorCycleToPage r p q) _ rfl
      (A.successorCycleToPage_comp_d r p q _) ≫
    (E.page r).homologyπ (p, q)

/-- The whole successor representative gives a cycle on the current page. -/
theorem Page.Presentation.successorCycles_comp_dFrom
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    (Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)) ≫
      A.cycleToPage r n p) ≫ (E.page r).dFrom (p, n - p) = 0 := by
  apply (kernelSubobject_factors_iff _ _).mp
  apply (A.cycleToPage_factors_pageCycle_iff r n p _).mpr
  simpa only [Subobject.ofLE_arrow] using
    Subobject.factors_self (Page.Representative.cycle K (r + 1) n p)

/-- The fixed cycle lift of the enlarged successor representative. -/
def Page.Presentation.successorCyclesToCycles
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle K (r + 1) n p : C) ⟶ (E.page r).cycles (p, n - p) :=
  (E.page r).liftCycles
    (Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)) ≫
      A.cycleToPage r n p) _ rfl (A.successorCycles_comp_dFrom r n p)

@[reassoc (attr := simp)]
theorem Page.Presentation.successorCyclesToCycles_i
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    A.successorCyclesToCycles r n p ≫ (E.page r).iCycles (p, n - p) =
      Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)) ≫
        A.cycleToPage r n p := by
  exact HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The current-page class of a strict successor cycle in total-degree coordinates. -/
abbrev Page.Presentation.successorStrictClass
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    (Page.Representative.strictCycle K (r + 1) n p : C) ⟶ (E.page r).X (p, n - p) :=
  Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p) ≫
    Page.Representative.toQuotient K r n p ≫ (A.pageIso r n p).inv

/-- This total-degree strict class is killed by the outgoing differential. -/
theorem Page.Presentation.successorStrictClass_comp_dFrom
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (r : ℕ) (n p : ℤ) :
    A.successorStrictClass r n p ≫ (E.page r).dFrom (p, n - p) = 0 := by
  have hf := (A.cycleToPage_factors_pageCycle_iff r n p
    (Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p))).mpr
    (by
      simp only [Subobject.ofLE_arrow]
      exact Subobject.factors_of_le _ (Page.Representative.strictCycle_le_cycle K (r + 1) n p)
        (Subobject.factors_self _))
  have hz := (kernelSubobject_factors_iff _ _).mp hf
  simpa only [Page.Presentation.successorStrictClass, Page.Presentation.cycleToPage,
    Category.assoc] using hz

/-- A chosen association between a filtered complex and a cohomological spectral sequence. It
contains the all-page representative presentation and the zeroth-page graded-piece comparison,
and requires the initial comparisons and every passage from page homology to the next page
to agree with the canonical representative classes of Stacks 012M. -/
@[stacks 012M "spectral sequence associated to a filtered complex"]
structure Association (K : FilteredComplex C)
    (E : CohomologicalSpectralSequence C 0)
    extends Page.Presentation K E, Page.Zero.Comparison K E where
  /-- Under the presentation of the zeroth page, the column comparison identifies
  `E₀^{p,q}` with `grᵖ K^{p+q}` through the canonical map `grᵖ K^{p+q} ⟶ Z₀^{p,q}/B₀^{p,q}`. -/
  columnIso_inv_comp_entryIso : ∀ p q : ℤ,
    (columnIso p).inv.f q ≫
        (CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).hom ≫
        (toPresentation.entryIso 0 p q).hom =
      Page.Zero.gradedPieceToQuotient K (p + q) p
  /-- Under the presentation of the first page, the first-page comparison induced by the
  zeroth page is the canonical map `Z₁^{p,q}/B₁^{p,q} ⟶ H^{p+q}(grᵖ K)`. -/
  entryIso_comp_quotientToHomology : ∀ p q : ℤ,
    (toPresentation.entryIso 1 p q).hom ≫ Page.One.quotientToHomology K (p + q) p =
      (Page.One.iso toComparison p q).hom
  /-- The spectral-sequence structure map sends the homology class of a strict successor
  cycle to its class in the next explicit quotient. This fixes `E.iso` at every page relative
  to the same representative presentation, including the transition from page zero to one. -/
  successorCycleToHomology_comp_iso : ∀ (r : ℕ) (p q : ℤ),
    toPresentation.successorCycleToHomology r p q ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        (toPresentation.entryIso (r + 1) p q).hom =
      DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
        (K.d (p + q - 1) (p + q)) (K.d (p + q) (p + q + 1)) (r + 1) p

/-- The canonical first-page comparison carried by an association. This is the convenient
downstream form of its zeroth-page graded-piece comparison. -/
@[stacks 012M "first-page comparison from an association"]
noncomputable def Association.pageOneIso
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (p q : ℤ) :
    (E.page 1).X (p, q) ≅ (K.gradedPiece p).homology (p + q) :=
  Page.One.iso A.toComparison p q

/-- The specified first-page cover by enlarged filtered-complex cycle representatives. -/
def Association.firstPageCover
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) :
    (Page.Representative.cycle K 1 n p : C) ⟶
      ((SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)).page 1 :=
  A.toPresentation.cycleToPage 1 n p

instance Association.firstPageCover_epi
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) : Epi (A.firstPageCover n p) :=
  Page.Presentation.cycleToPage_epi A.toPresentation 1 n p

/-- In bidegree notation the first-page cover uses exactly the supplied `entryIso`. -/
theorem Association.firstPageCover_entry
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (p q : ℤ) :
    A.firstPageCover (p + q) p ≫
        eqToHom (congrArg (fun t : ℤ ↦ (E.page 1).X (p, t)) (add_sub_cancel_left p q)) =
      Page.Representative.toQuotient K 1 (p + q) p ≫
        (A.toPresentation.entryIso 1 p q).inv := by
  change (Page.Representative.toQuotient K 1 (p + q) p ≫ (A.pageIso 1 (p + q) p).inv) ≫
      eqToHom (congrArg (fun t : ℤ ↦ (E.page 1).X (p, t)) (add_sub_cancel_left p q)) = _
  simp only [Page.Presentation.entryIso, Iso.trans_inv, eqToIso.inv, Category.assoc]

/-- A first-page class is zero exactly when its ambient representative is a first-page boundary. -/
theorem Association.firstPageCover_comp_eq_zero_iff
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K 1 n p : C)) :
    x ≫ A.firstPageCover n p = 0 ↔
      (Page.Representative.boundary K 1 n p).Factors
        (x ≫ (Page.Representative.cycle K 1 n p).arrow) := by
  exact A.toPresentation.cycleToPage_comp_eq_zero_iff 1 n p x

set_option backward.isDefEq.respectTransparency false in
/-- The supplied strict-class coherence in total-degree coordinates. The point transports
are written explicitly before using the arithmetic equality, so no representative is changed. -/
theorem Association.successorStrictClass_comp_iso
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (r : ℕ) (n p : ℤ) :
    (E.page r).liftCycles (A.toPresentation.successorStrictClass r n p) _ rfl
        (A.toPresentation.successorStrictClass_comp_dFrom r n p) ≫
      (E.page r).homologyπ (p, n - p) ≫
      (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, n - p)).hom ≫
      (A.pageIso (r + 1) n p).hom = Page.Representative.strictToQuotient K (r + 1) n p := by
  have ht (m : ℤ) (hm : m = n) :
      ((E.page r).liftCycles
          (A.toPresentation.successorStrictClass r m p ≫
            eqToHom (congrArg (fun t : ℤ ↦ (E.page r).X (p, t - p)) hm)) _ rfl
          (by
            subst m
            simpa only [eqToHom_refl, Category.comp_id] using
              A.toPresentation.successorStrictClass_comp_dFrom r n p) ≫
        (E.page r).homologyπ (p, n - p) ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, n - p)).hom ≫
        eqToHom ((congrArg (fun t : ℤ ↦ (E.page (r + 1 : ℕ)).X (p, t - p)) hm).symm) ≫
        (A.pageIso (r + 1) m p).hom = Page.Representative.strictToQuotient K (r + 1) m p) ↔
      ((E.page r).liftCycles (A.toPresentation.successorStrictClass r n p) _ rfl
          (A.toPresentation.successorStrictClass_comp_dFrom r n p) ≫
        (E.page r).homologyπ (p, n - p) ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, n - p)).hom ≫
        (A.pageIso (r + 1) n p).hom = Page.Representative.strictToQuotient K (r + 1) n p) := by
    subst m
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply (ht (p + (n - p)) (by omega)).mp
  have h := A.successorCycleToHomology_comp_iso r p (n - p)
  simpa only [Page.Presentation.successorCycleToHomology,
    Page.Presentation.successorCycleToPage, Page.Presentation.entryIso,
    Page.Presentation.successorStrictClass, Iso.trans_inv, Iso.trans_hom,
    eqToIso.hom, eqToIso.inv, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Association coherence extends from strict cycles to the whole enlarged successor cycle.
The negligible summand is killed by both quotient projections. -/
theorem Association.successorCyclesToCycles_comp_iso
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (r : ℕ) (n p : ℤ) :
    A.toPresentation.successorCyclesToCycles r n p ≫ (E.page r).homologyπ (p, n - p) ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, n - p)).hom =
      A.toPresentation.cycleToPage (r + 1) n p := by
  apply (cancel_mono (A.pageIso (r + 1) n p).hom).1
  simp only [Page.Presentation.cycleToPage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply sub_eq_zero.mp
  apply Page.Representative.cycle_cancel_zero K (r + 1) n p
  · let i := Subobject.ofLE (Page.Representative.strictCycle K (r + 1) n p)
      (Page.Representative.cycle K (r + 1) n p)
      (Page.Representative.strictCycle_le_cycle K (r + 1) n p)
    have h := A.successorStrictClass_comp_iso r n p
    have hi : i ≫ A.toPresentation.successorCyclesToCycles r n p =
        (E.page r).liftCycles
          (Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p) ≫
            Page.Representative.toQuotient K r n p ≫ (A.pageIso r n p).inv)
          _ rfl (by
            have hf := (A.toPresentation.cycleToPage_factors_pageCycle_iff r n p
              (Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r n p))).mpr
              (by
                simp only [Subobject.ofLE_arrow]
                exact Subobject.factors_of_le _ _root_.le_sup_left (Subobject.factors_self _))
            have hz := (kernelSubobject_factors_iff _ _).mp hf
            simpa only [Page.Presentation.cycleToPage, Category.assoc] using hz) := by
      apply (cancel_mono ((E.page r).iCycles (p, n - p))).1
      simp only [Category.assoc, Page.Presentation.successorCyclesToCycles_i,
        HomologicalComplex.liftCycles_i, i, Subobject.ofLE_comp_ofLE_assoc,
        Page.Presentation.cycleToPage]
    change i ≫ (_ - _) = 0
    rw [Preadditive.comp_sub]
    have hq : i ≫ Page.Representative.toQuotient K (r + 1) n p =
        Page.Representative.strictToQuotient K (r + 1) n p :=
      (Page.Representative.strictToQuotient_eq K (r + 1) n p).symm
    simp only [← Category.assoc, hi]
    rw [hq]
    simpa only [Page.Presentation.successorStrictClass, Category.assoc] using sub_eq_zero.mpr h
  · let i := Subobject.ofLE ((K.X n).filtration.stage (p + 1))
      (Page.Representative.cycle K (r + 1) n p)
      (Page.Representative.nextStage_le_cycle K (r + 1) n p)
    have hcur : Subobject.ofLE ((K.X n).filtration.stage (p + 1))
        (Page.Representative.cycle K r n p) (Page.Representative.nextStage_le_cycle K r n p) ≫
        Page.Representative.toQuotient K r n p = 0 := by
      apply Page.Representative.comp_toQuotient_eq_zero
      simp only [Subobject.ofLE_arrow]
      exact Subobject.factors_of_le _ _root_.le_sup_right (Subobject.factors_self _)
    have hi : i ≫ A.toPresentation.successorCyclesToCycles r n p = 0 := by
      apply (cancel_mono ((E.page r).iCycles (p, n - p))).1
      simp only [Category.assoc, Page.Presentation.successorCyclesToCycles_i,
        i, Subobject.ofLE_comp_ofLE_assoc, Page.Presentation.cycleToPage, zero_comp]
      rw [← Category.assoc, hcur, zero_comp]
    have hnext : i ≫ Page.Representative.toQuotient K (r + 1) n p = 0 := by
      apply Page.Representative.comp_toQuotient_eq_zero
      simp only [i, Subobject.ofLE_arrow]
      exact Subobject.factors_of_le _ _root_.le_sup_right (Subobject.factors_self _)
    change i ≫ (_ - _) = 0
    rw [Preadditive.comp_sub]
    simp only [← Category.assoc, hi, hnext, zero_comp, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- A kernel-subobject lift of the enlarged successor class has the prescribed next-page class. -/
theorem Association.successorCycles_kernel_transition
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (r : ℕ) (n p : ℤ)
    (t : (Page.Representative.cycle K (r + 1) n p : C) ⟶
      (kernelSubobject ((E.page r).dFrom (p, n - p)) : C))
    (ht : t ≫ (kernelSubobject ((E.page r).dFrom (p, n - p))).arrow =
      Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)) ≫
        A.toPresentation.cycleToPage r n p) :
    t ≫ ShortComplex.Cycles.toHomology ((E.page r).sc (p, n - p)) ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, n - p)).hom =
      A.toPresentation.cycleToPage (r + 1) n p := by
  have hc : t ≫ ((E.page r).sc (p, n - p)).liftCycles
      (kernelSubobject (((E.page r).sc (p, n - p)).g)).arrow
      (kernelSubobject_arrow_comp _) = A.toPresentation.successorCyclesToCycles r n p := by
    change t ≫ (E.page r).liftCycles
      (kernelSubobject ((E.page r).dFrom (p, n - p))).arrow _ rfl
      (kernelSubobject_arrow_comp _) = A.toPresentation.successorCyclesToCycles r n p
    apply (cancel_mono ((E.page r).iCycles (p, n - p))).1
    simpa only [Category.assoc, HomologicalComplex.liftCycles_i,
      Page.Presentation.successorCyclesToCycles_i] using ht
  change t ≫ (_ ≫ (E.page r).homologyπ (p, n - p)) ≫ _ = _
  simp only [Category.assoc]
  rw [← Category.assoc, hc]
  exact A.successorCyclesToCycles_comp_iso r n p

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous identification of recursive cycles and their fixed page projections.
The second clause applies to every restriction with the specified ambient arrow, so the
induction never selects comparison data from an existence proposition. -/
theorem Association.firstPageCover_cycleStage
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (m : ℕ) :
    let P := (SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)
    (∀ {T : C} (x : T ⟶ (Page.Representative.cycle K 1 n p : C)),
      (P.cycleStage m).cycle.Factors (x ≫ A.firstPageCover n p) ↔
        (Page.Representative.cycle K (m + 1) n p).Factors
          (x ≫ (Page.Representative.cycle K 1 n p).arrow)) ∧
    (∀ (a : (Page.Representative.cycle K (m + 1) n p : C) ⟶ ((P.cycleStage m).cycle : C)),
      a ≫ (P.cycleStage m).cycle.arrow =
          Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (by omega)) ≫
            A.firstPageCover n p →
        a ≫ (P.cycleStage m).toPage = A.toPresentation.cycleToPage (m + 1) n p) := by
  let P := (SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)
  let Z₁ := Page.Representative.cycle K 1 n p
  let q := A.firstPageCover n p
  induction m with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro T x
        constructor
        · intro _
          exact Subobject.factors_comp_arrow x
        · intro _
          exact Subobject.top_factors _
      · intro a ha
        simpa only [HomologyPageTower.cycleStage, Subobject.ofLE_refl, Category.id_comp,
          Association.firstPageCover] using ha
  | succ m ih =>
      let S := P.cycleStage m
      let U := Page.Representative.cycle K (m + 1) n p
      let V := Page.Representative.cycle K (m + 1 + 1) n p
      let iU := Subobject.ofLE U Z₁ (Page.Representative.cycle_le_of_le K n p (by omega))
      let iV := Subobject.ofLE V U (Page.Representative.cycle_le_of_le K n p (Nat.le_succ _))
      have hU : S.cycle.Factors (iU ≫ q) := ih.1 iU |>.mpr (by
        change U.Factors (iU ≫ Z₁.arrow)
        simp only [iU, Subobject.ofLE_arrow]
        exact Subobject.factors_self U)
      let a := S.cycle.factorThru (iU ≫ q) hU
      have ha : a ≫ S.cycle.arrow = iU ≫ q := Subobject.factorThru_arrow _ _ _
      have hpage : a ≫ S.toPage = A.toPresentation.cycleToPage (m + 1) n p := ih.2 a ha
      have hnextle : S.nextCycle ≤ S.cycle :=
        Subobject.mk_le_of_comm S.pulledCycles.arrow rfl
      have hf {T : C} (x : T ⟶ (Z₁ : C)) (b : T ⟶ (U : C))
          (hb : b ≫ iU = x) :
          S.nextCycle.Factors (x ≫ q) ↔ V.Factors (x ≫ Z₁.arrow) := by
        have hsq : x ≫ q = (b ≫ a) ≫ S.cycle.arrow := by
          rw [Category.assoc, ha, ← Category.assoc, hb]
        calc
          _ ↔ ((Subobject.map S.cycle.arrow).obj S.pulledCycles).Factors
              ((b ≫ a) ≫ S.cycle.arrow) := by rw [hsq, S.nextCycle_eq_map]
          _ ↔ S.pulledCycles.Factors (b ≫ a) :=
            Subobject.map_factors_comp_iff _ _ _
          _ ↔ (P.pageCycle (HomologyPageTower.pageIndex m)).Factors
              ((b ≫ a) ≫ S.toPage) := pullback_factors_iff _ _ _
          _ ↔ V.Factors (b ≫ U.arrow) := by
            rw [Category.assoc, hpage]
            exact A.toPresentation.cycleToPage_factors_pageCycle_iff (m + 1) n p b
          _ ↔ V.Factors (x ≫ Z₁.arrow) := by
            rw [← hb, Category.assoc]
            simp only [iU, Subobject.ofLE_arrow]
      refine ⟨?_, ?_⟩
      · intro T x
        change S.nextCycle.Factors (x ≫ q) ↔ V.Factors (x ≫ Z₁.arrow)
        constructor
        · intro hx
          have hxU := ih.1 x |>.mp (Subobject.factors_of_le _ hnextle hx)
          let b := U.factorThru (x ≫ Z₁.arrow) hxU
          have hb : b ≫ iU = x := by
            apply (cancel_mono Z₁.arrow).1
            simp only [b, iU, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
          exact (hf x b hb).mp hx
        · intro hx
          have hxU := Subobject.factors_of_le _
            (Page.Representative.cycle_le_of_le K n p (Nat.le_succ (m + 1))) hx
          let b := U.factorThru (x ≫ Z₁.arrow) hxU
          have hb : b ≫ iU = x := by
            apply (cancel_mono Z₁.arrow).1
            simp only [b, iU, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
          exact (hf x b hb).mpr hx
      · intro a' ha'
        change (V : C) ⟶
          (Subobject.mk (((Subobject.pullback S.toPage).obj
            (P.pageCycle (HomologyPageTower.pageIndex m))).arrow ≫ S.cycle.arrow) : C) at a'
        change a' ≫ (Subobject.mk (((Subobject.pullback S.toPage).obj
            (P.pageCycle (HomologyPageTower.pageIndex m))).arrow ≫ S.cycle.arrow)).arrow =
          Subobject.ofLE V Z₁ (Page.Representative.cycle_le_of_le K n p (by omega)) ≫ q at ha'
        let e := Subobject.underlyingIso (((Subobject.pullback S.toPage).obj
          (P.pageCycle (HomologyPageTower.pageIndex m))).arrow ≫ S.cycle.arrow)
        let c := a' ≫ e.hom
        let t := c ≫ Subobject.pullbackπ S.toPage (P.pageCycle (HomologyPageTower.pageIndex m))
        have hc : c ≫ ((Subobject.pullback S.toPage).obj
            (P.pageCycle (HomologyPageTower.pageIndex m))).arrow = iV ≫ a := by
          apply (cancel_mono S.cycle.arrow).1
          simp only [c, e, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
          rw [ha', ha, ← Category.assoc]
          simp only [iV, iU, Subobject.ofLE_comp_ofLE]
        have ht : t ≫ (P.pageCycle (HomologyPageTower.pageIndex m)).arrow =
            iV ≫ A.toPresentation.cycleToPage (m + 1) n p := by
          simp only [t, Category.assoc]
          rw [(Subobject.isPullback S.toPage (P.pageCycle (HomologyPageTower.pageIndex m))).w,
            ← Category.assoc, hc, Category.assoc, hpage]
        change a' ≫ S.nextToPage = _
        have hnext := A.successorCycles_kernel_transition (m + 1) n p t ht
        change t ≫ P.toNext (HomologyPageTower.pageIndex m) =
          A.toPresentation.cycleToPage (m + 1 + 1) n p at hnext
        simpa only [HomologyPageTower.CycleStage.nextToPage,
          HomologyPageTower.CycleStage.pulledCycles, t, c, e, Category.assoc] using hnext

/-- The restriction of the fixed first-page projection to a recursive cycle stage. -/
def Association.cycleStageRestriction
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (m : ℕ) :
    (Page.Representative.cycle K (m + 1) n p : C) ⟶
      (((SpectralSequence.Page.One.ofZero E).homologyPageTower
        (p, n - p)).cycleStage m).cycle :=
  let i := Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (by omega : 1 ≤ m + 1))
  ((((SpectralSequence.Page.One.ofZero E).homologyPageTower
      (p, n - p)).cycleStage m).cycle).factorThru (i ≫ A.firstPageCover n p)
    ((A.firstPageCover_cycleStage n p m).1 i |>.mpr (by
      simp only [i, Subobject.ofLE_arrow]
      exact Subobject.factors_self _))

@[reassoc (attr := simp)]
theorem Association.cycleStageRestriction_arrow
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (m : ℕ) :
    A.cycleStageRestriction n p m ≫
        (((SpectralSequence.Page.One.ofZero E).homologyPageTower
          (p, n - p)).cycleStage m).cycle.arrow =
      Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (by omega : 1 ≤ m + 1)) ≫
        A.firstPageCover n p := by
  simp only [Association.cycleStageRestriction, Subobject.factorThru_arrow]

@[reassoc (attr := simp)]
theorem Association.cycleStageRestriction_toPage
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (m : ℕ) :
    A.cycleStageRestriction n p m ≫
        (((SpectralSequence.Page.One.ofZero E).homologyPageTower
          (p, n - p)).cycleStage m).toPage =
      A.toPresentation.cycleToPage (m + 1) n p :=
  (A.firstPageCover_cycleStage n p m).2 _ (A.cycleStageRestriction_arrow n p m)

set_option backward.isDefEq.respectTransparency false in
/-- Recursive boundary factorization is detected by the same first-page representative map. -/
theorem Association.firstPageCover_boundaryStage_factors_iff
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (m : ℕ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K 1 n p : C)) :
    (((SpectralSequence.Page.One.ofZero E).homologyPageTower
      (p, n - p)).boundaryStage m).Factors (x ≫ A.firstPageCover n p) ↔
      (Page.Representative.boundary K (m + 1) n p).Factors
        (x ≫ (Page.Representative.cycle K 1 n p).arrow) := by
  let P := (SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)
  let U := Page.Representative.cycle K (m + 1) n p
  let Z := Page.Representative.cycle K 1 n p
  let i := Subobject.ofLE U Z (Page.Representative.cycle_le_of_le K n p (by omega))
  let a := A.cycleStageRestriction n p m
  have hf (b : T ⟶ (U : C)) (hb : b ≫ i = x) :
      (P.boundaryStage m).Factors (x ≫ A.firstPageCover n p) ↔
        (Page.Representative.boundary K (m + 1) n p).Factors (x ≫ Z.arrow) := by
    have hs : x ≫ A.firstPageCover n p = (b ≫ a) ≫ (P.cycleStage m).cycle.arrow := by
      rw [Category.assoc, Association.cycleStageRestriction_arrow, ← Category.assoc, hb]
    calc
      _ ↔ (P.boundaryStage m).Factors ((b ≫ a) ≫ (P.cycleStage m).cycle.arrow) := by rw [hs]
      _ ↔ (b ≫ a) ≫ (P.cycleStage m).toPage = 0 :=
        (HomologyPageTower.cycleStage_toPage_comp_eq_zero_iff P m (b ≫ a)).symm
      _ ↔ b ≫ A.toPresentation.cycleToPage (m + 1) n p = 0 := by
        rw [Category.assoc, Association.cycleStageRestriction_toPage]
      _ ↔ (Page.Representative.boundary K (m + 1) n p).Factors (b ≫ U.arrow) :=
        A.toPresentation.cycleToPage_comp_eq_zero_iff (m + 1) n p b
      _ ↔ _ := by
        rw [← hb, Category.assoc]
        simp only [i, Subobject.ofLE_arrow]
  constructor
  · intro hx
    have hle : P.boundaryStage m ≤ (P.cycleStage m).cycle := by
      simpa only [HomologyPageTower.boundary, HomologyPageTower.cycle,
        HomologyPageTower.pageIndex, Nat.natPred_succPNat] using
        P.boundary_le_cycle (HomologyPageTower.pageIndex m)
    have hxU := (A.firstPageCover_cycleStage n p m).1 x |>.mp
      (Subobject.factors_of_le _ hle hx)
    let b := U.factorThru (x ≫ Z.arrow) hxU
    have hb : b ≫ i = x := by
      apply (cancel_mono Z.arrow).1
      simp only [b, i, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    exact (hf b hb).mp hx
  · intro hx
    have hxU := Subobject.factors_of_le _ (Page.Representative.boundary_le_cycle K (m + 1) n p) hx
    let b := U.factorThru (x ≫ Z.arrow) hxU
    have hb : b ≫ i = x := by
      apply (cancel_mono Z.arrow).1
      simp only [b, i, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    exact (hf b hb).mpr hx

/-- The recursive cycle on any positive page pulls back to its actual filtered-complex
cycle representative under the same first-page cover. -/
theorem Association.firstPageCover_preimage_cycle
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (r : ℕ+) :
    (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
        ((Subobject.pullback (A.firstPageCover n p)).obj
          (((SpectralSequence.Page.One.ofZero E).homologyPageTower
            (p, n - p)).cycle r)) = Page.Representative.cycle K r n p := by
  obtain ⟨m, rfl⟩ := Equiv.pnatEquivNat.symm.surjective r
  change (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
    ((Subobject.pullback (A.firstPageCover n p)).obj
      (((SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)).cycleStage m).cycle) =
    Page.Representative.cycle K (m + 1) n p
  apply Subobject.map_pullback_eq_of_factors _ _ _ _
    (Page.Representative.cycle_le_of_le K n p (by change 1 ≤ m + 1; omega))
  intro T x
  exact (A.firstPageCover_cycleStage n p m).1 x

/-- The recursive boundary on any positive page pulls back to its actual filtered-complex
boundary representative under the same first-page cover. -/
theorem Association.firstPageCover_preimage_boundary
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (n p : ℤ) (r : ℕ+) :
    (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
        ((Subobject.pullback (A.firstPageCover n p)).obj
          (((SpectralSequence.Page.One.ofZero E).homologyPageTower
            (p, n - p)).boundary r)) = Page.Representative.boundary K r n p := by
  obtain ⟨m, rfl⟩ := Equiv.pnatEquivNat.symm.surjective r
  change (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
    ((Subobject.pullback (A.firstPageCover n p)).obj
      (((SpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p)).boundaryStage m)) =
    Page.Representative.boundary K (m + 1) n p
  apply Subobject.map_pullback_eq_of_factors _ _ _ _
    (Page.Representative.boundary_le_cycle_of_pages K _ 1 n p)
  intro T x
  exact A.firstPageCover_boundaryStage_factors_iff n p m x

/-- A selected cohomological spectral sequence together with concrete association data for a
fixed filtered complex. Unlike `IsAssociated`, this is data and can therefore be passed to
constructions that need to retain the chosen sequence and its page comparisons. -/
@[stacks 012M "chosen spectral sequence associated to a filtered complex"]
structure AssociatedSpectralSequence (K : FilteredComplex C) where
  /-- The selected cohomological spectral sequence. -/
  sequence : CohomologicalSpectralSequence C 0
  /-- Concrete association data for the selected spectral sequence. -/
  association : Association K sequence

/-- Bundle specified association data with the spectral sequence to which it applies. -/
@[stacks 012M "chosen spectral sequence associated to a filtered complex"]
def Association.toAssociatedSpectralSequence
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) : AssociatedSpectralSequence K where
  sequence := E
  association := A

end FilteredComplex

/-- Stacks 012M: a cohomological spectral sequence is associated to a filtered complex when all
its entries are the explicit subquotients `Zᵣ^{p,q}/Bᵣ^{p,q}`, its differentials admit the
strict-cycle quotient representation of the filtered-complex differential, its zeroth page
is canonically the associated graded complex, and each structure isomorphism from page homology
to the next page preserves the strict-cycle representative classes. -/
@[stacks 012M "spectral sequence associated to a filtered complex"]
def FilteredComplex.IsAssociated (K : FilteredComplex C)
    (E : CohomologicalSpectralSequence C 0) : Prop :=
  Nonempty (FilteredComplex.Association K E)

namespace FilteredComplex

namespace AssociatedSpectralSequence

/-- The selected association data carried by an `AssociatedSpectralSequence` supplies the
corresponding representation-independent proposition. -/
@[stacks 012M "spectral sequence associated to a filtered complex"]
theorem isAssociated {K : FilteredComplex C} (S : AssociatedSpectralSequence K) :
    IsAssociated K S.sequence := sorry

end AssociatedSpectralSequence

/-- The association proposition implies the all-page representative property. -/
@[stacks 012M "association implies an all-page presentation"]
theorem IsAssociated.hasPresentation
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (h : IsAssociated K E) :
    Page.HasPresentation K E := sorry

/-- The association proposition implies the zeroth-page graded-piece property. -/
@[stacks 012M "association implies a graded zeroth page"]
theorem IsAssociated.isGradedPiece
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (h : IsAssociated K E) :
    Page.Zero.IsGradedPiece K E := sorry

/-- Every filtered complex admits a cohomological spectral sequence with the explicit `Zᵣ/Bᵣ`
pages, strict-cycle represented differentials, canonical initial comparisons, and coherent
structure isomorphisms on every page. -/
@[stacks 012M "existence of an associated spectral sequence"]
theorem IsAssociated.exists (K : FilteredComplex C) :
    ∃ E : CohomologicalSpectralSequence C 0, IsAssociated K E := sorry

/-- Every filtered complex admits a selected cohomological spectral sequence together with
concrete association data. The result is `Nonempty` because the selection is not canonical. -/
@[stacks 012M "chosen spectral sequence associated to a filtered complex"]
theorem AssociatedSpectralSequence.nonempty (K : FilteredComplex C) :
    Nonempty (AssociatedSpectralSequence K) := sorry

end FilteredComplex

end CategoryTheory
