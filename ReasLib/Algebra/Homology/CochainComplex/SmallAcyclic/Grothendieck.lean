module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.BoundedSubcomplex
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import ReasLib.Algebra.Homology.CochainComplex.SmallAcyclic.Termwise
public import ReasLib.CategoryTheory.Generator.CoproductCardinal
public import ReasLib.CategoryTheory.Abelian.SeparatorCoproduct.Refinement.Grothendieck
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.AcyclicReduction
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction.Core

public section

/-!
# Small Acyclic Complexes in Grothendieck Abelian Categories

Grothendieck abelian categories admit one cardinal controlling both nonzero small acyclic
subcomplexes and coproduct presentations of arbitrary acyclic complexes.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w v u

namespace CochainComplex.SmallAcyclic

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

section RelativeCompletion

open CategoryTheory.GrothendieckBoundedSubcomplex

variable {C} {M : CochainComplex C ℤ}

/-- The subobject of the subcomplex term in degree `i + 1` consisting of ambient boundaries. It is the image
of the pullback projection, not the whole cycle object of the ambient complex. -/
noncomputable def relativeBoundary (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    Subobject (S.X (i + 1) : C) :=
  imageSubobject (pullback.snd (M.d i (i + 1)) (S.X (i + 1)).arrow)

/-- Refine the canonical epimorphism onto exactly the relative boundaries to be filled.
The existence of this epimorphism uses only image factorization, not ambient acyclicity. -/
noncomputable def relativeBoundaryFamily {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    SeparatorEpi.Family.{w} G
      (factorThruImageSubobject (pullback.snd (M.d i (i + 1)) (S.X (i + 1)).arrow)) :=
  SeparatorEpi.Family.ofSeparator hG _

/-- The selected small preimages, before taking their subobject representative. -/
noncomputable def relativePreimageArrow {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    ((relativeBoundaryFamily hG S i).refinement : C) ⟶ M.X i :=
  (relativeBoundaryFamily hG S i).refinement.arrow ≫
    pullback.fst (M.d i (i + 1)) (S.X (i + 1)).arrow

/-- This is a subobject inclusion because the seed inclusion is monomorphic. -/
theorem relativePreimageArrow_mono {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    Mono (relativePreimageArrow hG S i) := mono_comp _ _

/-- The actual bounded subobject of ambient degree `i`. -/
noncomputable def relativePreimage {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) : Subobject (M.X i) :=
  @Subobject.mk _ _ _ _ (relativePreimageArrow hG S i)
    (relativePreimageArrow_mono hG S i)

/-- The explicit map from the small preimages onto the prescribed relative boundaries. -/
noncomputable def relativePreimageToBoundary {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    (relativePreimage hG S i : C) ⟶ (relativeBoundary S i : C) :=
  (@Subobject.underlyingIso _ _ _ _ (relativePreimageArrow hG S i)
    (relativePreimageArrow_mono hG S i)).hom ≫ (relativeBoundaryFamily hG S i).toTarget

/-- Every specified relative boundary acquires a preimage. -/
theorem relativePreimageToBoundary_epi {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    Epi (relativePreimageToBoundary hG S i) := by
  haveI := (relativeBoundaryFamily hG S i).epi_toTarget
  exact epi_comp _ _

/-- Compatibility of the filling map with the ambient differential and the seed inclusion. -/
theorem relativePreimage_comm {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    (relativePreimage hG S i).arrow ≫ M.d i (i + 1) =
      relativePreimageToBoundary hG S i ≫ (relativeBoundary S i).arrow ≫ (S.X (i + 1)).arrow := by
  have ha : relativePreimageArrow hG S i ≫ M.d i (i + 1) =
      (relativeBoundaryFamily hG S i).refinement.arrow ≫
        pullback.snd (M.d i (i + 1)) (S.X (i + 1)).arrow ≫ (S.X (i + 1)).arrow := by
    change ((relativeBoundaryFamily hG S i).refinement.arrow ≫
      pullback.fst (M.d i (i + 1)) (S.X (i + 1)).arrow) ≫ M.d i (i + 1) = _
    rw [Category.assoc, pullback.condition]
  change (@Subobject.mk _ _ _ _ (relativePreimageArrow hG S i)
    (relativePreimageArrow_mono hG S i)).arrow ≫ M.d i (i + 1) = _
  rw [← @Subobject.underlyingIso_hom_comp_eq_mk _ _ _ _ (relativePreimageArrow hG S i)
    (relativePreimageArrow_mono hG S i), Category.assoc, ha]
  simp only [relativePreimageToBoundary, SeparatorEpi.Family.toTarget, relativeBoundary,
    Category.assoc, imageSubobject_arrow_comp_assoc]

/-- Filling the relative boundaries of degree `i + 1` costs at most one growth operation
on the size of the seed term in degree `i + 1`. -/
theorem relativePreimage_cardinal_le {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    Subobject.smallCardinal.{w} (relativePreimage hG S i : C) ≤
      Subobject.smallCoproductCardinal G (Subobject.smallCardinal.{w} (S.X (i + 1) : C)) := by
  have h := (Subobject.cardinalMk_eq_of_iso
    (@Subobject.underlyingIso _ _ _ _ (relativePreimageArrow hG S i)
      (relativePreimageArrow_mono hG S i))).le.trans
        (relativeBoundaryFamily hG S i).cardinalMk_refinement_le
  change Cardinal.mk (Subobject (relativePreimage hG S i : C)) ≤
    Cardinal.mk (Subobject (∐ fun _ : Shrink.{w} (Subobject (relativeBoundary S i : C)) ↦ G)) at h
  rw [Subobject.cardinalMk_coprod_const_eq_coproductCardinal G
    (Subobject.smallCardinal.{w} (relativeBoundary S i : C))
    (I := Shrink.{w} (Subobject (relativeBoundary S i : C))) rfl] at h
  have hb : Subobject.smallCardinal.{w} (relativePreimage hG S i : C) ≤
      Subobject.smallCoproductCardinal G
        (Subobject.smallCardinal.{w} (relativeBoundary S i : C)) := by
    apply Cardinal.lift_le.{max u v}.mp
    simpa only [Subobject.smallCardinal, Subobject.smallCoproductCardinal,
      Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
        Cardinal.lift_le.{w}.mpr h
  exact hb.trans (Subobject.smallCoproductCardinal_mono G
    (Subobject.smallCardinal_le_of_mono (relativeBoundary S i).arrow))

/-- Enlarge the seed by all the selected preimages, then close under the differential. -/
noncomputable def relativeCompletionSeed {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) : Subobject (M.X i) :=
  S.X i ⊔ relativePreimage hG S i

/-- One relative homology completion step for an arbitrary subcomplex of any complex. -/
noncomputable def relativeCompletion {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) : HomologicalComplex.TermwiseSubcomplex M :=
  differentialClosure (relativeCompletionSeed hG S)

/-- The seed is contained in its relative completion. -/
theorem le_relativeCompletion {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    S.X i ≤ (relativeCompletion hG S).X i :=
  le_sup_left.trans (le_differentialClosureX (relativeCompletionSeed hG S) i)

/-- The canonical chain map from the old seed to the new subcomplex. -/
noncomputable def toRelativeCompletion {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) :
    S.complex ⟶ (relativeCompletion hG S).complex :=
  inclusionOfLE S _ (le_relativeCompletion hG S)

@[reassoc (attr := simp)]
theorem toRelativeCompletion_inclusion {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) :
    toRelativeCompletion hG S ≫ (relativeCompletion hG S).inclusion = S.inclusion :=
  inclusionOfLE_inclusion _ _ _

/-- The selected preimages embed in the completed complex. -/
noncomputable def relativePreimageInCompletion {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    (relativePreimage hG S i : C) ⟶ (relativeCompletion hG S).complex.X i :=
  Subobject.ofLE _ _ (le_sup_right.trans
    (le_differentialClosureX (relativeCompletionSeed hG S) i))

/-- The selected fillings have the specified differential inside the extension itself. -/
theorem relativePreimageInCompletion_d {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    relativePreimageInCompletion hG S i ≫ (relativeCompletion hG S).d i (i + 1) =
      relativePreimageToBoundary hG S i ≫ (relativeBoundary S i).arrow ≫
        (toRelativeCompletion hG S).f (i + 1) := by
  apply (cancel_mono ((relativeCompletion hG S).X (i + 1)).arrow).mp
  rw [Category.assoc, ← (relativeCompletion hG S).comm, ← Category.assoc]
  dsimp only [relativePreimageInCompletion, toRelativeCompletion, inclusionOfLE]
  rw [Subobject.ofLE_arrow, Category.assoc, Category.assoc, Subobject.ofLE_arrow,
    relativePreimage_comm]

/-- The budget for adjoining preimages in every degree, before differential closure. -/
noncomputable def relativeSeedBudget (G : C) (κ : ℤ → Cardinal.{w}) (i : ℤ) : Cardinal.{w} :=
  Subobject.smallCoproductCardinal G (κ i + Subobject.smallCoproductCardinal G (κ (i + 1)))

/-- The full one-step budget is a finite composition of the existing growth operation. -/
noncomputable def relativeCompletionBudget (G : C) (κ : ℤ → Cardinal.{w}) :
    ℤ → Cardinal.{w} :=
  differentialClosureBudget G (relativeSeedBudget G κ)

/-- Each enlarged seed term is controlled by the two adjacent old budgets. -/
theorem relativeCompletionSeed_cardinal_le {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (κ : ℤ → Cardinal.{w})
    (hS : ∀ i, Subobject.smallCardinal.{w} (S.X i : C) ≤ κ i) (i : ℤ) :
    Subobject.smallCardinal.{w} (relativeCompletionSeed hG S i : C) ≤
      relativeSeedBudget G κ i := by
  exact (smallCardinal_sup_le hG _ _).trans
    (Subobject.smallCoproductCardinal_mono G
      (add_le_add (hS i) ((relativePreimage_cardinal_le hG S i).trans
        (Subobject.smallCoproductCardinal_mono G (hS (i + 1))))))

/-- Every completion term has the stated growth bound, with no ambient size hypothesis. -/
theorem relativeCompletion_cardinal_le {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (κ : ℤ → Cardinal.{w})
    (hS : ∀ i, Subobject.smallCardinal.{w} (S.X i : C) ≤ κ i) (i : ℤ) :
    Subobject.smallCardinal.{w} ((relativeCompletion hG S).complex.X i) ≤
      relativeCompletionBudget G κ i :=
  differentialClosure_cardinal_le hG _ _ (relativeCompletionSeed_cardinal_le hG S κ hS) i

/-- Start the relative construction from arbitrary graded, possibly noncycle, seeds. -/
noncomputable def extendGradedSeed {G : C} (hG : IsSeparator G)
    (S : ∀ i : ℤ, Subobject (M.X i)) : HomologicalComplex.TermwiseSubcomplex M :=
  relativeCompletion hG (differentialClosure S)

/-- Original seed terms map into the extended complex by their specified inclusions. -/
noncomputable def toExtendedGradedSeed {G : C} (hG : IsSeparator G)
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) :
    (S i : C) ⟶ (extendGradedSeed hG S).complex.X i :=
  toDifferentialClosure S i ≫ (toRelativeCompletion hG (differentialClosure S)).f i

@[reassoc (attr := simp)]
theorem toExtendedGradedSeed_arrow {G : C} (hG : IsSeparator G)
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) :
    toExtendedGradedSeed hG S i ≫ (extendGradedSeed hG S).inclusion.f i = (S i).arrow := by
  have h := congrArg (fun f : (differentialClosure S).complex ⟶ M ↦ f.f i)
    (toRelativeCompletion_inclusion hG (differentialClosure S))
  change (toRelativeCompletion hG (differentialClosure S)).f i ≫
    (extendGradedSeed hG S).inclusion.f i = (differentialClosure S).inclusion.f i at h
  rw [toExtendedGradedSeed, Category.assoc, h, toDifferentialClosure_arrow]

/-- An arbitrary termwise bounded graded seed admits a bounded relative extension. -/
theorem extendGradedSeed_cardinal_le {G : C} (hG : IsSeparator G)
    (S : ∀ i : ℤ, Subobject (M.X i)) (κ : ℤ → Cardinal.{w})
    (hS : ∀ i, Subobject.smallCardinal.{w} (S i : C) ≤ κ i) (i : ℤ) :
    Subobject.smallCardinal.{w} ((extendGradedSeed hG S).complex.X i) ≤
      relativeCompletionBudget G (differentialClosureBudget G κ) i :=
  relativeCompletion_cardinal_le hG _ _ (differentialClosure_cardinal_le hG S κ hS) i

/-- Exactly the old cohomology classes that vanish in the ambient complex vanish in this
extension. This is a relative statement; no acyclicity or quasi-isomorphism is assumed. -/
theorem relativeCompletion_homology_kernel {G : C} (hG : IsSeparator G)
    (S : HomologicalComplex.TermwiseSubcomplex M) (i : ℤ) :
    kernelSubobject (HomologicalComplex.homologyMap (toRelativeCompletion hG S) i) =
      kernelSubobject (HomologicalComplex.homologyMap S.inclusion i) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
  let i : ℤ := j + 1
  let N := (relativeCompletion hG S).complex
  let f := toRelativeCompletion hG S
  have hf : f ≫ (relativeCompletion hG S).inclusion = S.inclusion :=
    toRelativeCompletion_inclusion hG S
  apply le_antisymm
  · rw [← hf, HomologicalComplex.homologyMap_comp]
    exact kernelSubobject_comp_le _ _
  · apply le_kernelSubobject
    let K := kernelSubobject (HomologicalComplex.homologyMap S.inclusion i)
    let P := pullback (S.complex.homologyπ i) K.arrow
    let a : P ⟶ S.complex.cycles i := pullback.fst _ _
    let b : P ⟶ (K : C) := pullback.snd _ _
    haveI : Epi b := inferInstanceAs (Epi (pullback.snd (S.complex.homologyπ i) K.arrow))
    have ha : a ≫ HomologicalComplex.cyclesMap S.inclusion i ≫ M.homologyπ i = 0 := by
      rw [← HomologicalComplex.homologyπ_naturality, ← Category.assoc]
      change (pullback.fst _ _ ≫ S.complex.homologyπ i) ≫ _ = 0
      rw [pullback.condition, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
    let k : P ⟶ kernel (M.homologyπ i) := kernel.lift _
      (a ≫ HomologicalComplex.cyclesMap S.inclusion i) (by simpa only [Category.assoc] using ha)
    let e : M.X j ⟶ kernel (M.homologyπ i) :=
      kernel.lift _ (M.toCycles j i) (M.toCycles_comp_homologyπ _ _)
    haveI : Epi e :=
      (ShortComplex.exact_of_g_is_cokernel
        (S := ShortComplex.mk (M.toCycles j i) (M.homologyπ i)
          (M.toCycles_comp_homologyπ _ _))
        (M.homologyIsCokernel j i (by dsimp [i]; simp))).epi_kernelLift
    let Q := pullback e k
    let q : Q ⟶ P := pullback.snd _ _
    haveI : Epi q := inferInstanceAs (Epi (pullback.snd e k))
    let x : Q ⟶ M.X j := pullback.fst _ _
    have hx : x ≫ M.d j i =
        (q ≫ a ≫ S.complex.iCycles i) ≫ (S.X i).arrow := by
      have h := congrArg (fun t ↦ t ≫ kernel.ι (M.homologyπ i) ≫ M.iCycles i)
        (pullback.condition (f := e) (g := k))
      simpa [e, k, x, q, Category.assoc, HomologicalComplex.toCycles_i,
        HomologicalComplex.cyclesMap_i,
        HomologicalComplex.TermwiseSubcomplex.inclusion_f] using h
    let p : Q ⟶ pullback (M.d j i) (S.X i).arrow :=
      pullback.lift x (q ≫ a ≫ S.complex.iCycles i) hx
    let r : Q ⟶ (relativeBoundary S j : C) := by
      exact
        p ≫ factorThruImageSubobject (pullback.snd (M.d j i) (S.X i).arrow)
    have hr : r ≫ (relativeBoundary S j).arrow =
        q ≫ a ≫ S.complex.iCycles i := by
      change (p ≫ factorThruImageSubobject
        (pullback.snd (M.d j i) (S.X i).arrow)) ≫
        (imageSubobject (pullback.snd (M.d j i) (S.X i).arrow)).arrow = _
      rw [Category.assoc, imageSubobject_arrow_comp]
      exact pullback.lift_snd _ _ _
    let t := relativePreimageToBoundary hG S j
    haveI : Epi t := relativePreimageToBoundary_epi hG S j
    let R := pullback t r
    let z : R ⟶ Q := pullback.snd _ _
    haveI : Epi z := inferInstanceAs (Epi (pullback.snd t r))
    let y : R ⟶ N.X j :=
      pullback.fst t r ≫ relativePreimageInCompletion hG S j
    have hy : y ≫ N.d j i =
        z ≫ q ≫ a ≫ HomologicalComplex.cyclesMap f i ≫ N.iCycles i := by
      have hd := relativePreimageInCompletion_d hG S j
      dsimp only [y, N]
      rw [HomologicalComplex.TermwiseSubcomplex.complex_d,
        Category.assoc, hd, ← Category.assoc, pullback.condition]
      rw [Category.assoc, ← Category.assoc r, hr]
      simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
      rfl
    have hz : z ≫ q ≫ a ≫ HomologicalComplex.cyclesMap f i ≫ N.homologyπ i = 0 := by
      have heq : z ≫ q ≫ a ≫ HomologicalComplex.cyclesMap f i =
          y ≫ N.toCycles j i := by
        apply (cancel_mono (N.iCycles i)).mp
        simpa only [Category.assoc, HomologicalComplex.toCycles_i] using hy.symm
      have h := congrArg (fun t ↦ t ≫ N.homologyπ i) heq
      simpa only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ,
        comp_zero] using h
    have hz' : z ≫ q ≫ b ≫ K.arrow ≫ HomologicalComplex.homologyMap f i = 0 := by
      rw [← HomologicalComplex.homologyπ_naturality] at hz
      simpa only [Category.assoc, a, b, pullback.condition_assoc] using hz
    exact zero_of_epi_comp b (zero_of_epi_comp q (zero_of_epi_comp z hz'))

end RelativeCompletion

private lemma exists_nonzero_cycle (M : CochainComplex C ℤ) (hM : M.Acyclic)
    (hne : ¬ IsZero M) :
    ∃ (i : ℤ) (f : CategoryTheory.separator C ⟶ M.X i),
      f ≠ 0 ∧ f ≫ M.d i (i + 1) = 0 := by
  classical
  by_contra! h
  have hd (i : ℤ) : M.d i (i + 1) = 0 := by
    apply (isSeparator_separator C).def
    intro g
    rw [comp_zero]
    by_contra hg
    exact h (i + 1) (g ≫ M.d i (i + 1)) hg (by
      rw [Category.assoc, M.d_comp_d, comp_zero])
  apply hne
  rw [IsZero.iff_id_eq_zero]
  ext i
  have hd' (a b : ℤ) : M.d a b = 0 := by
    by_cases hab : a + 1 = b
    · subst b
      exact hd a
    · exact M.shape _ _ hab
  have hi := ((M.exactAt_iff' (j := i) (i := i - 1) (k := i + 1)
    (by simp) (by simp)).mp (hM i)).isZero_X₂ (hd' _ _) (hd i)
  exact hi.eq_of_src _ _

private abbrev CycleStage (M : CochainComplex C ℤ) (i : ℤ) :=
  Σ X : Subobject (M.X i),
    {Z : Subobject (X : C) // Z.arrow ≫ X.arrow ≫ M.d i (i + 1) = 0}

variable {C}

/-- The ambient subobject of a cycle stage. -/
private def CycleStage.X {M : CochainComplex C ℤ} {i : ℤ}
    (T : CycleStage C M i) : Subobject (M.X i) := T.1

/-- The cycle subobject inside the ambient subobject of a cycle stage. -/
private def CycleStage.Z {M : CochainComplex C ℤ} {i : ℤ}
    (T : CycleStage C M i) : Subobject (T.X : C) := T.2.val

/-- The cycle inclusion followed by the ambient differential vanishes. -/
private theorem CycleStage.zero {M : CochainComplex C ℤ} {i : ℤ}
    (T : CycleStage C M i) : T.Z.arrow ≫ T.X.arrow ≫ M.d i (i + 1) = 0 :=
  T.2.property

/-- The image of a generator morphism annihilated by the differential forms a cycle stage
whose cycle subobject is the whole image. -/
private def CycleStage.seed {M : CochainComplex C ℤ} {i : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X i) (hf : f ≫ M.d i (i + 1) = 0) :
    CycleStage C M i :=
  ⟨imageSubobject f, ⊤, by
    rw [← Category.assoc, Category.assoc, imageSubobject_arrow_comp_eq_zero hf, comp_zero]⟩

private def cycleLift {M : CochainComplex C ℤ} {i : ℤ} (T : CycleStage C M i) :
    (T.Z : C) ⟶ kernel (M.d i (i + 1)) :=
  kernel.lift _ (T.Z.arrow ≫ T.X.arrow) (by simpa only [Category.assoc] using T.zero)

private lemma cycleLift_mono {M : CochainComplex C ℤ} {i : ℤ}
    (T : CycleStage C M i) : Mono (cycleLift T) :=
  mono_of_mono_fac (kernel.lift_ι _ _ _)

private def ambientToCycles (M : CochainComplex C ℤ) (i : ℤ) :
    M.X (i - 1) ⟶ kernel (M.d i (i + 1)) :=
  kernel.lift _ (M.d (i - 1) i) (M.d_comp_d _ _ _)

private lemma ambientToCycles_epi {M : CochainComplex C ℤ} (hM : M.Acyclic) (i : ℤ) :
    Epi (ambientToCycles M i) :=
  ((M.exactAt_iff' (j := i) (i := i - 1) (k := i + 1)
    (by simp) (by simp)).mp (hM i)).epi_kernelLift

private def refinementFamily {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) :
    SeparatorEpi.Family (CategoryTheory.separator C)
      (pullback.snd (ambientToCycles M i) (cycleLift T)) := by
  -- Local instance justification (proof-local temporary data): Acyclicity makes this ambient-to-cycles arrow epic, allowing the separator-family construction on its pullback.
  haveI := ambientToCycles_epi hM i
  exact SeparatorEpi.Family.ofSeparator (isSeparator_separator C) _

private def lowerArrow {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) :
    ((refinementFamily hM T).refinement : C) ⟶ M.X (i - 1) :=
  (refinementFamily hM T).refinement.arrow ≫
    pullback.fst (ambientToCycles M i) (cycleLift T)

private lemma lowerArrow_mono {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : Mono (lowerArrow hM T) := by
  -- Local instance justification (proof-local temporary data): The fixed cycle inclusion is monomorphic, so the projection from its pullback is monomorphic.
  haveI := cycleLift_mono T
  exact mono_comp _ _

private def lowerX {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : Subobject (M.X (i - 1)) :=
  @Subobject.mk _ _ _ _ (lowerArrow hM T) (lowerArrow_mono hM T)

private def lowerIso {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) :
    (lowerX hM T : C) ≅ ((refinementFamily hM T).refinement : C) :=
  @Subobject.underlyingIso _ _ _ _ (lowerArrow hM T) (lowerArrow_mono hM T)

private def lowerToCycles {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : (lowerX hM T : C) ⟶ (T.Z : C) :=
  (lowerIso hM T).hom ≫ (refinementFamily hM T).toTarget

private lemma lowerToCycles_epi {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : Epi (lowerToCycles hM T) := by
  -- Local instance justification (proof-local temporary data): The ambient-to-cycles map is epic, as required by this refinement family’s epi_toTarget theorem.
  haveI := ambientToCycles_epi hM i
  -- Local instance justification (proof-local temporary data): The explicit refinement epimorphism is composed with lowerIso to obtain the displayed lower-stage epimorphism.
  haveI := (refinementFamily hM T).epi_toTarget
  exact epi_comp _ _

private def lowerDifferential {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : (lowerX hM T : C) ⟶ (T.X : C) :=
  lowerToCycles hM T ≫ T.Z.arrow

private lemma lower_comm {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) :
    (lowerX hM T).arrow ≫ M.d (i - 1) i = lowerDifferential hM T ≫ T.X.arrow := by
  change (@Subobject.mk _ _ _ _ (lowerArrow hM T) (lowerArrow_mono hM T)).arrow ≫
    M.d (i - 1) i = _
  rw [← @Subobject.underlyingIso_hom_comp_eq_mk _ _ _ _ (lowerArrow hM T)
    (lowerArrow_mono hM T)]
  dsimp only [lowerArrow, lowerDifferential, lowerToCycles,
    SeparatorEpi.Family.toTarget]
  simp only [Category.assoc]
  rw [← kernel.lift_ι (M.d i (i + 1)) (M.d (i - 1) i)]
  change (lowerIso hM T).hom ≫ (refinementFamily hM T).refinement.arrow ≫
    pullback.fst _ _ ≫ ambientToCycles M i ≫ kernel.ι _ = _
  rw [pullback.condition_assoc]
  simp only [cycleLift, kernel.lift_ι, Category.assoc]

/-- A cycle stage in an acyclic complex determines a preceding stage whose object lifts
the given cycles and whose cycle subobject is the kernel of the induced differential. -/
private def CycleStage.lower {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) : CycleStage C M (i - 1) :=
  ⟨lowerX hM T, kernelSubobject (lowerDifferential hM T), by
    have hi : i - 1 + 1 = i := by omega
    rw [hi, lower_comm hM T, ← Category.assoc,
      kernelSubobject_arrow_comp, zero_comp]⟩

private def zeroStage (M : CochainComplex C ℤ) (i : ℤ) : CycleStage C M i :=
  ⟨⊥, ⊤, by simp⟩

private def stages {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) : CycleStage C M i :=
  i.inductionOn' n (CycleStage.seed f hf) (fun j _ _ ↦ zeroStage M (j + 1))
    (fun _ _ T ↦ CycleStage.lower hM T)

private lemma stages_top {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0) :
    stages hM f hf n = CycleStage.seed f hf :=
  Int.inductionOn'_self ..

private lemma stages_lower {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : i ≤ n) :
    stages hM f hf (i - 1) = CycleStage.lower hM (stages hM f hf i) :=
  Int.inductionOn'_sub_one hi

private lemma stages_above {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : n < i) : stages hM f hf i = zeroStage M i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
  exact Int.inductionOn'_add_one (by omega)

private lemma stages_cycles {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : n ≤ i) :
    (stages hM f hf i).Z = ⊤ := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [stages_top]; rfl
  · rw [stages_above hM f hf i hi]; rfl

private lemma stage_d_factors {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i j : ℤ) :
    (stages hM f hf j).X.Factors ((stages hM f hf i).X.arrow ≫ M.d i j) := by
  by_cases hij : i + 1 = j
  · by_cases hi : j ≤ n
    · have he : i = j - 1 := by omega
      subst i
      rw [stages_lower hM f hf j hi]
      exact (Subobject.factors_iff _ _).mpr
        ⟨lowerDifferential hM (stages hM f hf j), (lower_comm hM _).symm⟩
    · subst j
      have hzero : (stages hM f hf i).X.arrow ≫ M.d i (i + 1) = 0 := by
        have ht := (stages hM f hf i).zero
        rw [stages_cycles hM f hf i (by omega)] at ht
        exact zero_of_epi_comp _ ht
      rw [hzero]
      exact (Subobject.factors_iff _ _).mpr ⟨0, zero_comp⟩
  · rw [M.shape i j hij, comp_zero]
    exact (Subobject.factors_iff _ _).mpr ⟨0, zero_comp⟩

private def termwise {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0) :
    HomologicalComplex.TermwiseSubcomplex M where
  X i := (stages hM f hf i).X
  d i j := (stages hM f hf j).X.factorThru
    ((stages hM f hf i).X.arrow ≫ M.d i j) (stage_d_factors hM f hf i j)
  comm i j := (Subobject.factorThru_arrow _ _ _).symm

private lemma termwise_d_lower {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : i ≤ n) :
    (termwise hM f hf).d (i - 1) i =
      eqToHom (congrArg (fun T : CycleStage C M (i - 1) ↦ (T.X : C))
        (stages_lower hM f hf i hi)) ≫ lowerDifferential hM (stages hM f hf i) := by
  apply (cancel_mono (stages hM f hf i).X.arrow).mp
  dsimp only [termwise]
  rw [Subobject.factorThru_arrow, Category.assoc, ← lower_comm, ← Category.assoc]
  exact (congrArg (fun a ↦ a ≫ M.d (i - 1) i)
    (Subobject.arrow_congr _ _ (congrArg CycleStage.X (stages_lower hM f hf i hi)))).symm

private lemma termwise_d_zero {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : n ≤ i) : (termwise hM f hf).d i (i + 1) = 0 := by
  apply (cancel_mono ((termwise hM f hf).X (i + 1)).arrow).mp
  rw [zero_comp, ← (termwise hM f hf).comm]
  have ht := (stages hM f hf i).zero
  rw [stages_cycles hM f hf i hi] at ht
  exact zero_of_epi_comp _ ht

private lemma termwise_kernel {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i j : ℤ) (hij : i + 1 = j) :
    (stages hM f hf i).Z = kernelSubobject ((termwise hM f hf).d i j) := by
  by_cases hj : j ≤ n
  · have he : i = j - 1 := by omega
    subst i
    have hk : kernelSubobject
        (((termwise hM f hf).X (j - 1)).arrow ≫ M.d (j - 1) j) =
        kernelSubobject ((termwise hM f hf).d (j - 1) j) := by
      apply le_antisymm
      · apply le_kernelSubobject
        apply zero_of_comp_mono ((termwise hM f hf).X j).arrow
        rw [Category.assoc, ← (termwise hM f hf).comm, kernelSubobject_arrow_comp]
      · apply le_kernelSubobject
        rw [(termwise hM f hf).comm, ← Category.assoc,
          kernelSubobject_arrow_comp, zero_comp]
    apply Eq.trans ?_ hk
    change (stages hM f hf (j - 1)).Z =
      kernelSubobject ((stages hM f hf (j - 1)).X.arrow ≫ M.d (j - 1) j)
    rw [stages_lower hM f hf j hj]
    dsimp only [CycleStage.lower, CycleStage.X, CycleStage.Z]
    apply le_antisymm
    · apply le_kernelSubobject
      rw [lower_comm, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    · apply le_kernelSubobject
      apply zero_of_comp_mono (stages hM f hf j).X.arrow
      rw [Category.assoc, ← lower_comm, kernelSubobject_arrow_comp]
  · subst j
    rw [termwise_d_zero hM f hf i (by omega), kernelSubobject_zero,
      stages_cycles hM f hf i (by omega)]

private lemma termwise_exact {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) :
    imageSubobject ((termwise hM f hf).d (i - 1) i) =
      kernelSubobject ((termwise hM f hf).d i (i + 1)) := by
  rw [← termwise_kernel hM f hf i (i + 1) rfl]
  by_cases hi : i ≤ n
  · rw [termwise_d_lower hM f hf i hi, imageSubobject_iso_comp]
    change imageSubobject (lowerToCycles hM (stages hM f hf i) ≫
      (stages hM f hf i).Z.arrow) = _
    -- Local instance justification (proof-local temporary data): This lower-stage arrow is epic onto the cycle subobject, permitting the image-of-composite calculation.
    haveI := lowerToCycles_epi hM (stages hM f hf i)
    rw [imageSubobject_comp_eq_of_epi_left, imageSubobject_mono, Subobject.mk_arrow]
  · have hz : IsZero ((termwise hM f hf).X i : C) := by
      change IsZero ((stages hM f hf i).X : C)
      rw [stages_above hM f hf i (by omega)]
      exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
    -- Local instance justification (proof-local temporary data): This differential has a zero target and is therefore epic, so its image is the top subobject of that term.
    haveI := hz.epi ((termwise hM f hf).d (i - 1) i)
    rw [imageSubobject_eq_top_of_epi, stages_cycles hM f hf i (by omega)]

private lemma smallCardinal_le_of_mono {A B : C} (f : A ⟶ B) [Mono f] :
    Subobject.smallCardinal.{w} A ≤ Subobject.smallCardinal.{w} B := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (Subobject.cardinalMk_le_of_mono f)

private lemma lower_cardinal {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {i : ℤ} (T : CycleStage C M i) :
    Subobject.smallCardinal.{w} (lowerX hM T : C) ≤
      KInjectiveResolution.Construction.growth C (Subobject.smallCardinal.{w} (T.X : C)) := by
  have hr := (refinementFamily hM T).cardinalMk_refinement_le
  rw [SeparatorEpi.familyBound,
    Subobject.cardinalMk_coprod_const_eq_coproductCardinal
      (CategoryTheory.separator C) (Subobject.smallCardinal.{w} (T.Z : C)) rfl] at hr
  have h := (Subobject.cardinalMk_eq_of_iso (lowerIso hM T)).le.trans hr
  have hm := Subobject.coproductCardinal_mono (CategoryTheory.separator C)
    (smallCardinal_le_of_mono T.Z.arrow)
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [KInjectiveResolution.Construction.growth,
    KInjectiveResolution.Construction.generatorCopies,
    KInjectiveResolution.Construction.generator, Subobject.smallCardinal,
    Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr (h.trans hm)

private lemma growth_mono {κ μ : Cardinal.{w}} (h : κ ≤ μ) :
    KInjectiveResolution.Construction.growth C κ ≤
      KInjectiveResolution.Construction.growth C μ := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [KInjectiveResolution.Construction.growth,
    KInjectiveResolution.Construction.generatorCopies,
    KInjectiveResolution.Construction.generator, Subobject.smallCardinal,
    Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr (Subobject.coproductCardinal_mono (CategoryTheory.separator C) h)

private lemma stages_cardinal {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0)
    (i : ℤ) (hi : i ≤ n) :
    Subobject.smallCardinal.{w} ((stages hM f hf i).X : C) ≤
      KInjectiveResolution.Construction.cardinalStage C (n - i).toNat := by
  refine Int.leInductionDown (m := n) ?_ ?_ i hi
  · rw [stages_top, sub_self, Int.toNat_zero]
    change Subobject.smallCardinal.{w} (imageSubobject f : C) ≤
      Subobject.smallCardinal.{w} (CategoryTheory.separator C)
    apply Cardinal.lift_le.{max u v}.mp
    simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr (Subobject.cardinalMk_image_le f)
  · intro j hj ih
    rw [stages_lower hM f hf j hj]
    change Subobject.smallCardinal.{w} (lowerX hM (stages hM f hf j) : C) ≤ _
    have he : (n - (j - 1)).toNat = (n - j).toNat + 1 := by omega
    rw [he, KInjectiveResolution.Construction.cardinalStage]
    exact (lower_cardinal hM _).trans (growth_mono ih)

private lemma termwise_boundedBy {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hf : f ≫ M.d n (n + 1) = 0) :
    BoundedBy (KInjectiveResolution.Construction.bound C) (termwise hM f hf).complex := by
  refine BoundedBy.ofTermwise _ _ n ?_ (termwise_exact hM f hf) ?_
  · intro i hi
    change IsZero ((stages hM f hf i).X : C)
    rw [stages_above hM f hf i hi]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  · intro i
    have hb : Subobject.smallCardinal.{w} ((stages hM f hf i).X : C) ≤
        KInjectiveResolution.Construction.bound C := by
      by_cases hi : i ≤ n
      · exact (stages_cardinal hM f hf i hi).trans
          ((Cardinal.le_sum (KInjectiveResolution.Construction.cardinalStage C) _).trans
            (le_add_left le_rfl))
      · have hz : IsZero ((stages hM f hf i).X : C) := by
          rw [stages_above hM f hf i (by omega)]
          exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
        have hm := @smallCardinal_le_of_mono _ _ _ _ _ (CategoryTheory.separator C)
          (0 : ((stages hM f hf i).X : C) ⟶ CategoryTheory.separator C) (hz.mono _)
        have h0 : Subobject.smallCardinal.{w} (CategoryTheory.separator C) ≤
            Cardinal.sum (KInjectiveResolution.Construction.cardinalStage C) := by
          simpa only [KInjectiveResolution.Construction.cardinalStage,
            KInjectiveResolution.Construction.generator] using
              Cardinal.le_sum (KInjectiveResolution.Construction.cardinalStage C) 0
        exact hm.trans (h0.trans (le_add_left le_rfl))
    change Cardinal.lift.{w} (Cardinal.mk (Subobject ((stages hM f hf i).X : C))) ≤ _
    simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{max u v}.mpr hb

private lemma termwise_not_isZero {M : CochainComplex C ℤ} (hM : M.Acyclic) {n : ℤ}
    (f : CategoryTheory.separator C ⟶ M.X n) (hfn : f ≠ 0)
    (hf : f ≫ M.d n (n + 1) = 0) : ¬ IsZero (termwise hM f hf).complex := by
  intro hz
  apply hfn
  have ht := (HomologicalComplex.eval C (.up ℤ) n).map_isZero hz
  change IsZero ((stages hM f hf n).X : C) at ht
  rw [stages_top] at ht
  rw [← imageSubobject_arrow_comp f, ht.eq_of_tgt (factorThruImageSubobject f) 0, zero_comp]

variable (C)

/-- The generator images and their recursively refined inverse images of kernels supply
nonzero bounded-above acyclic subcomplexes at the explicit countable cardinal bound. -/
def subcomplexSupplyOfGenerator :
    SubcomplexSupply C (KInjectiveResolution.Construction.bound C) := by
  classical
  exact {
  sub M hM hne :=
    let seed := exists_nonzero_cycle C M hM hne
    (termwise hM seed.choose_spec.choose seed.choose_spec.choose_spec.2).toSubobject
  not_isZero M hM hne := by
    let seed := exists_nonzero_cycle C M hM hne
    exact fun hz ↦ termwise_not_isZero hM seed.choose_spec.choose
      seed.choose_spec.choose_spec.1 seed.choose_spec.choose_spec.2
        ((termwise hM seed.choose_spec.choose seed.choose_spec.choose_spec.2).underlyingIso.isZero_iff.mp hz)
  boundedBy M hM hne := by
    let seed := exists_nonzero_cycle C M hM hne
    exact (termwise_boundedBy hM seed.choose_spec.choose seed.choose_spec.choose_spec.2).of_iso
      (termwise hM seed.choose_spec.choose seed.choose_spec.choose_spec.2).underlyingIso.symm }


/-- One cardinal uniformly controls nonzero small acyclic subcomplexes and
coproduct presentations of acyclic cochain complexes in a Grothendieck abelian category. The
chosen bound lives in a successor universe; the predicates it satisfies accept bounds in any
universe. -/
@[stacks 079K "uniform cardinal"]
theorem exists_bound :
    ∃ kappa : Cardinal.{max u v + 1},
      IsUniformBound C kappa := sorry

/-- The uniform small-acyclic-subcomplex consequence of `exists_bound`. -/
theorem exists_subcomplex_bound :
    ∃ kappa : Cardinal.{max u v + 1}, HasSubcomplexes C kappa := sorry

/-- The uniform acyclic coproduct-presentation consequence of `exists_bound`. -/
theorem exists_coproduct_presentation_bound :
    ∃ kappa : Cardinal.{max u v + 1}, HasCoproductPresentations C kappa := sorry

end CochainComplex.SmallAcyclic

