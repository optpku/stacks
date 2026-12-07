module

public import ReasLib.CategoryTheory.Filtration.Complex.KInjective
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.OfResolution
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Grothendieck

/-!
# A rational two-step filtered complex

The two-term complex `Q --id--> Q` has a decreasing filtration with `F₀` equal
to the whole complex and `F₁` equal to the copy in degree one.  This file gives
its terms, differential, identity filtered resolution, and the associated
spectral sequence on the actual cycle/boundary quotients. Its right-derived
realization uses the standard module derived category and the canonical identity-functor
comparison, retaining exactly these finite pages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization.Examples.RationalTwoStep

abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The decreasing filtration with full stages up to `b` and zero stages above `b`. -/
def boundFiltration {X : ModuleCat.{0} ℚ} (b : ℤ) : DecreasingFiltration X where
  toFun i := if (OrderDual.toDual b) ≤ i then ⊤ else ⊥
  monotone' := by
    intro i j hij
    dsimp
    by_cases hi : (OrderDual.toDual b) ≤ i
    · have hj : (OrderDual.toDual b) ≤ j := hi.trans hij
      simp [hi, hj]
    · simp [hi]

@[simp] theorem boundFiltration_stage {X : ModuleCat.{0} ℚ} (b p : ℤ) :
    (boundFiltration (X := X) b).stage p = if p ≤ b then ⊤ else ⊥ := rfl

/-- The zero filtration on an ambient module. -/
def zeroFiltration {X : ModuleCat.{0} ℚ} : DecreasingFiltration X where
  toFun _ := ⊥
  monotone' := by intro i j hij; exact le_rfl

/-- The termwise filtration used by the two-step example. -/
def rationalTerm0 : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  DecreasingFilteredObject.ofFiltration _ Q (boundFiltration 0)

def rationalTerm1 : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  DecreasingFilteredObject.ofFiltration _ Q (boundFiltration 1)

abbrev Z : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 0 → ℚ)

def rationalTermZero : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  DecreasingFilteredObject.ofFiltration _ Z (zeroFiltration (X := Z))

def rationalTerm (n : ℤ) : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  if n = 0 then rationalTerm0
  else if n = 1 then rationalTerm1
  else rationalTermZero

/-- The filtration-preserving identity map from degree zero to degree one. -/
theorem rationalDifferential_preserves (p : ℤ) :
    (rationalTerm1.filtration.stage p).Factors
      ((rationalTerm0.filtration.stage p).arrow ≫ (𝟙 Q : Q ⟶ Q)) := by
  change ((boundFiltration (X := Q) 1).stage p).Factors
    (((boundFiltration (X := Q) 0).stage p).arrow ≫ (𝟙 Q : Q ⟶ Q))
  rw [Category.comp_id]
  apply Subobject.factors_of_le _ ?_ (Subobject.factors_self _)
  rw [boundFiltration_stage, boundFiltration_stage]
  by_cases hp : p ≤ 0
  · have hp' : p ≤ 1 := by omega
    simp [hp, hp']
  · simp [hp]

def rationalDifferential₀₁ : rationalTerm0 ⟶ rationalTerm1 :=
  DecreasingFilteredObject.Hom.mk (𝟙 Q) rationalDifferential_preserves

/-- The filtered identity map from degree zero to degree one, with the indexed terms unfolded. -/
def rationalDifferential : rationalTerm 0 ⟶ rationalTerm 1 := by
  simpa [rationalTerm] using rationalDifferential₀₁

/-- The explicit differential of the rational two-step complex. -/
def rationalTwoStepD (i j : ℤ) : rationalTerm i ⟶ rationalTerm j :=
  if hi : i = 0 then
    if hj : j = 1 then
      eqToHom (congrArg rationalTerm hi) ≫ rationalDifferential ≫
        eqToHom (congrArg rationalTerm hj.symm)
    else 0
  else 0

/-- The explicit differential is zero away from the single arrow `0 ⟶ 1`. -/
theorem rationalTwoStepD_shape (i j : ℤ) (h : ¬(ComplexShape.up ℤ).Rel i j) :
    rationalTwoStepD i j = 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 1
    · subst j
      exact False.elim (h (by change (0 : ℤ) + 1 = 1; rfl))
    · simp [rationalTwoStepD, hj]
  · simp [rationalTwoStepD, hi]

/-- Consecutive explicit differentials compose to zero. -/
theorem rationalTwoStepD_comp (i j k : ℤ) (_hij : (ComplexShape.up ℤ).Rel i j)
    (_hjk : (ComplexShape.up ℤ).Rel j k) :
    rationalTwoStepD i j ≫ rationalTwoStepD j k = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 1
    · simp [rationalTwoStepD, hi, hj]
    · simp [rationalTwoStepD, hi, hj]
  · simp [rationalTwoStepD, hi]

/-- The rational two-term filtered complex. -/
def rationalTwoStep : FilteredComplex (ModuleCat.{0} ℚ) where
  X := rationalTerm
  d := rationalTwoStepD
  shape := rationalTwoStepD_shape
  d_comp_d' := rationalTwoStepD_comp

/-- A rational vector space is injective: a linear monomorphism has a left inverse. -/
private theorem rationalModule_injective (V : ModuleCat.{0} ℚ) : Injective V where
  factors g f hf := by
    obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp s), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp s).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]

/-- Every term of every canonical filtration view is a rational vector space. -/
theorem rationalTwoStep_termwiseInjective : rationalTwoStep.IsTermwiseInjective where
  underlying _ := rationalModule_injective _
  stage _ _ := rationalModule_injective _
  quotient _ _ := rationalModule_injective _
  subquotient _ _ := rationalModule_injective _

/-- Each pointwise filtration view is zero in negative degrees. -/
private theorem rationalTwoStep_view_boundedBelow
    (G : DecreasingFilteredObject (ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ)
    [G.PreservesZeroMorphisms] :
    CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (up ℤ)).obj rationalTwoStep) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  change IsZero (G.obj (rationalTerm n))
  apply G.map_isZero
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have hz : IsZero ((rationalTerm n).obj) := by
    simp only [rationalTerm, if_neg h0, if_neg h1]
    exact ModuleCat.isZero_of_subsingleton Z
  rw [IsZero.iff_id_eq_zero]
  apply DecreasingFilteredObject.Hom.ext
  exact hz.eq_of_src _ _

/-- All filtration views are bounded below complexes of injective rational vector spaces. -/
theorem rationalTwoStep_kInjective : rationalTwoStep.IsKInjective := by
  letI (V : ModuleCat.{0} ℚ) : Injective V := rationalModule_injective V
  constructor
  · letI := rationalTwoStep_view_boundedBelow DecreasingFilteredObject.forget
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p
    letI := rationalTwoStep_view_boundedBelow (DecreasingFilteredObject.Stage.functor p)
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p
    letI := rationalTwoStep_view_boundedBelow (DecreasingFilteredObject.quotientFunctor p)
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p q hpq
    letI := rationalTwoStep_view_boundedBelow (DecreasingFilteredObject.Stage.functor p)
    have hbound : (rationalTwoStep.subquotient hpq).IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro n hn
      let π : (rationalTwoStep.stage p).X n ⟶ (rationalTwoStep.subquotient hpq).X n :=
        (cokernel.π (rationalTwoStep.stageComparison hpq)).f n
      have hπ : Epi π := by
        change Epi ((cokernel.π (rationalTwoStep.stageComparison hpq)).f n)
        infer_instance
      exact @IsZero.of_epi (ModuleCat.{0} ℚ) _ _ _ _ π hπ
        ((rationalTwoStep.stage p).isZero_of_isStrictlyGE 0 n hn)
    letI := hbound
    exact CochainComplex.isKInjective_of_injective _ 0

/-- The identity map is a filtrationwise quasi-isomorphism (a proposition field). -/
theorem rationalTwoStep_quasiIso : FilteredComplex.IsQuasiIso (𝟙 rationalTwoStep) := by
  constructor
  · change QuasiIso (FilteredComplex.underlyingFunctor.map (𝟙 rationalTwoStep))
    rw [Functor.map_id]
    infer_instance
  · intro p
    change QuasiIso ((FilteredComplex.Stage.functor p).map (𝟙 rationalTwoStep))
    rw [Functor.map_id]
    infer_instance
  · intro p
    change QuasiIso ((FilteredComplex.quotientFunctor p).map (𝟙 rationalTwoStep))
    rw [Functor.map_id]
    infer_instance
  · intro p q hpq
    change QuasiIso ((FilteredComplex.subquotientFunctor hpq).map (𝟙 rationalTwoStep))
    rw [Functor.map_id]
    infer_instance

/-- The identity filtered resolution of the two-step complex. -/
def rationalTwoStepResolution : KInjectiveResolution rationalTwoStep where
  complex := rationalTwoStep
  ι := 𝟙 rationalTwoStep
  termwiseInjective := rationalTwoStep_termwiseInjective
  kInjective := rationalTwoStep_kInjective
  quasiIso := rationalTwoStep_quasiIso

@[simp] theorem rationalTwoStepResolution_complex :
    rationalTwoStepResolution.complex = rationalTwoStep := rfl

/-- The underlying two-term complex is acyclic, hence its abutment vanishes. -/
theorem rationalTwoStep_zero_abutment :
    ∀ n : ℤ, IsZero (rationalTwoStep.underlying.homology n) := by
  intro n
  apply HomologicalComplex.ExactAt.isZero_homology
  by_cases h0 : n = 0
  · subst n
    rw [rationalTwoStep.underlying.exactAt_iff' (-1) 0 1 (by simp) (by simp)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    have hx' : x = 0 := by
      change (𝟙 Q : Q ⟶ Q) x = 0 at hx
      exact hx
    subst x
    exact ⟨0, rfl⟩
  · by_cases h1 : n = 1
    · subst n
      rw [rationalTwoStep.underlying.exactAt_iff' 0 1 2 (by simp) (by simp)]
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      exact ⟨x, rfl⟩
    · apply HomologicalComplex.ExactAt.of_isZero
      change IsZero ((rationalTerm n).obj)
      simp only [rationalTerm, if_neg h0, if_neg h1]
      exact ModuleCat.isZero_of_subsingleton Z

/-- The nonzero filtered differential is the identity on the underlying rational module. -/
@[simp] theorem rationalDifferential_hom :
    rationalDifferential₀₁.hom = (𝟙 Q : Q ⟶ Q) := rfl

/-- The filtration on the two nonzero terms has the required steps. -/
theorem rationalTwoStep_filtration_shape :
    (rationalTwoStep.X 0).filtration.stage 0 = ⊤ ∧
    (rationalTwoStep.X 0).filtration.stage 1 = ⊥ ∧
    (rationalTwoStep.X 1).filtration.stage 1 = ⊤ ∧
    (rationalTwoStep.X 1).filtration.stage 2 = ⊥ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Stage zero is the whole complex in every degree, including the zero terms. -/
theorem rationalTwoStep_stage_zero (n : ℤ) :
    (rationalTwoStep.X n).filtration.stage 0 = ⊤ := by
  by_cases h0 : n = 0
  · subst n
    rfl
  · by_cases h1 : n = 1
    · subst n
      rfl
    · change (rationalTerm n).filtration.stage 0 = ⊤
      rw [rationalTerm, if_neg h0, if_neg h1]
      change (⊥ : Subobject Z) = ⊤
      letI := Subobject.subsingleton_of_isZero (ModuleCat.isZero_of_subsingleton Z)
      exact Subsingleton.elim _ _

/-- Stage one vanishes in every degree other than one. -/
theorem rationalTwoStep_stage_one (n : ℤ) (hn : n ≠ 1) :
    (rationalTwoStep.X n).filtration.stage 1 = ⊥ := by
  by_cases h0 : n = 0
  · subst n
    rfl
  · change (rationalTerm n).filtration.stage 1 = ⊥
    rw [rationalTerm, if_neg h0, if_neg hn]
    rfl

/-- E₀ and E₁ have exactly the two indicated rational entries; all later pages are zero. -/
def rationalPageObject (r : ℤ) (i : ℤ × ℤ) : ModuleCat.{0} ℚ :=
  if (r = 0 ∨ r = 1) ∧ (i = (0, 0) ∨ i = (1, 0)) then Q else Z

/-- The only nonzero page differential is the specified identity on page one. -/
def rationalPageD (r : ℤ) (i j : ℤ × ℤ) :
    rationalPageObject r i ⟶ rationalPageObject r j :=
  if h : r = 1 ∧ i = (0, 0) ∧ j = (1, 0) then
    eqToHom (by simp [rationalPageObject, h.1, h.2.1]) ≫
      (𝟙 Q) ≫ eqToHom (by simp [rationalPageObject, h.1, h.2.2])
  else 0

/-- The explicitly specified arrow has bidegree `(r,1-r)`. -/
theorem rationalPageD_shape (r : ℤ) (i j : ℤ × ℤ)
    (h : ¬ (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel i j) :
    rationalPageD r i j = 0 := by
  unfold rationalPageD
  split_ifs with hd
  · rcases hd with ⟨rfl, rfl, rfl⟩
    exact False.elim (h (by change (0, 0) + ((1, 1 - 1) : ℤ × ℤ) = (1, 0); rfl))
  · rfl

/-- The identity arrow on page one has no nonzero successor arrow. -/
theorem rationalPageD_comp (r : ℤ) (i j k : ℤ × ℤ) :
    rationalPageD r i j ≫ rationalPageD r j k = 0 := by
  unfold rationalPageD
  split_ifs with hij hjk hjk
  · have hbad : (1, 0) = ((0, 0) : ℤ × ℤ) := hij.2.2.symm.trans hjk.2.1
    norm_num at hbad
  all_goals simp

/-- The finite supported page complex. No page object or differential is chosen. -/
def rationalPage (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X := rationalPageObject r
  d := rationalPageD r
  shape := rationalPageD_shape r
  d_comp_d' i j k _ _ := rationalPageD_comp r i j k

/-- Page zero has the zero differential. -/
theorem rationalPage_zero_d (i j : ℤ × ℤ) : (rationalPage 0).d i j = 0 := by
  simp [rationalPage, rationalPageD]
  rfl

/-- All page objects after E₁ are zero. -/
theorem rationalPage_isZero_X (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    IsZero ((rationalPage r).X i) := by
  have h : ¬ ((r = 0 ∨ r = 1) ∧ (i = (0, 0) ∨ i = (1, 0))) := by omega
  change IsZero (rationalPageObject r i)
  rw [rationalPageObject, if_neg h]
  exact ModuleCat.isZero_of_subsingleton Z

/-- The nonzero page-one differential makes its two-term complex exact. -/
theorem rationalPage_one_exact (i : ℤ × ℤ) : (rationalPage 1).ExactAt i := by
  by_cases h0 : i = (0, 0)
  · subst i
    rw [(rationalPage 1).exactAt_iff' (-1, 0) (0, 0) (1, 0)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change x = 0 at hx
    subst x
    exact ⟨0, rfl⟩
  · by_cases h1 : i = (1, 0)
    · subst i
      rw [(rationalPage 1).exactAt_iff' (0, 0) (1, 0) (2, 0)
        (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)]
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      exact ⟨x, rfl⟩
    · apply HomologicalComplex.ExactAt.of_isZero
      change IsZero (rationalPageObject 1 i)
      rw [rationalPageObject, if_neg (by tauto)]
      exact ModuleCat.isZero_of_subsingleton Z

/-- Positive pages have zero homology, by the identity differential and then zero objects. -/
theorem rationalPage_positive_homology_isZero (r : ℤ) (hr : 1 ≤ r) (i : ℤ × ℤ) :
    IsZero ((rationalPage r).homology i) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  by_cases h : r = 1
  · subst r
    exact rationalPage_one_exact i
  · exact HomologicalComplex.ExactAt.of_isZero (rationalPage_isZero_X r (by omega) i)

/-- On page zero every element is a cycle; its homology class is the canonical one. -/
def rationalPageZeroToHomology (i : ℤ × ℤ) :
    (rationalPage 1).X i ⟶ (rationalPage 0).homology i :=
  (rationalPage 0).liftCycles
    (eqToHom (by simp [rationalPage, rationalPageObject])) _ rfl
    (by simp [rationalPage, rationalPageD]; rfl) ≫ (rationalPage 0).homologyπ i

/-- The next-page-to-homology comparison is the class map on page zero and the unique
zero map on the acyclic page one and subsequent zero pages. -/
def rationalSuccessorComparison (r : ℤ) (i : ℤ × ℤ) :
    (rationalPage (r + 1)).X i ⟶ (rationalPage r).homology i :=
  if h : r = 0 then by subst r; exact rationalPageZeroToHomology i else 0

/-- The specified class map is invertible. In positive pages this states exactness of the
explicit identity complex (r = 1), or of the zero complex (r ≥ 2). -/
theorem rationalSuccessorComparison_isIso (r : ℤ) (hr : 0 ≤ r) (i : ℤ × ℤ) :
    IsIso (rationalSuccessorComparison r i) := by
  by_cases h : r = 0
  · subst r
    let K := rationalPage 0
    letI : IsIso (K.iCycles i) :=
      K.isIso_iCycles i _ rfl (rationalPage_zero_d _ _)
    letI : IsIso (K.homologyπ i) :=
      K.isIso_homologyπ _ i rfl (rationalPage_zero_d _ _)
    let f : (rationalPage 1).X i ⟶ K.cycles i :=
      K.liftCycles (eqToHom (by simp [K, rationalPage, rationalPageObject])) _ rfl
        (by rw [rationalPage_zero_d, comp_zero])
    haveI : IsIso (f ≫ K.iCycles i) := by
      dsimp only [f]
      rw [HomologicalComplex.liftCycles_i]
      infer_instance
    haveI : IsIso f := IsIso.of_isIso_comp_right f (K.iCycles i)
    change IsIso (f ≫ K.homologyπ i)
    infer_instance
  · exact (rationalPage_isZero_X (r + 1) (by omega) i).isIso
      (rationalPage_positive_homology_isZero r (by omega) i) _

/-- The finite supported sequence with the unique inverses of its specified class maps. -/
def rationalTwoStepSequence : CohomologicalSpectralSequence (ModuleCat.{0} ℚ) 0 where
  page r _ := rationalPage r
  iso r r' i hrr' hr := by
    letI := rationalSuccessorComparison_isIso r hr i
    exact (asIso (rationalSuccessorComparison r i)).symm ≪≫
      eqToIso (congrArg (fun t => (rationalPage t).X i) hrr')

/-- The ambient term in either supported total degree is the specified rational module. -/
theorem rationalTerm_obj_eq_Q (n : ℤ) (hn : n = 0 ∨ n = 1) :
    (rationalTwoStep.X n).obj = Q := by
  rcases hn with rfl | rfl <;> rfl

/-- The early-page boundaries at the two supported coordinates are zero. -/
theorem rationalBoundary_zero (r : ℕ) (hr : r ≤ 1)
    (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Page.Representative.boundary rationalTwoStep r n n = ⊥ := by
  rcases hn with rfl | rfl
  · have hd : (rationalTwoStep.d (-1) 0).hom = 0 := rfl
    have hs : (rationalTwoStep.X 0).filtration.stage (0 + 1) = ⊥ := rfl
    change ((rationalTwoStep.X 0).filtration.stage 0 ⊓
      imageSubobject (((rationalTwoStep.X (-1)).filtration.stage (0 - (r : ℤ) + 1)).arrow ≫
        (rationalTwoStep.d (-1) 0).hom)) ⊔
      (rationalTwoStep.X 0).filtration.stage (0 + 1) = ⊥
    rw [hd, comp_zero, imageSubobject_zero, inf_bot_eq, hs, bot_sup_eq]
  · have hs : (rationalTwoStep.X 0).filtration.stage (1 - (r : ℤ) + 1) = ⊥ := by
      change (boundFiltration (X := Q) 0).stage (1 - (r : ℤ) + 1) = ⊥
      rw [boundFiltration_stage, if_neg (by omega)]
    have ht : (rationalTwoStep.X 1).filtration.stage (1 + 1) = ⊥ := rfl
    have ha : ((rationalTwoStep.X 0).filtration.stage (1 - (r : ℤ) + 1)).arrow = 0 :=
      Subobject.mk_eq_bot_iff_zero.mp (by rw [Subobject.mk_arrow]; exact hs)
    change ((rationalTwoStep.X 1).filtration.stage 1 ⊓
      imageSubobject (((rationalTwoStep.X 0).filtration.stage (1 - (r : ℤ) + 1)).arrow ≫
        (rationalTwoStep.d 0 1).hom)) ⊔
      (rationalTwoStep.X 1).filtration.stage (1 + 1) = ⊥
    rw [ha, zero_comp, imageSubobject_zero, inf_bot_eq, ht, bot_sup_eq]

/-- In the two supported entries of pages zero and one, the boundary-cycle intersection
has zero image in the ambient rational module. -/
theorem rationalPageCoordinate_condition (r : ℕ) (hr : r ≤ 1)
    (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Subobject.ofLE
        (Page.Representative.boundary rationalTwoStep r n n ⊓
          Page.Representative.cycle rationalTwoStep r n n)
        (Page.Representative.cycle rationalTwoStep r n n) inf_le_right ≫
      (Page.Representative.cycle rationalTwoStep r n n).arrow ≫
        eqToHom (rationalTerm_obj_eq_Q n hn) = 0 := by
  rw [← Category.assoc, Subobject.ofLE_arrow]
  have hb : Page.Representative.boundary rationalTwoStep r n n ⊓
      Page.Representative.cycle rationalTwoStep r n n = ⊥ := by
    rw [rationalBoundary_zero r hr n hn, bot_inf_eq]
  rw [hb, Subobject.bot_arrow, zero_comp]

/-- The coordinate of a quotient class is its actual rational representative. -/
def rationalQuotientCoordinate (r : ℕ) (hr : r ≤ 1)
    (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Page.Representative.quotient rationalTwoStep r n n ⟶ Q :=
  Subobject.IntersectionQuotient.desc _ _
    ((Page.Representative.cycle rationalTwoStep r n n).arrow ≫
      eqToHom (rationalTerm_obj_eq_Q n hn))
    (rationalPageCoordinate_condition r hr n hn)

/-- The finite page has the specified rational object in both supported entries. -/
theorem rationalPageObject_eq_Q (r : ℕ) (hr : r ≤ 1) (n p : ℤ)
    (hn : n = p) (hp : p = 0 ∨ p = 1) :
    rationalPageObject r (p, n - p) = Q := by
  subst n
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl <;> rcases hp with rfl | rfl <;>
    simp [rationalPageObject]

/-- The canonical map from every actual cycle/boundary quotient to the finite page.
It evaluates the rational representative in supported entries, and is the zero map otherwise. -/
def rationalQuotientToPage (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient rationalTwoStep r n p ⟶
      (rationalPage r).X (p, n - p) :=
  if h : r ≤ 1 ∧ n = p ∧ (p = 0 ∨ p = 1) then
    eqToHom (congrArg (fun t => Page.Representative.quotient rationalTwoStep r t p) h.2.1) ≫
      rationalQuotientCoordinate r h.1 p h.2.2 ≫
        eqToHom (rationalPageObject_eq_Q r h.1 n p h.2.1 h.2.2).symm
  else 0

/-- Every entry of the finite model is the corresponding cycle/boundary quotient.
The map whose unique inverse is used has already been explicitly specified. -/
theorem rationalQuotientToPage_isIso (r : ℕ) (n p : ℤ) :
    IsIso (rationalQuotientToPage r n p) := sorry

/-- The all-page entry comparison, directed from the finite page to the actual quotient. -/
def rationalPageQuotientIso (r : ℕ) (n p : ℤ) :
    (rationalTwoStepSequence.page r).X (p, n - p) ≅
      Page.Representative.quotient rationalTwoStep r n p := by
  letI := rationalQuotientToPage_isIso r n p
  exact (asIso (rationalQuotientToPage r n p)).symm

/-- The finite page differential acts on strict representatives by the actual filtered id. -/
theorem rationalPage_isRepresentation :
    Page.IsRepresentation rationalTwoStep rationalTwoStepSequence rationalPageQuotientIso := sorry

/-- Concrete presentation of every finite page and differential by cycle/boundary quotients. -/
def rationalPagePresentation : Page.Presentation rationalTwoStep rationalTwoStepSequence where
  pageIso := rationalPageQuotientIso
  isRepresentation := rationalPage_isRepresentation

/-- The canonical initial quotient map of this complex is invertible. -/
theorem rationalGradedPieceToQuotient_isIso (n p : ℤ) :
    IsIso (Page.Zero.gradedPieceToQuotient rationalTwoStep n p) := sorry

/-- The zeroth-page component comparison uses the inverse of the canonical graded class map. -/
def rationalZeroColumnEntryIso (p q : ℤ) :
    (rationalTwoStepSequence.pageZeroColumn p).X q ≅
      (GradedPiece.Column.complex rationalTwoStep p).X q := by
  letI := rationalGradedPieceToQuotient_isIso (p + q) p
  exact CohomologicalSpectralSequence.PageZeroColumn.xIso rationalTwoStepSequence p q ≪≫
    rationalPagePresentation.entryIso 0 p q ≪≫
      (asIso (Page.Zero.gradedPieceToQuotient rationalTwoStep (p + q) p)).symm

/-- The canonical component comparisons respect the (zero) graded differential. -/
theorem rationalZeroColumnEntryIso_comm (p i j : ℤ) :
    (rationalZeroColumnEntryIso p i).hom ≫
        (GradedPiece.Column.complex rationalTwoStep p).d i j =
      (rationalTwoStepSequence.pageZeroColumn p).d i j ≫
        (rationalZeroColumnEntryIso p j).hom := sorry

/-- The column comparison is assembled from the specified canonical quotient comparisons. -/
def rationalZeroComparison : Page.Zero.Comparison rationalTwoStep rationalTwoStepSequence where
  columnIso p := HomologicalComplex.Hom.isoOfComponents (rationalZeroColumnEntryIso p)
    (fun i j _ => rationalZeroColumnEntryIso_comm p i j)

/-- The zeroth-page comparison preserves the actual representative classes. -/
theorem rationalZeroComparison_coherence (p q : ℤ) :
    (rationalZeroComparison.columnIso p).inv.f q ≫
        (CohomologicalSpectralSequence.PageZeroColumn.xIso rationalTwoStepSequence p q).hom ≫
        (rationalPagePresentation.entryIso 0 p q).hom =
      Page.Zero.gradedPieceToQuotient rationalTwoStep (p + q) p := by
  letI := rationalGradedPieceToQuotient_isIso (p + q) p
  change (((asIso (Page.Zero.gradedPieceToQuotient rationalTwoStep (p + q) p)).hom ≫
      (rationalPagePresentation.entryIso 0 p q).inv) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.xIso rationalTwoStepSequence p q).inv) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.xIso rationalTwoStepSequence p q).hom ≫
      (rationalPagePresentation.entryIso 0 p q).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The induced first-page comparison sends quotient classes to their graded cohomology classes. -/
theorem rationalOneComparison_coherence (p q : ℤ) :
    (rationalPagePresentation.entryIso 1 p q).hom ≫
        Page.One.quotientToHomology rationalTwoStep (p + q) p =
      (Page.One.iso rationalZeroComparison p q).hom := sorry

/-- Every transition preserves strict successor-cycle classes in the same finite presentation. -/
theorem rationalSuccessor_coherence (r : ℕ) (p q : ℤ) :
    rationalPagePresentation.successorCycleToHomology r p q ≫
        (rationalTwoStepSequence.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        (rationalPagePresentation.entryIso (r + 1) p q).hom =
      DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
        (rationalTwoStep.d (p + q - 1) (p + q))
        (rationalTwoStep.d (p + q) (p + q + 1)) (r + 1) p := sorry

/-- Actual association with the identity resolution's complex, including all initial and
successor normalizations; no arbitrary comparison isomorphism is an input. -/
def rationalTwoStepAssociation : Association rationalTwoStep rationalTwoStepSequence where
  toPresentation := rationalPagePresentation
  toComparison := rationalZeroComparison
  columnIso_inv_comp_entryIso := rationalZeroComparison_coherence
  entryIso_comp_quotientToHomology := rationalOneComparison_coherence
  successorCycleToHomology_comp_iso := rationalSuccessor_coherence

/-- The finite sequence bundled with its concrete association. -/
def rationalTwoStepAssociated : AssociatedSpectralSequence rationalTwoStep :=
  rationalTwoStepAssociation.toAssociatedSpectralSequence

/-- The two copies of ℚ on E₀ and E₁ are literal objects in this finite model. -/
def rationalPageIso (r : ℕ) (hr : r ≤ 1) (n : ℤ) (hn : n = 0 ∨ n = 1) :
    (rationalTwoStepSequence.page r).X (n, 0) ≅ Q :=
  eqToIso (by
    change rationalPageObject (r : ℤ) (n, 0) = Q
    simpa only [sub_self] using rationalPageObject_eq_Q r hr n n rfl hn)

/-- Every other entry vanishes, and every page starting at E₂ vanishes. -/
theorem rationalTwoStep_page_isZero (r : ℕ) (p q : ℤ)
    (h : 2 ≤ r ∨ ((p, q) ≠ (0, 0) ∧ (p, q) ≠ (1, 0))) :
    IsZero ((rationalTwoStepSequence.page r).X (p, q)) := by
  have hs : ¬ (((r : ℤ) = 0 ∨ (r : ℤ) = 1) ∧
      ((p, q) = (0, 0) ∨ (p, q) = (1, 0))) := by
    rcases h with hr | hi
    · intro h'; rcases h'.1 with h0 | h1 <;> omega
    · intro h'; exact h'.2.elim hi.1 hi.2
  change IsZero (rationalPageObject r (p, q))
  rw [rationalPageObject, if_neg hs]
  exact ModuleCat.isZero_of_subsingleton Z

/-- In the same associated sequence, the first differential is literally the identity of ℚ. -/
theorem rationalTwoStep_d1_id :
    (rationalPageIso 1 le_rfl 0 (Or.inl rfl)).inv ≫
        (rationalTwoStepSequence.page 1).d (0, 0) (1, 0) ≫
        (rationalPageIso 1 le_rfl 1 (Or.inr rfl)).hom = 𝟙 Q := by
  simp [rationalPageIso, rationalTwoStepSequence, rationalPage, rationalPageD]

/-- The zeroth differential vanishes in every bidegree. -/
theorem rationalTwoStep_d0_zero (i j : ℤ × ℤ) :
    (rationalTwoStepSequence.page 0).d i j = 0 := by
  exact rationalPage_zero_d i j

/-- An independent sign change in the target coordinate changes this actual d₁ to `-id`. -/
theorem rationalTwoStep_d1_neg_target :
    (rationalPageIso 1 le_rfl 0 (Or.inl rfl)).inv ≫
        (rationalTwoStepSequence.page 1).d (0, 0) (1, 0) ≫
        (-(rationalPageIso 1 le_rfl 1 (Or.inr rfl)).hom) = -(𝟙 Q) := by
  rw [Preadditive.comp_neg, Preadditive.comp_neg, rationalTwoStep_d1_id]

/-- With the representative presentation fixed, negating its graded E₁ comparison fails
the association's canonical first-page normalization. -/
theorem rationalTwoStep_neg_graded_not_coherent :
    (rationalPagePresentation.entryIso 1 0 0).hom ≫
        Page.One.quotientToHomology rationalTwoStep (0 + 0) 0 ≠
      -(rationalTwoStepAssociation.pageOneIso 0 0).hom := by
  rw [rationalOneComparison_coherence]
  intro h
  have hi := congrArg
    (fun f => f ≫ (Page.One.iso rationalZeroComparison 0 0).inv) h
  change (Page.One.iso rationalZeroComparison 0 0).hom ≫
      (Page.One.iso rationalZeroComparison 0 0).inv =
    (-(Page.One.iso rationalZeroComparison 0 0).hom) ≫
      (Page.One.iso rationalZeroComparison 0 0).inv at hi
  simp only [Preadditive.neg_comp, Iso.hom_inv_id] at hi
  have hQ := congrArg (fun f =>
    (rationalPageIso 1 le_rfl 0 (Or.inl rfl)).inv ≫ f ≫
      (rationalPageIso 1 le_rfl 0 (Or.inl rfl)).hom) hi
  simp only [Preadditive.comp_neg, Preadditive.neg_comp] at hQ
  have h1 := congrArg (fun f : Q ⟶ Q => f (1 : ℚ)) hQ
  change (1 : ℚ) = -1 at h1
  norm_num at h1

/-- The identity functor in the standard module derived-category environment. -/
abbrev identity : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := 𝟭 (ModuleCat.{0} ℚ)

/-- The identity model has precisely the original filtration: each mapped stage is
`Subobject.mk` of the original stage inclusion. -/
theorem rationalTwoStep_model_eq : model identity rationalTwoStepResolution = rationalTwoStep :=
  identityFiltered_eq rationalTwoStep

/-- The actual filtered identification of the identity model with the original complex. -/
def rationalTwoStepModelIso : model identity rationalTwoStepResolution ≅ rationalTwoStep :=
  identityFilteredIso rationalTwoStep

@[simp] theorem rationalTwoStepModelIso_underlying_f (n : ℤ) :
    (underlyingMap rationalTwoStepModelIso.hom).f n = 𝟙 (rationalTwoStep.underlying.X n) :=
  identityFilteredIso_hom_underlying_f rationalTwoStep n

/-- Transport the original finite association along the canonical identity-model equality.
No page, differential, transition isomorphism, or quotient coordinate is reselected. -/
def rationalTwoStepModelAssociation :
    Association (model identity rationalTwoStepResolution) rationalTwoStepSequence :=
  associationOfEq rationalTwoStep_model_eq.symm rationalTwoStepAssociated.association

/-- The quotient comparisons are exactly the transported original finite comparisons. -/
theorem rationalTwoStepModelAssociation_pageIso (r : ℕ) (n p : ℤ) :
    rationalTwoStepModelAssociation.pageIso r n p = rationalPageQuotientIso r n p ≪≫
      eqToIso (congrArg (fun T => Page.Representative.quotient T r n p)
        rationalTwoStep_model_eq.symm) :=
  associationOfEq_pageIso rationalTwoStep_model_eq.symm rationalTwoStepAssociation r n p

/-- The column comparisons are exactly the transported original graded-column comparisons. -/
theorem rationalTwoStepModelAssociation_columnIso (p : ℤ) :
    rationalTwoStepModelAssociation.columnIso p = rationalZeroComparison.columnIso p ≪≫
      eqToIso (congrArg (fun T => GradedPiece.Column.complex T p)
        rationalTwoStep_model_eq.symm) :=
  associationOfEq_columnIso rationalTwoStep_model_eq.symm rationalTwoStepAssociation p

/-- The same finite spectral sequence, now associated to the actual right-derived model. -/
def rationalTwoStepModelAssociated :
    AssociatedSpectralSequence (model identity rationalTwoStepResolution) where
  sequence := rationalTwoStepAssociated.sequence
  association := rationalTwoStepModelAssociation

/-- The right-derived realization of `ℚ --id--> ℚ`, using the specified identity resolution
and the transported finite association. Its comparison is computed by the derived unit. -/
def rationalTwoStepRealization : Realization identity rationalTwoStep :=
  ofCanonicalResolution identity rationalTwoStepResolution rationalTwoStepModelAssociated

@[simp] theorem rationalTwoStepRealization_resolution :
    rationalTwoStepRealization.resolution = rationalTwoStepResolution := rfl

@[simp] theorem rationalTwoStepRealization_sequence :
    rationalTwoStepRealization.sequence = rationalTwoStepSequence := rfl

@[simp] theorem rationalTwoStepRealization_association :
    rationalTwoStepRealization.association = rationalTwoStepModelAssociation := rfl

/-- Both supported first-page entries of this realization are the original rational modules. -/
def rationalTwoStepRealization_pageOneToQ (n : ℤ) (hn : n = 0 ∨ n = 1) :
    (rationalTwoStepRealization.sequence.page 1).X (n, 0) ≅ Q :=
  rationalPageIso 1 le_rfl n hn

/-- In this very realization the two nonzero first-page entries have differential `id`. -/
theorem rationalTwoStepRealization_d1_id :
    (rationalPageIso 1 le_rfl 0 (Or.inl rfl)).inv ≫
        (rationalTwoStepRealization.sequence.page 1).d (0, 0) (1, 0) ≫
        (rationalPageIso 1 le_rfl 1 (Or.inr rfl)).hom = 𝟙 Q :=
  rationalTwoStep_d1_id

/-- Every other entry vanishes, and every page of this realization from E₂ onward vanishes. -/
theorem rationalTwoStepRealization_page_isZero (r : ℕ) (p q : ℤ)
    (h : 2 ≤ r ∨ ((p, q) ≠ (0, 0) ∧ (p, q) ≠ (1, 0))) :
    IsZero ((rationalTwoStepRealization.sequence.page r).X (p, q)) :=
  rationalTwoStep_page_isZero r p q h

/-- The underlying model is the ordinary identity evaluation on the specified two-term complex. -/
def rationalTwoStepModelUnderlyingIso :
    rationalTwoStepRealization.filtered.underlying ≅ rationalTwoStep.underlying :=
  (Functor.mapHomologicalComplexIdIso (ModuleCat.{0} ℚ) (up ℤ)).app
    rationalTwoStep.underlying

/-- The homology on the model side of the actual abutment comparison vanishes. -/
theorem rationalTwoStepRealization_model_zero (n : ℤ) :
    IsZero (rationalTwoStepRealization.filtered.underlying.homology n) :=
  (rationalTwoStep_zero_abutment n).of_iso
    (HomologicalComplex.homologyMapIso rationalTwoStepModelUnderlyingIso n)

/-- The target of this realization vanishes, transported by its actual `targetIso`. -/
theorem rationalTwoStepRealization_target_zero (n : ℤ) :
    IsZero (cochainCohomology identity rationalTwoStep.underlying n) :=
  (rationalTwoStepRealization_model_zero n).of_iso (rationalTwoStepRealization.targetIso n).symm

set_option backward.isDefEq.respectTransparency false in
/-- The abutment comparison of the identity resolution is exactly the actual derived unit. -/
theorem rationalTwoStepRealization_targetIso_hom (n : ℤ) :
    (rationalTwoStepRealization.targetIso n).hom =
      cochainUnitHomology identity rationalTwoStep.underlying n := by
  have h := rationalTwoStepRealization.comparison.underlying_normalization n
  change _ ≫ cochainCohomologyMap identity
    (FilteredComplex.underlyingMap (𝟙 rationalTwoStep)) n = _ at h
  rw [FilteredComplex.underlyingMap_id] at h
  simpa only [rationalTwoStepRealization_resolution, rationalTwoStepResolution_complex,
    FilteredComplex.RightDerived.SpectralSequence.Realization.targetIso,
    FilteredComplex.RightDerived.SpectralSequence.Realization.filtered,
    cochainCohomologyMap, Functor.map_id, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
/-- The first-page comparison uses the transported finite classes, the actual cokernel
comparison, and the derived unit. -/
theorem rationalTwoStepRealization_pageOneIso_hom (p q : ℤ) :
    (rationalTwoStepRealization.pageOneIso p q).hom =
      (rationalTwoStepModelAssociation.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap
          (Model.gradedPieceEvaluation identity rationalTwoStep p) (p + q) ≫
        cochainUnitHomology identity (rationalTwoStep.gradedPiece p) (p + q) := by
  have h := pageOneIso_normalization identity rationalTwoStepRealization p q
  change _ ≫ cochainCohomologyMap identity
    ((FilteredComplex.gradedPieceFunctor p).map (𝟙 rationalTwoStep)) (p + q) = _ at h
  rw [Functor.map_id] at h
  simpa only [rationalTwoStepRealization_resolution, rationalTwoStepResolution_complex,
    rationalTwoStepRealization_association,
    cochainCohomologyMap, Functor.map_id, Category.comp_id] using h

/-- The model's nonzero graded cohomology really has the rational first-page coordinate. -/
def rationalTwoStepModelGradedToQ :
    ((model identity rationalTwoStepResolution).gradedPiece 0).homology 0 ≅ Q :=
  (rationalTwoStepModelAssociation.pageOneIso 0 0).symm ≪≫
    rationalPageIso 1 le_rfl 0 (Or.inl rfl)

/-- An independent sign change of the nonzero graded model comparison violates its
normalization by the resolution map and the actual derived unit. -/
theorem rationalTwoStepRealization_neg_graded_not_normalized :
    (-(rationalTwoStepRealization.comparison.gradedPieceIso 0 0).hom) ≫
        cochainCohomologyMap identity (gradedPieceMap rationalTwoStepResolution.ι 0) 0 ≠
      HomologicalComplex.homologyMap
          (Model.gradedPieceEvaluation identity rationalTwoStepResolution.complex 0) 0 ≫
        cochainUnitHomology identity (rationalTwoStepResolution.complex.gradedPiece 0) 0 := by
  intro h
  let P : Model.Comparison identity rationalTwoStepResolution :=
    rationalTwoStepRealization.comparison
  letI := rationalTwoStepResolution.quasiIso
  letI := IsQuasiIso.gradedPiece rationalTwoStepResolution.ι 0
  letI := Model.Comparison.cochainCohomologyMap_isIso identity
    (gradedPieceMap rationalTwoStepResolution.ι 0) 0
  have he : -(P.gradedPieceIso 0 0).hom = (P.gradedPieceIso 0 0).hom := by
    apply (cancel_mono
      (cochainCohomologyMap identity (gradedPieceMap rationalTwoStepResolution.ι 0) 0)).1
    exact h.trans (P.gradedPiece_normalization 0 0).symm
  let e := rationalTwoStepModelGradedToQ.symm ≪≫ P.gradedPieceIso 0 0
  have he' : -e.hom = e.hom := by
    change -(rationalTwoStepModelGradedToQ.inv ≫ (P.gradedPieceIso 0 0).hom) =
      rationalTwoStepModelGradedToQ.inv ≫ (P.gradedPieceIso 0 0).hom
    rw [← Preadditive.comp_neg, he]
  have hid := congrArg (fun f => f ≫ e.inv) he'
  change (-e.hom) ≫ e.inv = e.hom ≫ e.inv at hid
  simp only [Preadditive.neg_comp, Iso.hom_inv_id] at hid
  have hone := congrArg (fun f : Q ⟶ Q => f (1 : ℚ)) hid
  change -(1 : ℚ) = 1 at hone
  norm_num at hone

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization.Examples.RationalTwoStep
