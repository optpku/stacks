module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Transition

/-!
# Upper-Truncation Resolution Towers

This file owns direct systems of bounded-above, termwise-`P` resolutions of
the canonical upper truncations of a cochain complex.  Its naming and public
surface are dual to `CochainComplex.LowerTruncation.Resolution`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace CochainComplex.UpperTruncation

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- 06XX (Lemma 13.29.1): the cutoff of the `n`th upper-truncation stage. -/
@[stacks 06XX]
abbrev index (n : ℕ) : ℤ := (n : ℤ) + 1

/-- Consecutive upper-truncation cutoffs occur in increasing order. -/
@[stacks 06XX]
theorem index_le_succ (n : ℕ) : index n ≤ index (n + 1) := by
  dsimp [index]
  omega

/-- A canonical upper-truncation stage whose cutoff contains the cochain
degree `i`. -/
abbrev stageForDegree (i : ℤ) : ℕ := Int.toNat i

/-- The cutoff of `stageForDegree i` contains degree `i`. -/
theorem le_index_stageForDegree (i : ℤ) :
    i ≤ index (stageForDegree i) := by
  dsimp [index, stageForDegree]
  omega

/-- 06XX (Lemma 13.29.1): the `n`th canonical upper truncation of `K`. -/
@[stacks 06XX]
abbrev stage (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  K.truncLE (index n)

/-- 06XX (Lemma 13.29.1): the successor map in the canonical upper-truncation
diagram. -/
@[stacks 06XX]
noncomputable def step (K : CochainComplex A ℤ) (n : ℕ) :
    stage K n ⟶ stage K (n + 1) :=
  K.truncLEMapOfLE (index_le_succ n)

/-- An upper-truncation transition followed by the later inclusion is the
earlier inclusion. -/
@[reassoc (attr := simp), stacks 06XX]
theorem step_comp_ιTruncLE (K : CochainComplex A ℤ) (n : ℕ) :
    step K n ≫ K.ιTruncLE (index (n + 1)) = K.ιTruncLE (index n) := by
  dsimp [step, CochainComplex.truncLEMapOfLE]
  rw [Category.assoc, CochainComplex.ιTruncLE_naturality,
    IsIso.inv_hom_id_assoc]

/-- 06XX (Lemma 13.29.1): the sequential direct system of canonical upper
truncations of `K`. -/
@[stacks 06XX]
noncomputable def diagram (K : CochainComplex A ℤ) :
    ℕ ⥤ CochainComplex A ℤ :=
  Functor.ofSequence (step K)

/-- The successor map of the upper-truncation diagram is its declared
truncation transition. -/
@[simp, stacks 06XX]
theorem diagram_step (K : CochainComplex A ℤ) (n : ℕ) :
    (diagram K).map (homOfLE (Nat.le_add_right n 1)) = step K n := by
  exact Functor.ofSequence_map_homOfLE_succ (step K) n

/-- 06XX (Lemma 13.29.1): a compatible resolution of the canonical upper
truncation diagram by bounded-above complexes with terms in `P`.

Every stage comparison is a termwise epimorphic quasi-isomorphism, while
successor maps are termwise split monomorphisms with cokernels in `P`. -/
@[stacks 06XX]
structure Resolution (P : ObjectProperty A) (K : CochainComplex A ℤ)
    extends Over (diagram K) where
  /-- The comparison at every stage is a bounded-above termwise-`P`
  quasi-isomorphic epimorphism. -/
  isResolutionStage (n : ℕ) :
    _root_.CochainComplex.Minus.TermsIn.Bounded.QuasiIso.Epi
      P (index n) (stage K n) (left.obj n) (hom.app n)
  /-- Every successor map is split monic in each cochain degree. -/
  termwiseSplitMono (n : ℕ) (i : ℤ) :
    IsSplitMono ((left.map (homOfLE (Nat.le_add_right n 1))).f i)
  /-- Every degreewise cokernel of a successor map belongs to `P`. -/
  cokernel_mem (n : ℕ) (i : ℤ) :
    P (cokernel ((left.map (homOfLE (Nat.le_add_right n 1))).f i))

namespace Resolution

variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

/-- The direct system of resolving complexes. -/
abbrev tower (S : Resolution P K) : ℕ ⥤ CochainComplex A ℤ :=
  S.left

/-- The natural comparison from the resolving tower to the canonical
upper-truncation diagram. -/
abbrev comparison (S : Resolution P K) : S.tower ⟶ diagram K :=
  S.hom

/-- The `n`th resolving complex. -/
abbrev stage (S : Resolution P K) (n : ℕ) : CochainComplex A ℤ :=
  S.tower.obj n

/-- The successor map of the resolving tower. -/
abbrev step (S : Resolution P K) (n : ℕ) :
    S.stage n ⟶ S.stage (n + 1) :=
  S.tower.map (homOfLE (Nat.le_add_right n 1))

/-- The map from the `n`th resolving stage to the original complex. -/
@[stacks 06XX]
abbrev toTarget (S : Resolution P K) (n : ℕ) : S.stage n ⟶ K :=
  S.comparison.app n ≫ K.ιTruncLE (index n)

/-- The comparison at stage `n` is a quasi-isomorphism. -/
theorem comparison_quasiIso (S : Resolution P K) (n : ℕ) :
    QuasiIso (S.comparison.app n) :=
  (S.isResolutionStage n).quasiIso

/-- The resolving complex at stage `n` is zero strictly above its cutoff. -/
theorem stage_isStrictlyLE (S : Resolution P K) (n : ℕ) :
    (S.stage n).IsStrictlyLE (index n) :=
  (S.isResolutionStage n).strictlyLE

/-- Every term of every resolving stage belongs to `P`. -/
theorem stage_term_mem (S : Resolution P K) (n : ℕ) (i : ℤ) :
    P ((S.stage n).X i) :=
  (S.isResolutionStage n).term_mem i

/-- The comparison at stage `n` is epimorphic. -/
theorem comparison_epi (S : Resolution P K) (n : ℕ) :
    Epi (S.comparison.app n) :=
  (S.isResolutionStage n).epi

/-- Each successor map is split monic in every degree. -/
theorem step_f_isSplitMono (S : Resolution P K) (n : ℕ) (i : ℤ) :
    IsSplitMono ((S.step n).f i) :=
  S.termwiseSplitMono n i

attribute [instance] comparison_quasiIso stage_isStrictlyLE comparison_epi
  step_f_isSplitMono

/-- Every component of a resolution-stage comparison is epimorphic. -/
instance comparison_f_epi (S : Resolution P K) (n : ℕ) (i : ℤ) :
    Epi ((S.comparison.app n).f i) :=
  (S.isResolutionStage n).term_epi i

/-- Every successor map in a resolving tower is monomorphic. -/
instance step_mono (S : Resolution P K) (n : ℕ) : Mono (S.step n) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  infer_instance

/-- The degreewise cokernel of a successor map belongs to `P`. -/
theorem step_cokernel_mem (S : Resolution P K) (n : ℕ) (i : ℤ) :
    P (cokernel ((S.step n).f i)) :=
  S.cokernel_mem n i

/-- The chosen comparisons commute with the successor maps of the two
towers. -/
@[reassoc, stacks 06XX]
theorem comparison_naturality (S : Resolution P K) (n : ℕ) :
    S.step n ≫ S.comparison.app (n + 1) =
      S.comparison.app n ≫ UpperTruncation.step K n := by
  simpa only [step, diagram_step] using
    S.comparison.naturality (homOfLE (Nat.le_add_right n 1))

/-- The stage-to-target maps commute with the successor maps. -/
@[reassoc (attr := simp), stacks 06XX]
theorem step_comp_toTarget (S : Resolution P K) (n : ℕ) :
    S.step n ≫ S.toTarget (n + 1) = S.toTarget n := by
  dsimp [toTarget]
  rw [← Category.assoc, comparison_naturality, Category.assoc, step_comp_ιTruncLE]

/-- The full naturality equation used to assemble the canonical cocone. -/
@[stacks 06XX]
theorem toTarget_naturality (S : Resolution P K) (n : ℕ) :
    S.tower.map (homOfLE (Nat.le_add_right n 1)) ≫ S.toTarget (n + 1) =
      S.toTarget n ≫
        ((Functor.const ℕ).obj K).map (homOfLE (Nat.le_add_right n 1)) := by
  change S.step n ≫ S.toTarget (n + 1) = S.toTarget n ≫ 𝟙 K
  simpa only [Category.comp_id] using S.step_comp_toTarget n

/-- The canonical cocone from an upper-truncation resolution to its target
complex. -/
@[stacks 06XX]
noncomputable def cocone (S : Resolution P K) : Cocone S.tower where
  pt := K
  ι := NatTrans.ofSequence (fun n => S.toTarget n) S.toTarget_naturality

/-- The leg of the canonical resolution cocone is the chosen stage-to-target
map. -/
@[simp, stacks 06XX]
theorem cocone_ι_app (S : Resolution P K) (n : ℕ) :
    S.cocone.ι.app n = S.toTarget n := rfl

/-- The canonical morphism from the colimit of an upper-truncation resolution
to its target complex. -/
@[stacks 06XX]
noncomputable abbrev fromColimit (S : Resolution P K) [HasColimit S.tower] :
    colimit S.tower ⟶ K :=
  colimit.desc S.tower S.cocone

/-- The colimit comparison restricts to the chosen map on every stage. -/
@[reassoc (attr := simp), stacks 06XX]
theorem ι_comp_fromColimit (S : Resolution P K) [HasColimit S.tower] (n : ℕ) :
    colimit.ι S.tower n ≫ S.fromColimit = S.toTarget n := by
  exact colimit.ι_desc S.cocone n

/-- Maps out of the colimit are equal when they agree on all stage
inclusions. -/
@[stacks 06XX]
theorem hom_ext (S : Resolution P K) [HasColimit S.tower]
    {X : CochainComplex A ℤ} {f g : colimit S.tower ⟶ X}
    (h : ∀ n : ℕ, colimit.ι S.tower n ≫ f = colimit.ι S.tower n ≫ g) :
    f = g := by
  exact colimit.hom_ext h

/-- A map out of the colimit is the canonical comparison when it has the
canonical restriction to every stage. -/
@[stacks 06XX]
theorem eq_fromColimit_of_ι_comp (S : Resolution P K) [HasColimit S.tower]
    {γ : colimit S.tower ⟶ K}
    (hγ : ∀ n : ℕ, colimit.ι S.tower n ≫ γ = S.toTarget n) :
    γ = S.fromColimit := by
  apply S.hom_ext
  intro n
  rw [hγ n, S.ι_comp_fromColimit]

/-- Characterization of the canonical comparison from the colimit. -/
@[stacks 06XX]
theorem eq_fromColimit_iff (S : Resolution P K) [HasColimit S.tower]
    {γ : colimit S.tower ⟶ K} :
    γ = S.fromColimit ↔
      ∀ n : ℕ, colimit.ι S.tower n ≫ γ = S.toTarget n := by
  constructor
  · rintro rfl n
    exact S.ι_comp_fromColimit n
  · exact S.eq_fromColimit_of_ι_comp

end Resolution

namespace Construction

open CochainComplex.Minus.TermsIn.Construction
open scoped ZeroObject

variable (P : ObjectProperty A)
variable (covers : ∀ X : A, Cover P X)

/-- The relative version of a bounded replacement stage retains the inclusion
of a specified source complex. The new summand, rather than the old term, is
used to cover the pullback of cycles. -/
structure RelativeStage {L K : ChainComplex A ℕ} (f : L ⟶ K) (n : ℕ)
    extends CochainComplex.Minus.TermsIn.Construction.Stage K n where
  inclusion : L.X n ⟶ obj
  previousInclusion : L.X (n - 1) ⟶ next
  inclusion_outgoing : inclusion ≫ outgoing = L.d n (n - 1) ≫ previousInclusion
  inclusion_comparison : inclusion ≫ comparison = f.f n

namespace RelativeStage

variable {P covers} {L K : ChainComplex A ℕ} {f : L ⟶ K} {n : ℕ}

/-- The old differential lands in the cycle pullback of the next stage. -/
def toPullback (s : RelativeStage f n) :
    L.X (n + 1) ⟶ pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
  pullback.lift
    (kernel.lift s.outgoing (L.d (n + 1) n ≫ s.inclusion) (by
      rw [Category.assoc, s.inclusion_outgoing, ← Category.assoc]
      simp))
    (f.f (n + 1)) (by
      simp only [Category.assoc, kernel.lift_ι_assoc, s.inclusion_comparison]
      exact (f.comm (n + 1) n).symm)

/-- Adjoin a cover without changing the prescribed old term. -/
def cover (s : RelativeStage f n) :
    L.X (n + 1) ⊞ (covers
      (pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n))).obj ⟶
      pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
  biprod.desc s.toPullback (covers _).π

instance cover_epi (s : RelativeStage f n) : Epi (cover (covers := covers) s) := by
  letI := (covers (pullback (kernel.ι s.outgoing ≫ s.comparison)
    (K.d (n + 1) n))).epi
  dsimp [cover]
  infer_instance

def successor (s : RelativeStage f n) : RelativeStage f (n + 1) where
  next := s.obj
  obj := L.X (n + 1) ⊞ (covers
    (pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n))).obj
  outgoing := cover (covers := covers) s ≫ pullback.fst _ _ ≫ kernel.ι s.outgoing
  comparison := cover (covers := covers) s ≫ pullback.snd _ _
  inclusion := biprod.inl
  previousInclusion := s.inclusion
  inclusion_outgoing := by simp [cover, toPullback]
  inclusion_comparison := by simp [cover, toPullback]

end RelativeStage

variable {L K : ChainComplex A ℕ} (f : L ⟶ K)

/-- Relative bounded replacements are built by an ordinary recursion on
natural numbers from the supplied covers. -/
def relativeStage : (n : ℕ) → RelativeStage f n
  | 0 =>
    { next := 0
      obj := L.X 0 ⊞ (covers (K.X 0)).obj
      outgoing := 0
      comparison := biprod.desc (f.f 0) (covers (K.X 0)).π
      inclusion := biprod.inl
      previousInclusion := 0
      inclusion_outgoing := by simp
      inclusion_comparison := by simp }
  | n + 1 => RelativeStage.successor (covers := covers) (relativeStage n)

theorem relativeStage_cyclesLift (n : ℕ) :
    CyclesLift (relativeStage P covers f n).toStage := by
  cases n with
  | zero =>
    intro T x hx
    letI := (covers (K.X 0)).epi
    haveI : Epi (relativeStage P covers f 0).comparison := by
      change Epi (biprod.desc (f.f 0) (covers (K.X 0)).π)
      infer_instance
    obtain ⟨T', e, he, y, hy⟩ := surjective_up_to_refinements_of_epi
      (relativeStage P covers f 0).comparison x
    exact ⟨T', e, he, y, by simp [relativeStage], hy⟩
  | succ n =>
    intro T x hx
    let s := relativeStage P covers f n
    have hx' : x ≫ K.d (n + 1) n = 0 := by simpa using hx
    let p : T ⟶ pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
      pullback.lift (0 : T ⟶ kernel s.outgoing) x (by simpa using hx'.symm)
    obtain ⟨T', e, he, y, hy⟩ := surjective_up_to_refinements_of_epi
      (RelativeStage.cover (covers := covers) s) p
    refine ⟨T', e, he, y, ?_, ?_⟩
    · change y ≫ (RelativeStage.cover (covers := covers) s ≫
        pullback.fst _ _ ≫ kernel.ι _) = 0
      rw [← Category.assoc, ← hy]
      simp [p, Category.assoc]
    · change e ≫ x = y ≫ (RelativeStage.cover (covers := covers) s ≫ pullback.snd _ _)
      rw [← Category.assoc, ← hy]
      simp [p, Category.assoc]

theorem relativeStage_comparison_epi (n : ℕ) :
    Epi (relativeStage P covers f n).comparison := by
  cases n with
  | zero =>
    letI := (covers (K.X 0)).epi
    change Epi (biprod.desc (f.f 0) (covers (K.X 0)).π)
    infer_instance
  | succ n =>
    let s := relativeStage P covers f n
    letI := next_projection_epi s.toStage (relativeStage_cyclesLift P covers f n)
    change Epi (RelativeStage.cover (covers := covers) s ≫ pullback.snd _ _)
    infer_instance

theorem relativeStage_differential_sq (n : ℕ) :
    (relativeStage P covers f (n + 2)).outgoing ≫
      (relativeStage P covers f (n + 1)).outgoing = 0 := by
  change (RelativeStage.cover (covers := covers) _ ≫ pullback.fst _ _ ≫
    kernel.ι (relativeStage P covers f (n + 1)).outgoing) ≫ _ = 0
  simp

def relativeNatComplex : ChainComplex A ℕ :=
  ChainComplex.of (fun n => (relativeStage P covers f n).obj)
    (fun n => (relativeStage P covers f (n + 1)).outgoing)
    (relativeStage_differential_sq P covers f)

theorem relativeNatComparison_comm (n : ℕ) :
    (relativeStage P covers f (n + 1)).comparison ≫ K.d (n + 1) n =
      (relativeNatComplex P covers f).d (n + 1) n ≫
        (relativeStage P covers f n).comparison := by
  simp only [relativeNatComplex, ChainComplex.of_d]
  change (RelativeStage.cover (covers := covers) _ ≫ pullback.snd _ _) ≫ _ =
    (RelativeStage.cover (covers := covers) _ ≫ pullback.fst _ _ ≫ kernel.ι _) ≫ _
  simp only [Category.assoc, pullback.condition]

def relativeNatComparison : relativeNatComplex P covers f ⟶ K :=
  ChainComplex.ofHom (fun n => (relativeStage P covers f n).comparison)
    (relativeNatComparison_comm P covers f)

def relativeNatInclusion : L ⟶ relativeNatComplex P covers f :=
  ChainComplex.ofHom (fun n => (relativeStage P covers f n).inclusion) (by
    intro n
    simp only [relativeNatComplex, ChainComplex.of_d]
    let s := relativeStage P covers f n
    change (biprod.inl : L.X (n + 1) ⟶ _) ≫
      (RelativeStage.cover (covers := covers) s ≫ pullback.fst _ _ ≫
        kernel.ι s.outgoing) = L.d (n + 1) n ≫ s.inclusion
    simp [RelativeStage.cover, RelativeStage.toPullback])

@[reassoc (attr := simp)]
theorem relativeNatInclusion_comparison :
    relativeNatInclusion P covers f ≫ relativeNatComparison P covers f = f := by
  ext n
  exact (relativeStage P covers f n).inclusion_comparison

theorem relativeStage_boundary_lift (n : ℕ)
    {T : A} (x : T ⟶ (relativeStage P covers f n).obj)
    (hx : x ≫ (relativeStage P covers f n).outgoing = 0)
    (y : T ⟶ K.X (n + 1))
    (hxy : x ≫ (relativeStage P covers f n).comparison = y ≫ K.d (n + 1) n) :
    ∃ (T' : A) (e : T' ⟶ T) (_ : Epi e)
      (z : T' ⟶ (relativeStage P covers f (n + 1)).obj),
      e ≫ x = z ≫ (relativeStage P covers f (n + 1)).outgoing := by
  let s := relativeStage P covers f n
  let p : T ⟶ pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
    pullback.lift (kernel.lift _ x hx) y (by simpa using hxy)
  obtain ⟨T', e, he, z, hz⟩ := surjective_up_to_refinements_of_epi
    (RelativeStage.cover (covers := covers) s) p
  refine ⟨T', e, he, z, ?_⟩
  change e ≫ x = z ≫ (RelativeStage.cover (covers := covers) s ≫
    pullback.fst _ _ ≫ kernel.ι _)
  rw [← Category.assoc, ← hz]
  simp [p, Category.assoc]

/-- The relative recursion has the same cycle and boundary lifting properties
as the absolute bounded replacement. No comparison map is selected. -/
theorem relativeNatComparison_quasiIso : QuasiIso (relativeNatComparison P covers f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hout : ∀ (n : ℕ) {T : A} (x : T ⟶ (relativeStage P covers f n).obj),
      x ≫ (relativeNatComplex P covers f).d n (n - 1) = 0 ↔
        x ≫ (relativeStage P covers f n).outgoing = 0 := by
    intro n T x
    cases n with
    | zero => simp [relativeNatComplex, relativeStage]
    | succ n => simp [relativeNatComplex, ChainComplex.of_d]
  have hi : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have hk : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
    | succ n => apply (ComplexShape.down ℕ).next_eq'; simp
  have hm : Mono (HomologicalComplex.homologyMap (relativeNatComparison P covers f) n) := by
    apply (HomologicalComplex.mono_homologyMap_iff_up_to_refinements
      (relativeNatComparison P covers f) (n + 1) n (n - 1) hi hk).2
    intro T x hx y hxy
    simpa only [relativeNatComplex, ChainComplex.of_d] using
      relativeStage_boundary_lift P covers f n x ((hout n x).1 hx) y hxy
  have he : Epi (HomologicalComplex.homologyMap (relativeNatComparison P covers f) n) := by
    apply (HomologicalComplex.epi_homologyMap_iff_up_to_refinements
      (relativeNatComparison P covers f) (n + 1) n (n - 1) hi hk).2
    intro T y hy
    obtain ⟨T', e, he, x, hx, hxy⟩ := relativeStage_cyclesLift P covers f n y hy
    exact ⟨T', e, he, x, (hout n x).2 hx, 0,
      by simpa [relativeNatComparison] using hxy⟩
  exact isIso_of_mono_of_epi _

end Construction

namespace Construction

open scoped ZeroObject


theorem bound_hasLift (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    {N : ChainComplex A ℕ} (f : K.restriction (ComplexShape.embeddingUpIntLE a) ⟶ N) :
    (ComplexShape.embeddingUpIntLE a).HasLift f := by
  letI := hK
  intro j hj i hi
  exact (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
    (hj.notMem hi)).eq_of_src _ _

/-- The specified restriction-extension comparison of a supported complex. -/
def boundUnit (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    K ⟶ (K.restriction (ComplexShape.embeddingUpIntLE a)).extend
      (ComplexShape.embeddingUpIntLE a) :=
  (ComplexShape.embeddingUpIntLE a).liftExtend (𝟙 _)
    (bound_hasLift a K hK (𝟙 _))

instance boundUnit_isIso (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    IsIso (boundUnit a K hK) := by
  letI := hK
  haveI : ∀ i, IsIso ((boundUnit a K hK).f i) := by
    intro i
    by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
    · obtain ⟨n, hn⟩ := hi
      exact ((ComplexShape.embeddingUpIntLE a).isIso_liftExtend_f_iff
        (𝟙 _) (bound_hasLift a K hK (𝟙 _)) hn).2 inferInstance
    · exact (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
        (by simpa using hi)).isIso
        (HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE a) i
          (by simpa using hi)) _
  exact HomologicalComplex.Hom.isIso_of_components _

variable (P : ObjectProperty A)
variable (covers : ∀ X : A, CochainComplex.Minus.TermsIn.Construction.Cover P X)
variable (a : ℤ) {L K : CochainComplex A ℤ} (f : L ⟶ K)

def relativeComplex : CochainComplex A ℤ :=
  (relativeNatComplex P covers
    (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).extend
      (ComplexShape.embeddingUpIntLE a)

def relativeComparison (hK : K.IsStrictlyLE a) : relativeComplex P covers a f ⟶ K :=
  HomologicalComplex.extendMap (relativeNatComparison P covers
    (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)))
      (ComplexShape.embeddingUpIntLE a) ≫ inv (boundUnit a K hK)

def relativeInclusion (hL : L.IsStrictlyLE a) : L ⟶ relativeComplex P covers a f :=
  (ComplexShape.embeddingUpIntLE a).liftExtend
    (relativeNatInclusion P covers
      (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)))
    (bound_hasLift a L hL _)

@[reassoc (attr := simp)]
theorem relativeInclusion_comparison (hL : L.IsStrictlyLE a) (hK : K.IsStrictlyLE a) :
    relativeInclusion P covers a f hL ≫ relativeComparison P covers a f hK = f := by
  apply (cancel_mono (boundUnit a K hK)).1
  simp only [relativeComparison, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  ext i
  by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    simp only [HomologicalComplex.comp_f, relativeInclusion, boundUnit,
      ComplexShape.Embedding.liftExtend_f _ _ _ hn,
      HomologicalComplex.extendMap_f _ _ hn, Category.assoc, Iso.inv_hom_id_assoc]
    have h := congrArg (fun g => g.f n)
      (relativeNatInclusion_comparison P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)))
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      HomologicalComplex.restrictionMap_f' f (ComplexShape.embeddingUpIntLE a) hn,
      Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] using congrArg
        (fun g => (L.restrictionXIso (ComplexShape.embeddingUpIntLE a) hn).inv ≫ g ≫
          ((K.restriction (ComplexShape.embeddingUpIntLE a)).extendXIso
            (ComplexShape.embeddingUpIntLE a) hn).inv) h
  · exact (HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE a) i
      (by simpa using hi)).eq_of_tgt _ _

instance relativeComplex_strictlyLE : (relativeComplex P covers a f).IsStrictlyLE a := by
  dsimp [relativeComplex]
  infer_instance

theorem relativeComparison_quasiIso (hK : K.IsStrictlyLE a) :
    QuasiIso (relativeComparison P covers a f hK) := by
  letI := relativeNatComparison_quasiIso P covers
    (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))
  dsimp only [relativeComparison]
  infer_instance

theorem relativeComparison_epi_f (hK : K.IsStrictlyLE a) (i : ℤ) :
    Epi ((relativeComparison P covers a f hK).f i) := by
  letI := hK
  by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    haveI : Epi ((HomologicalComplex.extendMap (relativeNatComparison P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)))
          (ComplexShape.embeddingUpIntLE a)).f i) := by
      rw [HomologicalComplex.extendMap_f _ _ hn]
      letI := relativeStage_comparison_epi P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)) n
      change Epi (_ ≫ (relativeStage P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a)) n).comparison ≫ _)
      infer_instance
    dsimp only [relativeComparison, HomologicalComplex.comp_f]
    infer_instance
  · exact (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
      (by simpa using hi)).epi _

theorem relativeNatInclusion_splitMono (n : ℕ) :
    IsSplitMono ((relativeNatInclusion P covers
      (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).f n) := by
  cases n <;> change IsSplitMono (biprod.inl : _ ⟶ _ ⊞ _) <;> infer_instance

theorem relativeInclusion_splitMono (hL : L.IsStrictlyLE a) (i : ℤ) :
    IsSplitMono ((relativeInclusion P covers a f hL).f i) := by
  letI := hL
  by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [relativeInclusion, ComplexShape.Embedding.liftExtend_f _ _ _ hn]
    letI := relativeNatInclusion_splitMono P covers a f n
    infer_instance
  · exact IsSplitMono.mk' ⟨0, by
      exact (L.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
        (by simpa using hi)).eq_of_src _ _⟩

variable [P.IsClosedUnderFiniteCoproducts]

local instance prop_iso : P.IsClosedUnderIsomorphisms :=
  IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms P

theorem relativeNatInclusion_cokernel_mem (n : ℕ) :
    P (cokernel ((relativeNatInclusion P covers
      (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).f n)) := by
  cases n with
  | zero =>
    change P (cokernel (biprod.inl : _ ⟶ _ ⊞ (covers _).obj))
    exact P.prop_of_iso cokernelBiprodInlIso.symm (covers _).mem
  | succ n =>
    change P (cokernel (biprod.inl : _ ⟶ _ ⊞ (covers _).obj))
    exact P.prop_of_iso cokernelBiprodInlIso.symm (covers _).mem

theorem relativeInclusion_cokernel_mem (hL : L.IsStrictlyLE a) (i : ℤ) :
    P (cokernel ((relativeInclusion P covers a f hL).f i)) := by
  by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := cokernel.mapIso (f := (relativeInclusion P covers a f hL).f i)
      ((relativeNatInclusion P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).f n)
      (L.restrictionXIso (ComplexShape.embeddingUpIntLE a) hn).symm
      ((relativeNatComplex P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).extendXIso
          (ComplexShape.embeddingUpIntLE a) hn)
      (by simp [relativeInclusion, ComplexShape.Embedding.liftExtend_f _ _ _ hn])
    exact P.prop_of_iso e.symm (relativeNatInclusion_cokernel_mem P covers a f n)
  · have hz : IsZero ((relativeComplex P covers a f).X i) :=
      HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE a) i
        (by simpa using hi)
    haveI : Epi ((relativeInclusion P covers a f hL).f i) := hz.epi _
    exact P.prop_of_isInitial _ (isZero_cokernel_of_epi _).isInitial

theorem relativeComplex_term_mem (hL : ∀ i, P (L.X i)) (i : ℤ) :
    P ((relativeComplex P covers a f).X i) := by
  by_cases hi : ∃ n, (ComplexShape.embeddingUpIntLE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    apply P.prop_of_iso
      ((relativeNatComplex P covers
        (HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE a))).extendXIso
          (ComplexShape.embeddingUpIntLE a) hn).symm
    cases n with
    | zero =>
      change P (_ ⊞ (covers _).obj)
      exact P.prop_of_isColimit_binaryCofan
        (BinaryBiproduct.isColimit _ _) (hL _) (covers _).mem
    | succ n =>
      change P (_ ⊞ (covers _).obj)
      exact P.prop_of_isColimit_binaryCofan
        (BinaryBiproduct.isColimit _ _) (hL _) (covers _).mem
  · exact P.prop_of_isInitial _
      (HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE a) i
        (by simpa using hi)).isInitial

end Construction

namespace Construction

open scoped ZeroObject

variable (P : ObjectProperty A)
variable (covers : ∀ X : A, CochainComplex.Minus.TermsIn.Construction.Cover P X)
variable [P.IsClosedUnderFiniteCoproducts]

local instance prop_iso_tower : P.IsClosedUnderIsomorphisms :=
  IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms P

/-- One stage uses the existing bounded epimorphic replacement predicate. -/
abbrev ResolvingStage (K : CochainComplex A ℤ) (n : ℕ) :=
  { R : Over (UpperTruncation.stage K n) //
      CochainComplex.Minus.TermsIn.Bounded.QuasiIso.Epi P (UpperTruncation.index n)
        (UpperTruncation.stage K n) R.left R.hom }

def initialStage (K : CochainComplex A ℤ) : ResolvingStage P K 0 :=
  ⟨Over.mk (CochainComplex.Minus.TermsIn.Construction.comparison P covers (0 : A)
    (isZero_zero A) (UpperTruncation.index 0) (UpperTruncation.stage K 0) inferInstance),
    { strictlyLE := by
        change (CochainComplex.Minus.TermsIn.Construction.complex P covers (0 : A)
          (isZero_zero A) (UpperTruncation.index 0)
          (UpperTruncation.stage K 0)).IsStrictlyLE (UpperTruncation.index 0)
        infer_instance
      term_mem := CochainComplex.Minus.TermsIn.Construction.term_mem P covers (0 : A)
        (isZero_zero A) (P.prop_of_isInitial _ (isZero_zero A).isInitial)
        (UpperTruncation.index 0) (UpperTruncation.stage K 0)
      quasiIso := CochainComplex.Minus.TermsIn.Construction.comparison_quasiIso P covers
        (0 : A) (isZero_zero A) (UpperTruncation.index 0)
        (UpperTruncation.stage K 0) inferInstance
      term_epi := CochainComplex.Minus.TermsIn.Construction.comparison_epi_f P covers
        (0 : A) (isZero_zero A) (UpperTruncation.index 0)
        (UpperTruncation.stage K 0) inferInstance }⟩

def nextStage {K : CochainComplex A ℤ} {n : ℕ} (S : ResolvingStage P K n) :
    ResolvingStage P K (n + 1) :=
  ⟨Over.mk (relativeComparison P covers (UpperTruncation.index (n + 1))
    (S.val.hom ≫ UpperTruncation.step K n) inferInstance),
    { strictlyLE := by
        change (relativeComplex P covers (UpperTruncation.index (n + 1))
          (S.val.hom ≫ UpperTruncation.step K n)).IsStrictlyLE
            (UpperTruncation.index (n + 1))
        infer_instance
      term_mem := relativeComplex_term_mem P covers (UpperTruncation.index (n + 1))
        (S.val.hom ≫ UpperTruncation.step K n) S.property.term_mem
      quasiIso := relativeComparison_quasiIso P covers (UpperTruncation.index (n + 1))
        (S.val.hom ≫ UpperTruncation.step K n) inferInstance
      term_epi := relativeComparison_epi_f P covers (UpperTruncation.index (n + 1))
        (S.val.hom ≫ UpperTruncation.step K n) inferInstance }⟩

def stages (K : CochainComplex A ℤ) : (n : ℕ) → ResolvingStage P K n
  | 0 => initialStage P covers K
  | n + 1 => nextStage P covers (stages K n)

theorem stage_bound_succ (K : CochainComplex A ℤ) (n : ℕ) :
    (stages P covers K n).val.left.IsStrictlyLE (UpperTruncation.index (n + 1)) := by
  letI := (stages P covers K n).property.strictlyLE
  exact (stages P covers K n).val.left.isStrictlyLE_of_le
    (UpperTruncation.index n) (UpperTruncation.index (n + 1))
    (UpperTruncation.index_le_succ n)

def resolutionStep (K : CochainComplex A ℤ) (n : ℕ) :
    (stages P covers K n).val.left ⟶ (stages P covers K (n + 1)).val.left :=
  relativeInclusion P covers (UpperTruncation.index (n + 1))
    ((stages P covers K n).val.hom ≫ UpperTruncation.step K n)
    (stage_bound_succ P covers K n)

theorem resolutionStep_comparison (K : CochainComplex A ℤ) (n : ℕ) :
    resolutionStep P covers K n ≫ (stages P covers K (n + 1)).val.hom =
      (stages P covers K n).val.hom ≫ UpperTruncation.step K n := by
  exact relativeInclusion_comparison P covers (UpperTruncation.index (n + 1))
    ((stages P covers K n).val.hom ≫ UpperTruncation.step K n)
    (stage_bound_succ P covers K n) inferInstance

/-- An upper-resolution tower constructed from the supplied covers by two
natural-number recursions. In particular, no tower is selected from
`exists_resolution`. -/
def resolution (K : CochainComplex A ℤ) : UpperTruncation.Resolution P K where
  left := Functor.ofSequence (resolutionStep P covers K)
  right := Discrete.mk PUnit.unit
  hom := NatTrans.ofSequence (fun n => (stages P covers K n).val.hom) (by
    intro n
    change (Functor.ofSequence (resolutionStep P covers K)).map
        (homOfLE (Nat.le_add_right n 1)) ≫ (stages P covers K (n + 1)).val.hom =
      (stages P covers K n).val.hom ≫ (UpperTruncation.diagram K).map
        (homOfLE (Nat.le_add_right n 1))
    simpa only [Functor.ofSequence_map_homOfLE_succ, UpperTruncation.diagram_step] using
      resolutionStep_comparison P covers K n)
  isResolutionStage n := (stages P covers K n).property
  termwiseSplitMono n i := by
    change IsSplitMono
      (((Functor.ofSequence (resolutionStep P covers K)).map
        (homOfLE (Nat.le_add_right n 1))).f i)
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact relativeInclusion_splitMono P covers (UpperTruncation.index (n + 1))
      ((stages P covers K n).val.hom ≫ UpperTruncation.step K n)
      (stage_bound_succ P covers K n) i
  cokernel_mem n i := by
    change P (cokernel
      (((Functor.ofSequence (resolutionStep P covers K)).map
        (homOfLE (Nat.le_add_right n 1))).f i))
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact relativeInclusion_cokernel_mem P covers (UpperTruncation.index (n + 1))
      ((stages P covers K n).val.hom ≫ UpperTruncation.step K n)
      (stage_bound_succ P covers K n) i

end Construction

/-- 06XX (Lemma 13.29.1): every cochain complex has an upper-truncation
resolution when `P` contains zero, is closed under finite coproducts, and
admits epimorphic covers. -/
@[stacks 06XX]
theorem exists_resolution (P : ObjectProperty A) [P.ContainsZero]
    [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    (K : CochainComplex A ℤ) : Nonempty (Resolution P K) := by
  classical
  choose Y hY π hπ using (HasEpiCover.exists_epi (P := P))
  exact ⟨Construction.resolution P (fun X => ⟨Y X, π X, hY X, hπ X⟩) K⟩

end CochainComplex.UpperTruncation
