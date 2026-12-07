module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Existence of Bounded-Above Replacements

This file states both the source-facing existence results and their canonical left-resolution
forms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject

universe v u

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A) [P.ContainsZero] [P.HasEpiCover]

namespace Construction

noncomputable section

omit [P.ContainsZero] [P.HasEpiCover]

/-- The object and morphism of an epi cover are data; its membership and epimorphism laws
are separate propositions. The recursive construction receives these covers explicitly. -/
structure Cover (X : A) where
  obj : A
  π : obj ⟶ X
  mem : P obj
  epi : Epi π

variable (covers : ∀ X : A, Cover P X)

def cover (X : A) : { Y : A // P Y ∧ ∃ f : Y ⟶ X, Epi f } :=
  ⟨(covers X).obj, (covers X).mem, (covers X).π, (covers X).epi⟩

def coverMap (X : A) : (cover P covers X).val ⟶ X :=
  (covers X).π

instance coverMap_epi (X : A) : Epi (coverMap P covers X) :=
  (covers X).epi

/-- A stage retains the outgoing differential, whose kernel is used at the next step. -/
structure Stage (K : ChainComplex A ℕ) (n : ℕ) where
  next : A
  obj : A
  outgoing : obj ⟶ next
  comparison : obj ⟶ K.X n

def next {K : ChainComplex A ℕ} {n : ℕ} (s : Stage K n) : Stage K (n + 1) where
  next := s.obj
  obj := (cover P covers (pullback (kernel.ι s.outgoing ≫ s.comparison)
    (K.d (n + 1) n))).val
  outgoing := coverMap P covers _ ≫ pullback.fst _ _ ≫ kernel.ι s.outgoing
  comparison := coverMap P covers _ ≫ pullback.snd _ _

def stage (K : ChainComplex A ℕ) : (n : ℕ) → Stage K n
  | 0 => ⟨0, (cover P covers (K.X 0)).val, 0, coverMap P covers _⟩
  | n + 1 => next P covers (stage K n)

/-- Cycle surjectivity, expressed without choosing lifts as data. -/
def CyclesLift {K : ChainComplex A ℕ} {n : ℕ} (s : Stage K n) : Prop :=
  ∀ ⦃T : A⦄ (x : T ⟶ K.X n), x ≫ K.d n (n - 1) = 0 →
    ∃ (T' : A) (e : T' ⟶ T) (_ : Epi e) (y : T' ⟶ s.obj),
      y ≫ s.outgoing = 0 ∧ e ≫ x = y ≫ s.comparison

set_option backward.isDefEq.respectTransparency false in
/-- The initial cover lifts cycles since the outgoing differential is zero. -/
theorem cyclesLift_zero (K : ChainComplex A ℕ) :
    CyclesLift (stage P covers K 0) := by
  intro T x hx
  obtain ⟨T', e, he, y, hy⟩ := surjective_up_to_refinements_of_epi
    (coverMap P covers (K.X 0)) x
  exact ⟨T', e, he, y, by simp [stage], hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- A target cycle maps to the pullback with zero first coordinate. Thus the next
cover lifts cycles, independently of any choices of preceding lifts. -/
theorem cyclesLift_next {K : ChainComplex A ℕ} {n : ℕ} (s : Stage K n) :
    CyclesLift (next P covers s) := by
  intro T x hx
  have hx' : x ≫ K.d (n + 1) n = 0 := by simpa using hx
  let p : T ⟶ pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
    pullback.lift (0 : T ⟶ kernel s.outgoing) x (by simpa using hx'.symm)
  obtain ⟨T', e, he, y, hy⟩ := surjective_up_to_refinements_of_epi
    (coverMap P covers _) p
  refine ⟨T', e, he, y, ?_, ?_⟩
  · change y ≫ (coverMap P covers _ ≫ pullback.fst _ _ ≫ kernel.ι _) = 0
    rw [← Category.assoc, ← hy]
    simp [p, Category.assoc]
  · change e ≫ x = y ≫ (coverMap P covers _ ≫ pullback.snd _ _)
    rw [← Category.assoc, ← hy]
    simp [p, Category.assoc]

/-- The cycle-surjectivity invariant at every stage of the existing recursion. -/
theorem stage_cyclesLift (K : ChainComplex A ℕ) (n : ℕ) :
    CyclesLift (stage P covers K n) := by
  cases n with
  | zero => exact cyclesLift_zero P covers K
  | succ n => exact cyclesLift_next P covers (stage P covers K n)

set_option backward.isDefEq.respectTransparency false in
/-- Cycle surjectivity at one stage makes the next pullback projection epi. -/
theorem next_projection_epi {K : ChainComplex A ℕ} {n : ℕ}
    (s : Stage K n) (hs : CyclesLift s) :
    Epi (pullback.snd (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n)) := by
  apply (epi_iff_surjective_up_to_refinements _).2
  intro T x
  obtain ⟨T', e, he, y, hy, hxy⟩ := hs (x ≫ K.d (n + 1) n) (by
    simp [Category.assoc])
  let p : T' ⟶ pullback (kernel.ι s.outgoing ≫ s.comparison) (K.d (n + 1) n) :=
    pullback.lift (kernel.lift s.outgoing y hy) (e ≫ x) (by
      simpa [Category.assoc] using hxy.symm)
  exact ⟨T', e, he, p, by simp [p]⟩

/-- Compose the epi pullback projection with the supplied epi cover. -/
theorem next_comparison_epi {K : ChainComplex A ℕ} {n : ℕ}
    (s : Stage K n) (hs : CyclesLift s) : Epi (next P covers s).comparison := by
  letI := next_projection_epi s hs
  change Epi (coverMap P covers _ ≫ pullback.snd _ _)
  infer_instance

theorem stage_comparison_epi (K : ChainComplex A ℕ) (n : ℕ) :
    Epi (stage P covers K n).comparison := by
  cases n with
  | zero => exact coverMap_epi P covers _
  | succ n => exact next_comparison_epi P covers _ (stage_cyclesLift P covers K n)

theorem differential_sq (K : ChainComplex A ℕ) (n : ℕ) :
    (stage P covers K (n + 2)).outgoing ≫ (stage P covers K (n + 1)).outgoing = 0 := by
  change (coverMap P covers _ ≫ pullback.fst _ _ ≫
    kernel.ι (stage P covers K (n + 1)).outgoing) ≫ _ = 0
  simp

def natComplex (K : ChainComplex A ℕ) : ChainComplex A ℕ :=
  ChainComplex.of (fun n => (stage P covers K n).obj)
    (fun n => (stage P covers K (n + 1)).outgoing) (differential_sq P covers K)

theorem comparison_comm (K : ChainComplex A ℕ) (n : ℕ) :
    (stage P covers K (n + 1)).comparison ≫ K.d (n + 1) n =
      (natComplex P covers K).d (n + 1) n ≫ (stage P covers K n).comparison := by
  simp only [natComplex, ChainComplex.of_d]
  change (coverMap P covers _ ≫ pullback.snd _ _) ≫ _ =
    (coverMap P covers _ ≫ pullback.fst _ _ ≫ kernel.ι _) ≫ _
  simp only [Category.assoc, pullback.condition]

def natComparison (K : ChainComplex A ℕ) : natComplex P covers K ⟶ K :=
  ChainComplex.ofHom (fun n => (stage P covers K n).comparison) (comparison_comm P covers K)

set_option backward.isDefEq.respectTransparency false in
/-- The next cover makes every cycle whose image is a boundary a boundary,
after an epimorphic refinement. -/
theorem stage_boundary_lift (K : ChainComplex A ℕ) (n : ℕ)
    {T : A} (x : T ⟶ (stage P covers K n).obj)
    (hx : x ≫ (stage P covers K n).outgoing = 0)
    (y : T ⟶ K.X (n + 1))
    (hxy : x ≫ (stage P covers K n).comparison = y ≫ K.d (n + 1) n) :
    ∃ (T' : A) (e : T' ⟶ T) (_ : Epi e)
      (z : T' ⟶ (stage P covers K (n + 1)).obj),
      e ≫ x = z ≫ (stage P covers K (n + 1)).outgoing := by
  let p : T ⟶ pullback (kernel.ι (stage P covers K n).outgoing ≫
      (stage P covers K n).comparison) (K.d (n + 1) n) :=
    pullback.lift (kernel.lift _ x hx) y (by simpa using hxy)
  obtain ⟨T', e, he, z, hz⟩ := surjective_up_to_refinements_of_epi
    (coverMap P covers _) p
  refine ⟨T', e, he, z, ?_⟩
  change e ≫ x = z ≫ (coverMap P covers _ ≫ pullback.fst _ _ ≫ kernel.ι _)
  rw [← Category.assoc, ← hz]
  simp [p, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Cycle surjectivity and the next-step boundary lift give the homology isomorphism
in each degree of the assembled natural-number complex. -/
theorem natComparison_quasiIso (K : ChainComplex A ℕ) :
    QuasiIso (natComparison P covers K) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hout : ∀ (n : ℕ) {T : A} (x : T ⟶ (stage P covers K n).obj),
      x ≫ (natComplex P covers K).d n (n - 1) = 0 ↔
        x ≫ (stage P covers K n).outgoing = 0 := by
    intro n T x
    cases n with
    | zero => simp [natComplex, stage, ChainComplex.of.d]
    | succ n => simp [natComplex, ChainComplex.of_d]
  have hi : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have hk : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
    | succ n => apply (ComplexShape.down ℕ).next_eq'; simp
  have hm : Mono (HomologicalComplex.homologyMap (natComparison P covers K) n) := by
    apply (HomologicalComplex.mono_homologyMap_iff_up_to_refinements
      (natComparison P covers K) (n + 1) n (n - 1) hi hk).2
    intro T x hx y hxy
    simpa only [natComplex, ChainComplex.of_d] using
      stage_boundary_lift P covers K n x ((hout n x).1 hx) y hxy
  have he : Epi (HomologicalComplex.homologyMap (natComparison P covers K) n) := by
    apply (HomologicalComplex.epi_homologyMap_iff_up_to_refinements
      (natComparison P covers K) (n + 1) n (n - 1) hi hk).2
    intro T y hy
    obtain ⟨T', e, he, x, hx, hxy⟩ := stage_cyclesLift P covers K n y hy
    exact ⟨T', e, he, x, (hout n x).2 hx, 0, by simpa [natComparison] using hxy⟩
  exact isIso_of_mono_of_epi _

/-- Extension by zero, used only as an intermediate complex. -/
def rawComplex (a : ℤ) (K : CochainComplex A ℤ) : CochainComplex A ℤ :=
  (natComplex P covers (K.restriction (ComplexShape.embeddingUpIntLE a))).extend
    (ComplexShape.embeddingUpIntLE a)

/-- The opposite of the chain comparison can be extended by Mathlib's lift construction. -/
def opComparison (a : ℤ) (K : CochainComplex A ℤ) :
    K.op.restriction (ComplexShape.embeddingUpIntLE a).op ⟶
      (natComplex P covers (K.restriction (ComplexShape.embeddingUpIntLE a))).op :=
  (HomologicalComplex.opFunctor A (ComplexShape.down ℕ)).map
    (natComparison P covers (K.restriction (ComplexShape.embeddingUpIntLE a))).op

theorem opComparison_hasLift (a : ℤ) (K : CochainComplex A ℤ)
    (hK : K.IsStrictlyLE a) :
    (ComplexShape.embeddingUpIntLE a).op.HasLift (opComparison P covers a K) := by
  letI := hK
  intro j hj i hi
  apply ((K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
    (hj.notMem hi)).op).eq_of_src

/-- The augmentation of the raw extension is obtained by dualizing the explicit lift. -/
def rawComparison (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    rawComplex P covers a K ⟶ K :=
  ((HomologicalComplex.opInverse A (ComplexShape.up ℤ)).map
    ((ComplexShape.embeddingUpIntLE a).op.liftExtend (opComparison P covers a K)
      (opComparison_hasLift P covers a K hK) ≫
        (HomologicalComplex.extendOpIso _ (ComplexShape.embeddingUpIntLE a)).hom)).unop

set_option backward.isDefEq.respectTransparency false in
/-- Extending the opposite comparison preserves its quasi-isomorphism: the
identity on the restricted target extends to an isomorphism by the support bound. -/
theorem lift_opComparison_quasiIso (a : ℤ) (K : CochainComplex A ℤ)
    (hK : K.IsStrictlyLE a) :
    QuasiIso ((ComplexShape.embeddingUpIntLE a).op.liftExtend
      (opComparison P covers a K) (opComparison_hasLift P covers a K hK)) := by
  letI := hK
  let e := (ComplexShape.embeddingUpIntLE a).op
  let φ := opComparison P covers a K
  have hid : e.HasLift (𝟙 (K.op.restriction e)) := by
    intro j hj i hi
    apply ((K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) i
      (hj.notMem hi)).op).eq_of_src
  let η := e.liftExtend (𝟙 (K.op.restriction e)) hid
  have hη : IsIso η := by
    haveI : ∀ n, IsIso (η.f n) := by
      intro n
      by_cases hn : ∃ m, e.f m = n
      · obtain ⟨m, hm⟩ := hn
        exact (e.isIso_liftExtend_f_iff _ hid hm).2 inferInstance
      · have hsrc := (K.isZero_X_of_isStrictlySupported
          (ComplexShape.embeddingUpIntLE a) n (by simpa [e] using hn)).op
        have htgt := (K.op.restriction e).isZero_extend_X e n (by simpa using hn)
        exact hsrc.isIso htgt _
    exact HomologicalComplex.Hom.isIso_of_components η
  have hφ : QuasiIso φ := by
    dsimp [φ, opComparison]
    letI := natComparison_quasiIso P covers (K.restriction (ComplexShape.embeddingUpIntLE a))
    infer_instance
  have heq : η ≫ HomologicalComplex.extendMap φ e =
      e.liftExtend φ (opComparison_hasLift P covers a K hK) := by
    ext n
    by_cases hn : ∃ m, e.f m = n
    · obtain ⟨m, hm⟩ := hn
      simp [η, e, HomologicalComplex.comp_f, e.liftExtend_f _ _ hm,
        HomologicalComplex.extendMap_f _ _ hm]
    · exact ((K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) n
        (by simpa [e] using hn)).op).eq_of_src _ _
  rw [← heq]
  letI := hη
  letI := hφ
  infer_instance

/-- The raw comparison is the dual of an extended quasi-isomorphism. -/
theorem rawComparison_quasiIso (a : ℤ) (K : CochainComplex A ℤ)
    (hK : K.IsStrictlyLE a) : QuasiIso (rawComparison P covers a K hK) := by
  letI := lift_opComparison_quasiIso P covers a K hK
  change QuasiIso ((HomologicalComplex.unopFunctor A (ComplexShape.up ℤ).symm).map
    (((ComplexShape.embeddingUpIntLE a).op.liftExtend (opComparison P covers a K)
      (opComparison_hasLift P covers a K hK) ≫
        (HomologicalComplex.extendOpIso _ (ComplexShape.embeddingUpIntLE a)).hom).op))
  infer_instance

variable (Z : A) (hZ : IsZero Z)

/-- Use the supplied zero object outside the bound; no isomorphism-closure of `P` is needed. -/
def term (a : ℤ) (K : CochainComplex A ℤ) (n : ℤ) : A :=
  match (ComplexShape.embeddingUpIntLE a).r n with
  | none => Z
  | some m => (stage P covers (K.restriction (ComplexShape.embeddingUpIntLE a)) m).obj

def termIso (a : ℤ) (K : CochainComplex A ℤ) (n : ℤ) :
    term P covers Z a K n ≅ (rawComplex P covers a K).X n := by
  unfold term
  cases h : (ComplexShape.embeddingUpIntLE a).r n with
  | none => exact hZ.iso (HomologicalComplex.isZero_extend_X'
      (natComplex P covers (K.restriction (ComplexShape.embeddingUpIntLE a)))
      (ComplexShape.embeddingUpIntLE a) n h)
  | some m =>
    exact (HomologicalComplex.extendXIso
      (natComplex P covers (K.restriction (ComplexShape.embeddingUpIntLE a)))
      (ComplexShape.embeddingUpIntLE a)
      ((ComplexShape.embeddingUpIntLE a).f_eq_of_r_eq_some h)).symm

/-- Transport the raw differentials to the chosen zero representatives. -/
def complex (a : ℤ) (K : CochainComplex A ℤ) : CochainComplex A ℤ where
  X := term P covers Z a K
  d i j := (termIso P covers Z hZ a K i).hom ≫ (rawComplex P covers a K).d i j ≫
    (termIso P covers Z hZ a K j).inv
  shape i j hij := by simp [(rawComplex P covers a K).shape i j hij]
  d_comp_d' i j k _ _ := by simp [Category.assoc]

def complexIso (a : ℤ) (K : CochainComplex A ℤ) :
    complex P covers Z hZ a K ≅ rawComplex P covers a K :=
  HomologicalComplex.Hom.isoOfComponents (termIso P covers Z hZ a K) (by
    intro i j hij
    simp [complex, Category.assoc])

instance complex_strictlyLE (a : ℤ) (K : CochainComplex A ℤ) :
    (complex P covers Z hZ a K).IsStrictlyLE a := by
  letI : (rawComplex P covers a K).IsStrictlyLE a := by
    dsimp only [rawComplex]
    infer_instance
  exact HomologicalComplex.isStrictlySupported_of_iso (complexIso P covers Z hZ a K).symm _

theorem term_mem (hPZ : P Z) (a : ℤ) (K : CochainComplex A ℤ) (n : ℤ) :
    P ((complex P covers Z hZ a K).X n) := by
  change P (term P covers Z a K n)
  unfold term
  split
  · exact hPZ
  · rename_i m hm
    cases m with
    | zero => exact (cover P covers _).property.1
    | succ m => exact (cover P covers _).property.1

def comparison (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    complex P covers Z hZ a K ⟶ K :=
  (complexIso P covers Z hZ a K).hom ≫ rawComparison P covers a K hK

/-- Termwise surjectivity of the displayed pullback construction. -/
theorem comparison_epi_f (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (n : ℤ) : Epi ((comparison P covers Z hZ a K hK).f n) := by
  letI := hK
  by_cases hn : ∃ m, (ComplexShape.embeddingUpIntLE a).f m = n
  · obtain ⟨m, hm⟩ := hn
    have hmepi := stage_comparison_epi P covers
      (K.restriction (ComplexShape.embeddingUpIntLE a)) m
    have hmmono : Mono ((opComparison P covers a K).f m) := by
      change Mono ((stage P covers (K.restriction
        (ComplexShape.embeddingUpIntLE a)) m).comparison.op)
      letI := hmepi
      infer_instance
    have hlift : Mono (((ComplexShape.embeddingUpIntLE a).op.liftExtend
        (opComparison P covers a K) (opComparison_hasLift P covers a K hK)).f n) :=
      ((ComplexShape.embeddingUpIntLE a).op.mono_liftExtend_f_iff _ _ hm).2 hmmono
    have hraw : Epi ((rawComparison P covers a K hK).f n) := by
      change Epi (((((ComplexShape.embeddingUpIntLE a).op.liftExtend
        (opComparison P covers a K) (opComparison_hasLift P covers a K hK)).f n) ≫
        (HomologicalComplex.extendOpIso _ (ComplexShape.embeddingUpIntLE a)).hom.f n).unop)
      letI := hlift
      infer_instance
    dsimp only [comparison, HomologicalComplex.comp_f]
    letI := hraw
    infer_instance
  · exact (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntLE a) n
      (by simpa using hn)).epi _

/-- The displayed augmentation is a quasi-isomorphism; this does not select any data. -/
theorem comparison_quasiIso (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    QuasiIso (comparison P covers Z hZ a K hK) := by
  letI := rawComparison_quasiIso P covers a K hK
  dsimp only [comparison]
  infer_instance

end

end Construction

/-- Stacks 05T7 (1): a cochain complex that is zero above `a` admits a
termwise-epimorphic quasi-isomorphic replacement by a complex that is zero
above `a` and whose terms satisfy `P`. -/
@[stacks 05T7]
theorem exists_epiQuasiIso_of_bound
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Bounded.QuasiIso.Epi P a K Q α := by
  classical
  choose Q hQ π hπ using (HasEpiCover.exists_epi (P := P))
  let covers : ∀ X : A, Construction.Cover P X :=
    fun X => ⟨Q X, π X, hQ X, hπ X⟩
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  exact ⟨Construction.complex P covers Z hZ a K, Construction.comparison P covers Z hZ a K hK,
    { strictlyLE := inferInstance
      term_mem := Construction.term_mem P covers Z hZ hPZ a K
      quasiIso := Construction.comparison_quasiIso P covers Z hZ a K hK
      term_epi := Construction.comparison_epi_f P covers Z hZ a K hK }⟩

/-- Stacks 05T7 (2): if the homology of a cochain complex vanishes above
`a`, it admits a quasi-isomorphic replacement that is zero above `a` and
whose terms satisfy `P`. -/
@[stacks 05T7]
theorem exists_quasiIso_of_homology
    (a : ℤ) (K : CochainComplex A ℤ)
    (hK : ∀ n : ℤ, a < n → IsZero (K.homology n)) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Bounded.QuasiIso P a K Q α := by
  letI : K.IsLE a := by
    rw [CochainComplex.isLE_iff]
    intro n hn
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hK n hn
  obtain ⟨Q, α, hα⟩ := exists_epiQuasiIso_of_bound P a (K.truncLE a) inferInstance
  letI := hα.quasiIso
  exact ⟨Q, α ≫ K.ιTruncLE a,
    { strictlyLE := hα.strictlyLE
      term_mem := hα.term_mem
      quasiIso := inferInstance }⟩

namespace Resolution

/-- The bounded-above replacement theorem, exposed directly as a canonical epimorphic left
resolution. -/
@[stacks 05T7 "canonical epimorphic bounded-above replacement"]
theorem nonempty_epi_of_bound
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a) :
    Nonempty (CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Epi P a K) := by
  obtain ⟨Q, α, hα⟩ := exists_epiQuasiIso_of_bound P a K hK
  exact ⟨hα.toResolution⟩

/-- The homology-vanishing replacement theorem, exposed directly as a canonical left
resolution. -/
@[stacks 05T7 "canonical bounded-above replacement from homology vanishing"]
theorem nonempty_of_homology
    (a : ℤ) (K : CochainComplex A ℤ)
    (hK : ∀ n : ℤ, a < n → IsZero (K.homology n)) :
    Nonempty (CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom P a K) := by
  obtain ⟨Q, α, hα⟩ := exists_quasiIso_of_homology P a K hK
  exact ⟨hα.toResolution⟩

end Resolution

end CochainComplex.Minus.TermsIn

