module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence of Bounded-Below Replacements

This file states both the source-facing existence results and their canonical right-resolution
forms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open ZeroObject

universe v u

namespace CochainComplex.Plus.TermsIn

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A) [P.ContainsZero] [P.HasMonoEmbedding]

namespace Construction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

omit [P.ContainsZero]

/-- The only choice of objects in the construction is the supplied mono-embedding hypothesis. -/
def embedding (X : A) : { Y : A // P Y ∧ ∃ f : X ⟶ Y, Mono f } :=
  ⟨_, (HasMonoEmbedding.exists_mono (P := P) X).choose_spec⟩

def embeddingMap (X : A) : X ⟶ (embedding P X).val :=
  (embedding P X).property.2.choose

instance embeddingMap_mono (X : A) : Mono (embeddingMap P X) :=
  (embedding P X).property.2.choose_spec

/-- A stage retains the incoming differential, so its cokernel kills the preceding image. -/
structure Stage (K : CochainComplex A ℕ) (n : ℕ) where
  prev : A
  obj : A
  incoming : prev ⟶ obj
  comparison : K.X n ⟶ obj

def next {K : CochainComplex A ℕ} {n : ℕ} (s : Stage K n) : Stage K (n + 1) where
  prev := s.obj
  obj := (embedding P (pushout (s.comparison ≫ cokernel.π s.incoming)
    (K.d n (n + 1)))).val
  incoming := cokernel.π s.incoming ≫ pushout.inl _ _ ≫ embeddingMap P _
  comparison := pushout.inr _ _ ≫ embeddingMap P _

def stage (K : CochainComplex A ℕ) : (n : ℕ) → Stage K n
  | 0 => ⟨0, (embedding P (K.X 0)).val, 0, embeddingMap P _⟩
  | n + 1 => next P (stage K n)

theorem differential_sq (K : CochainComplex A ℕ) (n : ℕ) :
    (stage P K (n + 1)).incoming ≫ (stage P K (n + 2)).incoming = 0 := by
  change (stage P K (n + 1)).incoming ≫
    (cokernel.π (stage P K (n + 1)).incoming ≫ _) = 0
  simp

/-- The actual replacement on the nonnegative indices. -/
def natComplex (K : CochainComplex A ℕ) : CochainComplex A ℕ :=
  CochainComplex.of (fun n => (stage P K n).obj)
    (fun n => (stage P K (n + 1)).incoming) (differential_sq P K)

theorem comparison_comm (K : CochainComplex A ℕ) (n : ℕ) :
    (stage P K n).comparison ≫ (natComplex P K).d n (n + 1) =
      K.d n (n + 1) ≫ (stage P K (n + 1)).comparison := by
  simp only [natComplex, CochainComplex.of_d]
  change (stage P K n).comparison ≫
    (cokernel.π _ ≫ pushout.inl _ _ ≫ embeddingMap P _) = _
  rw [← Category.assoc, ← Category.assoc, pushout.condition]
  simp only [Category.assoc]
  rfl

def natComparison (K : CochainComplex A ℕ) : K ⟶ natComplex P K :=
  CochainComplex.ofHom (fun n => (stage P K n).comparison) (comparison_comm P K)

/-- A relation in a pushout lifts to the common source after an epimorphic refinement. -/
theorem pushout_relation {X Y Z T : A} (f : X ⟶ Y) (g : X ⟶ Z)
    (y : T ⟶ Y) (z : T ⟶ Z)
    (h : y ≫ pushout.inl f g = z ≫ pushout.inr f g) :
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (x : T' ⟶ X),
      π ≫ y = x ≫ f ∧ π ≫ z = x ≫ g := by
  let sq := IsPushout.of_hasPushout f g
  obtain ⟨T', π, hπ, x, hx⟩ := sq.exact_shortComplex.exact_up_to_refinements
    (biprod.lift y (-z)) (by simpa [biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg] using sub_eq_zero.mpr h)
  refine ⟨T', π, hπ, x, ?_, ?_⟩
  · simpa [Category.assoc] using hx =≫ biprod.fst
  · simpa [Category.assoc] using hx =≫ biprod.snd

/-- A boundary in a stage comes from a boundary in the source, up to refinement.
Equivalently, the canonical map from source opcycles to the stage cokernel is mono. -/
theorem stage_boundary (K : CochainComplex A ℕ) (n : ℕ) {T : A}
    (x : T ⟶ K.X n)
    (hx : x ≫ (stage P K n).comparison ≫ cokernel.π (stage P K n).incoming = 0) :
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (w : T' ⟶ K.X ((ComplexShape.up ℕ).prev n)),
      π ≫ x = w ≫ K.d _ n := by
  cases n with
  | zero =>
    haveI : IsIso (cokernel.π (stage P K 0).incoming) := by
      change IsIso (cokernel.π (0 : (0 : A) ⟶ (embedding P (K.X 0)).val))
      infer_instance
    have hx' : x = 0 := by
      haveI : Mono ((stage P K 0).comparison) := embeddingMap_mono P _
      apply zero_of_comp_mono (stage P K 0).comparison
      apply (cancel_mono (cokernel.π (stage P K 0).incoming)).mp
      simpa [Category.assoc] using hx
    exact ⟨T, 𝟙 T, inferInstance, 0, by simp [hx']⟩
  | succ n =>
    let s := stage P K n
    let f := s.comparison ≫ cokernel.π s.incoming
    let g := K.d n (n + 1)
    have he := (ShortComplex.mk _ _ (cokernel.condition (stage P K (n + 1)).incoming)).exact_of_g_is_cokernel
      (cokernelIsCokernel _)
    obtain ⟨T', π, hπ, y, hy⟩ := he.exact_up_to_refinements
      (x ≫ (stage P K (n + 1)).comparison) (by simpa [Category.assoc] using hx)
    have hr : (y ≫ cokernel.π s.incoming) ≫ pushout.inl f g =
        (π ≫ x) ≫ pushout.inr f g := by
      apply (cancel_mono (embeddingMap P (pushout f g))).mp
      simpa [stage, next, s, f, g, Category.assoc] using hy.symm
    obtain ⟨T'', ρ, hρ, w, hw₁, hw₂⟩ := pushout_relation f g _ _ hr
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)]
    exact ⟨T'', ρ ≫ π, inferInstance, w, by simpa [Category.assoc] using hw₂⟩

/-- The incoming source differential is killed by the stage cokernel. -/
theorem stage_comparison_boundary (K : CochainComplex A ℕ) (n : ℕ) :
    K.d ((ComplexShape.up ℕ).prev n) n ≫
      (stage P K n).comparison ≫ cokernel.π (stage P K n).incoming = 0 := by
  cases n with
  | zero => simp [HomologicalComplex.shape]
  | succ n =>
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)]
    rw [← Category.assoc, ← comparison_comm P K n]
    simp only [natComplex, CochainComplex.of_d]
    change (_ ≫ (stage P K (n + 1)).incoming) ≫ _ = 0
    simp

/-- The canonical comparison from source opcycles to the stage cokernel. -/
def stageOpcyclesMap (K : CochainComplex A ℕ) (n : ℕ) :
    K.opcycles n ⟶ cokernel (stage P K n).incoming :=
  K.descOpcycles ((stage P K n).comparison ≫ cokernel.π _) _ rfl
    (stage_comparison_boundary P K n)

/-- No source opcycle is lost in a stage cokernel. -/
theorem stageOpcyclesMap_mono (K : CochainComplex A ℕ) (n : ℕ) :
    Mono (stageOpcyclesMap P K n) := by
  apply Preadditive.mono_of_cancel_zero
  intro T z hz
  obtain ⟨T', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi (K.pOpcycles n) z
  have hx₀ : x ≫ (stage P K n).comparison ≫ cokernel.π (stage P K n).incoming = 0 := by
    calc
      x ≫ (stage P K n).comparison ≫ cokernel.π (stage P K n).incoming =
          (x ≫ K.pOpcycles n) ≫ stageOpcyclesMap P K n := by
            simp [stageOpcyclesMap, Category.assoc]
      _ = (π ≫ z) ≫ stageOpcyclesMap P K n := by rw [hx]
      _ = 0 := by simp [Category.assoc, hz]
  obtain ⟨T'', ρ, hρ, w, hw⟩ := stage_boundary P K n x hx₀
  apply (cancel_epi π).mp
  apply (cancel_epi ρ).mp
  calc
    ρ ≫ (π ≫ z) = (ρ ≫ x) ≫ K.pOpcycles n := by rw [hx, Category.assoc]
    _ = (w ≫ K.d _ n) ≫ K.pOpcycles n := by rw [hw]
    _ = ρ ≫ (π ≫ 0) := by simp

/-- A stage cycle is represented by a source cycle modulo the incoming image. -/
theorem stage_cycle (K : CochainComplex A ℕ) (n : ℕ) {T : A}
    (y : T ⟶ (stage P K n).obj)
    (hy : y ≫ (stage P K (n + 1)).incoming = 0) :
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (x : T' ⟶ K.X n)
      (_ : x ≫ K.d n (n + 1) = 0) (w : T' ⟶ (stage P K n).prev),
      π ≫ y = x ≫ (stage P K n).comparison + w ≫ (stage P K n).incoming := by
  let s := stage P K n
  let f := s.comparison ≫ cokernel.π s.incoming
  let g := K.d n (n + 1)
  have hr : (y ≫ cokernel.π s.incoming) ≫ pushout.inl f g =
      (0 : T ⟶ K.X (n + 1)) ≫ pushout.inr f g := by
    apply (cancel_mono (embeddingMap P (pushout f g))).mp
    simpa [stage, next, s, f, g, Category.assoc] using hy
  obtain ⟨T', π, hπ, x, hx₁, hx₂⟩ := pushout_relation f g _ _ hr
  have hx : x ≫ K.d n (n + 1) = 0 := by simpa [g] using hx₂.symm
  have he := (ShortComplex.mk _ _ (cokernel.condition s.incoming)).exact_of_g_is_cokernel
    (cokernelIsCokernel _)
  obtain ⟨T'', ρ, hρ, w, hw⟩ := he.exact_up_to_refinements
    (π ≫ y - x ≫ s.comparison) (by simpa [f, Category.assoc] using sub_eq_zero.mpr hx₁)
  refine ⟨T'', ρ ≫ π, inferInstance, ρ ≫ x, by simp [Category.assoc, hx], w, ?_⟩
  have hw' : (ρ ≫ π) ≫ y - (ρ ≫ x) ≫ s.comparison = w ≫ s.incoming := by
    simpa [Preadditive.comp_sub, Category.assoc] using hw
  simpa [s, add_comm] using (sub_eq_iff_eq_add.mp hw')

/-- The displayed natural-number comparison preserves homology in every degree. -/
theorem natComparison_quasiIso (K : CochainComplex A ℕ) :
    QuasiIso (natComparison P K) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI hm : Mono (HomologicalComplex.homologyMap (natComparison P K) n) := by
    apply (HomologicalComplex.mono_homologyMap_iff_up_to_refinements
      (natComparison P K) _ n (n + 1) rfl (by simp)).mpr
    intro T x hx y hy
    apply stage_boundary P K n x
    have hz : (natComplex P K).d ((ComplexShape.up ℕ).prev n) n ≫
        cokernel.π (stage P K n).incoming = 0 := by
      cases n with
      | zero => simp [HomologicalComplex.shape]
      | succ n =>
        rw [CochainComplex.prev_nat_succ]
        simp only [natComplex, CochainComplex.of_d]
        exact cokernel.condition _
    change x ≫ (stage P K n).comparison = _ at hy
    change x ≫ (stage P K n).comparison ≫ _ = 0
    rw [← Category.assoc, hy, Category.assoc, hz, comp_zero]
  haveI he : Epi (HomologicalComplex.homologyMap (natComparison P K) n) := by
    apply (HomologicalComplex.epi_homologyMap_iff_up_to_refinements
      (natComparison P K) _ n (n + 1) rfl (by simp)).mpr
    intro T y hy
    obtain ⟨T', π, hπ, x, hx, w, hw⟩ := stage_cycle P K n y
      (by simpa only [natComplex, CochainComplex.of_d] using hy)
    cases n with
    | zero =>
      refine ⟨T', π, hπ, x, hx, 0, ?_⟩
      simpa [stage, natComparison] using hw
    | succ n =>
      rw [CochainComplex.prev_nat_succ]
      refine ⟨T', π, hπ, x, hx, w, ?_⟩
      simpa only [natComparison, natComplex, CochainComplex.of_d] using hw
  exact isIso_of_mono_of_epi _

/-- Extend the constructed complex by zero below the specified bound. -/
def complex (a : ℤ) (K : CochainComplex A ℤ) : CochainComplex A ℤ :=
  (natComplex P (K.restriction (ComplexShape.embeddingUpIntGE a))).extend
    (ComplexShape.embeddingUpIntGE a)

theorem comparison_hasLift (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    (ComplexShape.embeddingUpIntGE a).HasLift
      (natComparison P (K.restriction (ComplexShape.embeddingUpIntGE a))) := by
  letI := hK
  intro j hj i hi
  apply (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntGE a) i
    (hj.notMem hi)).eq_of_src

def comparison (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    K ⟶ complex P a K :=
  (ComplexShape.embeddingUpIntGE a).liftExtend _ (comparison_hasLift P a K hK)

/-- The identity on the restriction extends because the source vanishes below the bound. -/
theorem restrictionUnit_hasLift (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    (ComplexShape.embeddingUpIntGE a).HasLift (𝟙 (K.restriction (ComplexShape.embeddingUpIntGE a))) := by
  letI := hK
  intro j hj i hi
  apply (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntGE a) i
    (hj.notMem hi)).eq_of_src

/-- The canonical map to the extension by zero of the restriction. -/
def restrictionUnit (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :=
  (ComplexShape.embeddingUpIntGE a).liftExtend _ (restrictionUnit_hasLift a K hK)

/-- Restriction followed by extension by zero recovers a strictly bounded source. -/
theorem restrictionUnit_isIso (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    IsIso (restrictionUnit a K hK) := by
  letI := hK
  haveI : ∀ i, IsIso ((restrictionUnit a K hK).f i) := by
    intro i
    by_cases hi : ∃ n, (ComplexShape.embeddingUpIntGE a).f n = i
    · obtain ⟨n, hn⟩ := hi
      exact ((ComplexShape.embeddingUpIntGE a).isIso_liftExtend_f_iff _ _ hn).mpr inferInstance
    · exact (K.isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntGE a) i
        (by simpa using hi)).isIso
        ((K.restriction (ComplexShape.embeddingUpIntGE a)).isZero_extend_X
          (ComplexShape.embeddingUpIntGE a) i (by simpa using hi)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The displayed comparison factors through extension by zero of the natural-number map. -/
theorem comparison_eq_restrictionUnit_extendMap (a : ℤ) (K : CochainComplex A ℤ)
    (hK : K.IsStrictlyGE a) :
    comparison P a K hK = restrictionUnit a K hK ≫
      HomologicalComplex.extendMap
        (natComparison P (K.restriction (ComplexShape.embeddingUpIntGE a)))
        (ComplexShape.embeddingUpIntGE a) := by
  apply (ComplexShape.embeddingUpIntGE a).homEquiv K _ |>.injective
  apply Subtype.ext
  simp [comparison, restrictionUnit,
    (ComplexShape.embeddingUpIntGE a).homRestrict_comp_extendMap]

/-- The termwise property of the pushout construction, including the extension by zero. -/
theorem term_mem (hP0 : P (0 : A)) (a : ℤ) (K : CochainComplex A ℤ) (n : ℤ) :
    P ((complex P a K).X n) := by
  change P (HomologicalComplex.extend.X _ ((ComplexShape.embeddingUpIntGE a).r n))
  cases h : (ComplexShape.embeddingUpIntGE a).r n with
  | none => exact hP0
  | some m =>
    change P ((stage P (K.restriction (ComplexShape.embeddingUpIntGE a)) m).obj)
    cases m with
    | zero => exact (embedding P _).property.1
    | succ m => exact (embedding P _).property.1

/-- The pushout construction preserves cohomology. This is a property of the displayed map,
not an existence assertion used to choose a complex or a morphism. -/
theorem comparison_quasiIso (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    QuasiIso (comparison P a K hK) := by
  haveI := natComparison_quasiIso P (K.restriction (ComplexShape.embeddingUpIntGE a))
  haveI := restrictionUnit_isIso a K hK
  rw [comparison_eq_restrictionUnit_extendMap]
  infer_instance

end

end Construction

/-- Stacks 05T6 (1): a cochain complex that is zero below `a` admits a
termwise-monomorphic quasi-isomorphic replacement by a complex that is zero
below `a` and whose terms satisfy `P`. -/
@[stacks 05T6]
theorem exists_monoQuasiIso_of_bound
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    ∃ (I : CochainComplex A ℤ) (α : K ⟶ I),
      Bounded.QuasiIso.Mono P a K I α := sorry

/-- Stacks 05T6 (2): if the homology of a cochain complex vanishes below
`a`, it admits a quasi-isomorphic replacement that is zero below `a` and
whose terms satisfy `P`. -/
@[stacks 05T6]
theorem exists_quasiIso_of_homology
    (a : ℤ) (K : CochainComplex A ℤ)
    (hK : ∀ n : ℤ, n < a → IsZero (K.homology n)) :
    ∃ (I : CochainComplex A ℤ) (α : K ⟶ I),
      Bounded.QuasiIso P a K I α := sorry

namespace Resolution

/-- The bounded-below replacement theorem, exposed directly as a canonical monomorphic right
resolution. -/
@[stacks 05T6 "canonical monomorphic bounded-below replacement"]
theorem nonempty_mono_of_bound
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyGE a) :
    Nonempty (CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Mono P a K) := by
  obtain ⟨I, α, hα⟩ := exists_monoQuasiIso_of_bound P a K hK
  exact ⟨hα.toResolution⟩

/-- The homology-vanishing replacement theorem, exposed directly as a canonical right
resolution. -/
@[stacks 05T6 "canonical bounded-below replacement from homology vanishing"]
theorem nonempty_of_homology
    (a : ℤ) (K : CochainComplex A ℤ)
    (hK : ∀ n : ℤ, n < a → IsZero (K.homology n)) :
    Nonempty (CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo P a K) := by
  obtain ⟨I, α, hα⟩ := exists_quasiIso_of_homology P a K hK
  exact ⟨hα.toResolution⟩

end Resolution

end CochainComplex.Plus.TermsIn

