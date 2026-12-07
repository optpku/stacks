module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
public import ReasLib.CategoryTheory.Adjunction.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Functorial injective embeddings through adjunctions

This leaf transfers a functorial choice of injective embeddings along an adjunction.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

noncomputable section

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {u : A ⥤ B} {v : B ⥤ A}
variable [HasFunctorialInjectives A]

/-- The endofunctor of injective targets transferred through the adjunction. -/
noncomputable abbrev adjointInjectiveFunctor (_adj : v ⊣ u) : B ⥤ B :=
  v ⋙ HasFunctorialInjectives.functor ⋙ u

/-- The injective target in `B` obtained by applying the right adjoint to the chosen
injective target of `v.obj X`. -/
noncomputable abbrev adjointInjectiveObj (_adj : v ⊣ u) (X : B) : B :=
  u.obj (HasFunctorialInjectives.obj (v.obj X))

/-- The transferred injective embedding of `X`. -/
noncomputable abbrev adjointInjectiveApp (adj : v ⊣ u) (X : B) :
    X ⟶ adjointInjectiveObj adj X :=
  adj.homEquiv X _ (HasFunctorialInjectives.ι.app (v.obj X))

/-- The map between transferred injective targets induced by a morphism. -/
noncomputable abbrev adjointInjectiveMap (_adj : v ⊣ u) {X Y : B} (f : X ⟶ Y) :
    adjointInjectiveObj _adj X ⟶ adjointInjectiveObj _adj Y :=
  u.map (HasFunctorialInjectives.map (v.map f))

/-- Naturality of the transferred injective embeddings. -/
theorem adjointInjective_naturality (adj : v ⊣ u) {X Y : B} (f : X ⟶ Y) :
    CommSq f (adjointInjectiveApp adj X) (adjointInjectiveApp adj Y)
      (adjointInjectiveMap adj f) := sorry

/-- Each transferred injective embedding is a monomorphism when the categories are
abelian and the left adjoint is additive, preserves monomorphisms, and detects zero objects. -/
theorem adjointInjective_mono (adj : v ⊣ u)
    [Abelian A] [Abelian B] [v.Additive] [v.PreservesMonomorphisms]
    (h_zero : ∀ X : B, IsZero (v.obj X) → IsZero X) (X : B) :
    Mono (adjointInjectiveApp adj X) := sorry

/-- Each transferred injective target is injective when the left adjoint preserves
monomorphisms. -/
theorem adjointInjective_injective (adj : v ⊣ u) [v.PreservesMonomorphisms] (X : B) :
    Injective (adjointInjectiveObj adj X) := sorry

/-- The natural family of injective embeddings transferred through the adjunction. -/
noncomputable def adjointInjectiveι (adj : v ⊣ u) :
    𝟭 B ⟶ adjointInjectiveFunctor adj where
  app := adjointInjectiveApp adj
  naturality _ _ f := (adjointInjective_naturality adj f).w

namespace HasFunctorialInjectives

/-- A right adjoint transports functorial injective embeddings when its left
adjoint preserves monomorphisms and detects zero objects. -/
@[stacks 0161, reducible, no_expose]
noncomputable def of_rightAdjoint
    (adj : v ⊣ u) [Abelian A] [Abelian B] [v.Additive] [v.PreservesMonomorphisms]
    (h_zero : ∀ X : B, IsZero (v.obj X) → IsZero X) :
    HasFunctorialInjectives B :=
  { functor := adjointInjectiveFunctor adj
    ι := adjointInjectiveι adj
    mono_app := adjointInjective_mono adj h_zero
    injective_obj := adjointInjective_injective adj }

/-- Explicit-source form of `of_rightAdjoint`, useful when the chosen source embeddings carry
universe parameters that should not be reconstructed by typeclass search. -/
@[reducible]
noncomputable def of_rightAdjointWith
    (source : HasFunctorialInjectives A) (adj : v ⊣ u)
    [Abelian A] [Abelian B] [v.Additive] [v.PreservesMonomorphisms]
    (h_zero : ∀ X : B, IsZero (v.obj X) → IsZero X) :
    HasFunctorialInjectives B :=
  @of_rightAdjoint A _ B _ u v source adj _ _ _ _ h_zero

end HasFunctorialInjectives

end

namespace HasFunctorialInjectives

section Resolution

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasFunctorialInjectives C]

/-- The next differential is the cokernel projection followed by the specified
functorial injective embedding. Its target is not chosen from an existence theorem. -/
noncomputable def resolutionStep {X Y : C} (f : X ⟶ Y) :
    Y ⟶ obj (cokernel f) :=
  cokernel.π f ≫ HasFunctorialInjectives.ι.app (cokernel f)

set_option backward.isDefEq.respectTransparency false in
/-- The cokernel projection followed by a monomorphism is exact with the original map. -/
theorem exact_resolutionStep {X Y : C} (f : X ⟶ Y) :
    (ShortComplex.mk f (resolutionStep f)
      (by simp only [resolutionStep, cokernel.condition_assoc, Limits.zero_comp])).Exact := by
  let α : ShortComplex.mk f (cokernel.π f) (by simp) ⟶
      ShortComplex.mk f (resolutionStep f)
        (by simp only [resolutionStep, cokernel.condition_assoc, Limits.zero_comp]) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := HasFunctorialInjectives.ι.app (cokernel f)
      comm₂₃ := by simp only [Category.id_comp, resolutionStep] }
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)

/-- An explicit injective cocomplex: start at the specified target of `M` and
repeatedly embed the cokernel of the previous differential. -/
noncomputable def resolutionCocomplex (M : C) : CochainComplex C ℕ :=
  CochainComplex.mk' (obj M)
    (obj (cokernel (HasFunctorialInjectives.ι.app M)))
    (resolutionStep (HasFunctorialInjectives.ι.app M))
    fun f ↦ ⟨obj (cokernel f), resolutionStep f, by
      simp only [resolutionStep, cokernel.condition_assoc, Limits.zero_comp]⟩

@[simp]
theorem resolutionCocomplex_d_zero_one (M : C) :
    (resolutionCocomplex M).d 0 1 =
      resolutionStep (HasFunctorialInjectives.ι.app M) := by
  simp [resolutionCocomplex]

theorem resolutionCocomplex_exactAt_succ (M : C) (n : ℕ) :
    (resolutionCocomplex M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    resolutionCocomplex, CochainComplex.mk', CochainComplex.mk, CochainComplex.of_d]
  match n with
  | 0 => apply exact_resolutionStep ((CochainComplex.mkAux _ _ _
      (resolutionStep (HasFunctorialInjectives.ι.app M))
      (resolutionStep (resolutionStep (HasFunctorialInjectives.ι.app M))) _ _ 0).f)
  | n + 1 => apply exact_resolutionStep ((CochainComplex.mkAux _ _ _
      (resolutionStep (HasFunctorialInjectives.ι.app M))
      (resolutionStep (resolutionStep (HasFunctorialInjectives.ι.app M))) _ _ (n + 1)).f)

theorem resolutionCocomplex_injective (M : C) (n : ℕ) :
    Injective ((resolutionCocomplex M).X n) := by
  obtain (_ | _ | _ | n) := n <;> apply HasFunctorialInjectives.injective_obj

set_option backward.isDefEq.respectTransparency false in
/-- The injective resolution built from the given functorial embedding and cokernels.
Objects, differentials, and the degree-zero inclusion are all specified explicitly. -/
noncomputable def resolution (M : C) : InjectiveResolution M where
  cocomplex := resolutionCocomplex M
  injective := resolutionCocomplex_injective M
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨HasFunctorialInjectives.ι.app M, by
      rw [resolutionCocomplex_d_zero_one, resolutionStep,
        cokernel.condition_assoc, Limits.zero_comp]⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_resolutionStep (HasFunctorialInjectives.ι.app M), by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
              HomologicalComplex.shortComplexFunctor'_obj_X₂,
              CochainComplex.single₀_obj_zero, Iso.refl_hom,
              CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
              Category.id_comp, Category.comp_id])
          (by simp [resolutionCocomplex])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact resolutionCocomplex_exactAt_succ M n
      · apply CochainComplex.exactAt_succ_single_obj⟩

@[simp]
theorem resolution_X_zero (M : C) : (resolution M).cocomplex.X 0 = obj M := rfl

@[simp]
theorem resolution_X_one (M : C) :
    (resolution M).cocomplex.X 1 =
      obj (cokernel (HasFunctorialInjectives.ι.app M)) := rfl

@[simp]
theorem resolution_d_zero_one (M : C) :
    (resolution M).cocomplex.d 0 1 =
      resolutionStep (HasFunctorialInjectives.ι.app M) :=
  resolutionCocomplex_d_zero_one M

@[simp]
theorem resolution_ι_f_zero (M : C) :
    (resolution M).ι.f 0 = HasFunctorialInjectives.ι.app M := by
  simp [resolution]

end Resolution

end HasFunctorialInjectives

end CategoryTheory
