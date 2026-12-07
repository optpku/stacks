module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.Augment
public import ReasLib.Algebra.Module.FiniteFreeResolution
public import ReasLib.Algebra.Homology.ChainComplex.Bounded
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution

/-!
# Bounded free resolutions

This leaf owns bounded free- and finite-free-resolution predicates for modules.  The underlying
support condition is `ChainComplex.IsBoundedLE`, so it remains available independently of
augmentations, resolutions, and module structure.  Local-ring and Noetherian hypotheses belong
to existence and comparison results in downstream commutative-algebra leaves.  The finite-free
chain-complex predicate is deliberately separate from the recursive module-level
`Module.HasLengthFiniteFreeResolution`; the latter is a finite-syzygy condition, not a bounded
augmented-complex witness.
@stack 064P
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ChainComplex

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : ChainComplex (ModuleCat R) ℕ}

private theorem augmentation_epi (π : F ⟶ moduleSingle R M) (hπ : IsFreeResolution π) :
    Epi (π.f 0) := by
  let P : ProjectiveResolution (ModuleCat.of R M) :=
    { complex := F
      projective := hπ.termwise_free.projective
      π := π
      quasiIso := hπ.toQuasiIso }
  exact Limits.epi_of_isColimit_cofork P.isColimitCokernelCofork

private theorem augmentation_isIso_of_bound_zero
    (π : F ⟶ moduleSingle R M) (hπ : IsFreeResolution π)
    (hF : ChainComplex.IsBoundedLE F 0) : IsIso (π.f 0) := by
  let P : ProjectiveResolution (ModuleCat.of R M) :=
    { complex := F
      projective := hπ.termwise_free.projective
      π := π
      quasiIso := hπ.toQuasiIso }
  exact Limits.CokernelCofork.IsColimit.isIso_π P.cokernelCofork
    P.isColimitCokernelCofork ((hF 1 (by decide)).eq_of_src _ _)

private theorem qi_of_exact (π : F ⟶ moduleSingle R M)
    (w : F.d 1 0 ≫ π.f 0 = 0)
    (he : (ShortComplex.mk _ _ w).Exact) (hp : Epi (π.f 0))
    (hs : ∀ n, F.ExactAt (n + 1)) : QuasiIso π := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · exact ⟨he, hp⟩
    · change F.d 0 0 = 0
      exact F.shape 0 0 (by decide)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' π (n + 1) (exactAt_succ_single_obj _ _)]
    exact hs n

private theorem exists_tail_augmentation (π : F ⟶ moduleSingle R M) (hπ : IsFreeResolution π) :
    ∃ τ : truncate.obj F ⟶ moduleSingle R (LinearMap.ker (π.f 0).hom), QuasiIso τ := by
  let P : ProjectiveResolution (ModuleCat.of R M) :=
    { complex := F
      projective := hπ.termwise_free.projective
      π := π
      quasiIso := hπ.toQuasiIso }
  have he : (ShortComplex.mk (F.d 1 0) (π.f 0) P.complex_d_comp_π_f_zero).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork
  let f : F.X 1 ⟶ ModuleCat.of R (LinearMap.ker (π.f 0).hom) :=
    ModuleCat.ofHom ((F.d 1 0).hom.codRestrict _ (fun x => by
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom P.complex_d_comp_π_f_zero) x))
  have wf : (truncate.obj F).d 1 0 ≫ f = 0 := by
    ext x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.d_comp_d 2 1 0)) x
  let τ := (toSingle₀Equiv (truncate.obj F) _).symm ⟨f, wf⟩
  refine ⟨τ, qi_of_exact τ (by exact wf) ?_ ?_ ?_⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (P.exact_succ 0) x
      (congrArg Subtype.val hx)
    exact ⟨y, hy⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp he x.val x.property
    exact ⟨y, Subtype.ext hy⟩
  · intro n
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    exact P.exact_succ (n + 1)

private theorem exists_spliced_augmentation {P₀ : ModuleCat R} (π₀ : P₀ ⟶ ModuleCat.of R M)
    (hπ₀ : Function.Surjective π₀.hom)
    {G : ChainComplex (ModuleCat R) ℕ}
    (τ : G ⟶ moduleSingle R (LinearMap.ker π₀.hom))
    (hτ : IsFreeResolution τ) :
    ∃ (H : ChainComplex (ModuleCat R) ℕ) (ρ : H ⟶ moduleSingle R M),
      QuasiIso ρ ∧ H.X 0 = P₀ ∧ ∀ n, H.X (n + 1) = G.X n := by
  let Q : ProjectiveResolution (ModuleCat.of R (LinearMap.ker π₀.hom)) :=
    { complex := G
      projective := hτ.termwise_free.projective
      π := τ
      quasiIso := hτ.toQuasiIso }
  have he : (ShortComplex.mk (G.d 1 0) (τ.f 0) Q.complex_d_comp_π_f_zero).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ Q.isColimitCokernelCofork
  have hsurj : Function.Surjective (τ.f 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp
      (Limits.epi_of_isColimit_cofork Q.isColimitCokernelCofork)
  let g : G.X 0 ⟶ P₀ := τ.f 0 ≫ ModuleCat.ofHom (LinearMap.ker π₀.hom).subtype
  have wg : G.d 1 0 ≫ g = 0 := by
    ext x
    exact congrArg Subtype.val
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom Q.complex_d_comp_π_f_zero) x)
  let H := G.augment g wg
  have wp : H.d 1 0 ≫ π₀ = 0 := by
    ext x
    exact ((τ.f 0).hom x).property
  let ρ := (toSingle₀Equiv H _).symm ⟨π₀, wp⟩
  refine ⟨H, ρ, qi_of_exact ρ wp ?_ ?_ ?_, rfl, fun _ => rfl⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · exact (ModuleCat.epi_iff_surjective _).mpr hπ₀
  · intro n
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    cases n with
    | zero =>
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx' : (τ.f 0).hom x = 0 := Subtype.ext hx
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp he x hx'
      exact ⟨y, hy⟩
    | succ n =>
      change (ShortComplex.mk (G.d (n + 2) (n + 1)) (G.d (n + 1) n) _).Exact
      exact Q.exact_succ n

namespace FreeResolution

/-- A module admits a free resolution of length at most `d`. -/
@[stacks 0CXD "free resolution of bounded length"]
def HasLengthLE
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ (F : ChainComplex (ModuleCat R) ℕ) (π : F ⟶ moduleSingle R M),
    IsFreeResolution π ∧ ChainComplex.IsBoundedLE F d

/-- Increasing a free-resolution length bound preserves the existence of a bounded free
resolution. -/
@[stacks 0CXD "monotonicity of bounded free resolutions"]
theorem HasLengthLE.of_le
    {d e : ℕ} (hM : HasLengthLE R M d) (hde : d ≤ e) :
    HasLengthLE R M e := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  exact ⟨F, π, hπ, fun n hn => hF n (lt_of_le_of_lt hde hn)⟩

/-- A free resolution has length at most zero precisely when its target module is free. -/
@[stacks 0CXD "zero-length free resolution"]
theorem HasLengthLE.zero_iff
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    HasLengthLE R M 0 ↔ Module.Free R M := by
  constructor
  · rintro ⟨F, π, hπ, hF⟩
    letI := augmentation_isIso_of_bound_zero π hπ hF
    letI := hπ.termwise_free 0
    exact Module.Free.of_equiv (asIso (π.f 0)).toLinearEquiv
  · intro hM
    refine ⟨moduleSingle R M, 𝟙 _, ?_, ?_⟩
    · refine { termwise_free := ?_ }
      intro n
      cases n with
      | zero => exact hM
      | succ n =>
        letI := ModuleCat.subsingleton_of_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
            (ModuleCat.of R M) (n + 1) (by omega))
        infer_instance
    · intro n hn
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        (ModuleCat.of R M) n (by omega)

/-- A free presentation together with a bounded free resolution of its kernel extends to a bounded
free resolution of the target. -/
@[stacks 0CXD "successor step for bounded free resolutions"]
theorem HasLengthLE.succ_of_freePresentation
    {d : ℕ} {P₀ : ModuleCat R} (π₀ : P₀ ⟶ ModuleCat.of R M)
    (hπ₀ : Function.Surjective π₀.hom) (hP₀ : Module.Free R P₀)
    (hK : HasLengthLE R (LinearMap.ker π₀.hom) d) :
    HasLengthLE R M (d + 1) := by
  obtain ⟨G, τ, hτ, hG⟩ := hK
  obtain ⟨H, ρ, hρ, hzero, hsucc⟩ := exists_spliced_augmentation π₀ hπ₀ τ hτ
  refine ⟨H, ρ, { toQuasiIso := hρ, termwise_free := ?_ }, ?_⟩
  · intro n
    cases n with
    | zero =>
      rw [hzero]
      exact hP₀
    | succ n =>
      rw [hsucc]
      exact hτ.termwise_free n
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [hsucc]
      exact hG n (by omega)

/-- The positive-degree tail of a bounded free resolution is a bounded free resolution of the
kernel of its augmentation. -/
@[stacks 0CXD "tail of a bounded free resolution"]
theorem HasLengthLE.tail
    {d : ℕ} (π : F ⟶ moduleSingle R M) (hπ : IsFreeResolution π)
    (hF : ChainComplex.IsBoundedLE F (d + 1)) :
    HasLengthLE R (LinearMap.ker (π.f 0).hom) d := by
  obtain ⟨τ, hτ⟩ := exists_tail_augmentation π hπ
  refine ⟨truncate.obj F, τ,
    { toQuasiIso := hτ, termwise_free := fun n => hπ.termwise_free (n + 1) }, ?_⟩
  intro n hn
  exact hF (n + 1) (by omega)

/-- A positive-length free resolution begins with a surjective free presentation whose kernel
has the remaining shorter free resolution. -/
@[stacks 0CXD "free presentation from a bounded free resolution"]
theorem HasLengthLE.exists_freePresentation
    {n : ℕ} (hM : HasLengthLE R M (n + 1)) :
    ∃ (P₀ : ModuleCat R) (π₀ : P₀ ⟶ ModuleCat.of R M),
      Function.Surjective π₀.hom ∧
        Module.Free R P₀ ∧
          HasLengthLE R (LinearMap.ker π₀.hom) n := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  exact ⟨F.X 0, π.f 0, (ModuleCat.epi_iff_surjective _).mp (augmentation_epi π hπ),
    hπ.termwise_free 0, HasLengthLE.tail π hπ hF⟩

/-- The positive-length free-resolution predicate is exactly its free-presentation recurrence. -/
@[stacks 0CXD "bounded free resolution successor recurrence"]
theorem HasLengthLE.succ_iff
    (n : ℕ) :
    HasLengthLE R M (n + 1) ↔
      ∃ (P₀ : ModuleCat R) (π₀ : P₀ ⟶ ModuleCat.of R M),
        Function.Surjective π₀.hom ∧
          Module.Free R P₀ ∧
            HasLengthLE R (LinearMap.ker π₀.hom) n := by
  constructor
  · exact HasLengthLE.exists_freePresentation
  · rintro ⟨P₀, π₀, hπ₀, hP₀, hK⟩
    exact HasLengthLE.succ_of_freePresentation π₀ hπ₀ hP₀ hK

end FreeResolution

namespace FiniteFreeResolution

/-- A module admits a bounded augmented chain-complex resolution by finite free modules of length
at most `d`.

This is the chain-complex/projective-dimension owner.  It is intentionally distinct from
`Module.HasLengthFiniteFreeResolution`: that recursive module predicate has a finite (rather than
finite-free) zero branch and records finite syzygies without a bounded chain-complex witness. -/
@[stacks 0CXD "finite free resolution of bounded length"]
def HasLengthLE
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ (F : ChainComplex (ModuleCat R) ℕ) (π : F ⟶ moduleSingle R M),
    IsFiniteFreeResolution π ∧ ChainComplex.IsBoundedLE F d

/-- Increasing a finite-free-resolution length bound preserves the existence of a bounded finite
free resolution. -/
@[stacks 0CXD "monotonicity of bounded finite free resolutions"]
theorem HasLengthLE.of_le
    {d e : ℕ} (hM : HasLengthLE R M d) (hde : d ≤ e) :
    HasLengthLE R M e := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  exact ⟨F, π, hπ, fun n hn => hF n (lt_of_le_of_lt hde hn)⟩

/-- A finite free resolution has length at most zero precisely when its target module is finite
free. -/
@[stacks 0CXD "zero-length finite free resolution"]
theorem HasLengthLE.zero_iff
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    HasLengthLE R M 0 ↔ Module.Free R M ∧ Module.Finite R M := by
  constructor
  · rintro ⟨F, π, hπ, hF⟩
    letI := augmentation_isIso_of_bound_zero π hπ.toIsFreeResolution hF
    letI := hπ.termwise_free 0
    letI := hπ.termwise_finite 0
    exact ⟨Module.Free.of_equiv (asIso (π.f 0)).toLinearEquiv,
      Module.Finite.equiv (asIso (π.f 0)).toLinearEquiv⟩
  · rintro ⟨hfree, hfinite⟩
    -- Use the single complex explicitly so all its positive terms are zero.
    refine ⟨moduleSingle R M, 𝟙 _, ?_, ?_⟩
    · refine { termwise_free := ?_, termwise_finite := ?_ }
      · intro n
        cases n with
        | zero => exact hfree
        | succ n =>
          letI := ModuleCat.subsingleton_of_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
              (ModuleCat.of R M) (n + 1) (by omega))
          infer_instance
      · intro n
        cases n with
        | zero => exact hfinite
        | succ n =>
          letI := ModuleCat.subsingleton_of_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
              (ModuleCat.of R M) (n + 1) (by omega))
          infer_instance
    · intro n hn
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        (ModuleCat.of R M) n (by omega)

/-- Forgetting termwise finiteness turns a bounded finite free resolution into a bounded free
resolution of the same length. -/
@[stacks 0CXD "finite free resolution forgetful map"]
theorem HasLengthLE.forget
    {d : ℕ} (hM : HasLengthLE R M d) :
    FreeResolution.HasLengthLE R M d := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  exact ⟨F, π, hπ.toIsFreeResolution, hF⟩

/-- A module with a bounded finite free resolution is finite. -/
@[stacks 0CXD "finiteness from a bounded finite free resolution"]
theorem HasLengthLE.finite
    {d : ℕ} (hM : HasLengthLE R M d) :
    Module.Finite R M := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  letI := hπ.termwise_finite 0
  exact Module.Finite.of_surjective (π.f 0).hom
    ((ModuleCat.epi_iff_surjective _).mp (augmentation_epi π hπ.toIsFreeResolution))

/-- The positive-degree tail of a bounded finite free resolution is a bounded finite free
resolution of the kernel of its augmentation. -/
@[stacks 0CXD "tail of a bounded finite free resolution"]
theorem HasLengthLE.tail
    {d : ℕ} (π : F ⟶ moduleSingle R M) (hπ : IsFiniteFreeResolution π)
    (hF : ChainComplex.IsBoundedLE F (d + 1)) :
    HasLengthLE R (LinearMap.ker (π.f 0).hom) d := by
  obtain ⟨τ, hτ⟩ := exists_tail_augmentation π hπ.toIsFreeResolution
  refine ⟨truncate.obj F, τ,
    { toIsFreeResolution :=
        { toQuasiIso := hτ, termwise_free := fun n => hπ.termwise_free (n + 1) }
      termwise_finite := fun n => hπ.termwise_finite (n + 1) }, ?_⟩
  intro n hn
  exact hF (n + 1) (by omega)

private theorem HasLengthLE.toModuleLengthCore
    {d : ℕ} (hM : HasLengthLE R M d)
    {N : Type (max u v)} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.HasLengthFiniteFreeResolutionCore R N d := by
  induction d generalizing M N with
  | zero =>
    letI := hM.finite
    exact Module.Finite.equiv e
  | succ d ih =>
    obtain ⟨F, π, hπ, hF⟩ := hM
    letI := hπ.termwise_free 0
    letI := hπ.termwise_finite 0
    let f : ULift.{u} (F.X 0) →ₗ[R] N :=
      e.toLinearMap.comp ((π.f 0).hom.comp ULift.moduleEquiv.toLinearMap)
    let eK : LinearMap.ker (π.f 0).hom ≃ₗ[R] LinearMap.ker f :=
      { toFun := fun x => ⟨ULift.up x.val, by
          change e ((π.f 0).hom x.val) = 0
          exact (congrArg e (show (π.f 0).hom x.val = (0 : M) from x.property)).trans
            e.map_zero⟩
        invFun := fun x => ⟨x.val.down, by
          exact e.injective
            ((show e ((π.f 0).hom x.val.down) = (0 : N) from x.property).trans
              e.map_zero.symm)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨ULift.{u} (F.X 0), inferInstance, inferInstance,
      Module.Free.of_equiv ULift.moduleEquiv.symm,
      Module.Finite.equiv ULift.moduleEquiv.symm, f, ?_, ?_⟩
    · exact e.surjective.comp
        (((ModuleCat.epi_iff_surjective _).mp (augmentation_epi π hπ.toIsFreeResolution)).comp
          ULift.moduleEquiv.surjective)
    · exact ih (HasLengthLE.tail π hπ hF) eK

/-- A bounded finite-free chain resolution implies the recursive module-level finite-free
resolution predicate at the same bound.

The two predicates intentionally have different owners: `HasLengthLE` records an actual bounded
augmented chain complex and hence a projective-dimension-style condition, whereas
`Module.HasLengthFiniteFreeResolution` records the weaker finite-syzygy condition.  This
forgetful direction is canonical; the converse is not asserted here. -/
private theorem HasLengthLE.toModuleLength_universe
    {d : ℕ} (hM : HasLengthLE R M d) :
    Module.HasLengthFiniteFreeResolution R M d := by
  cases d with
  | zero => exact hM.finite
  | succ d =>
    obtain ⟨F, π, hπ, hF⟩ := hM
    letI := hπ.termwise_free 0
    letI := hπ.termwise_finite 0
    let f : ULift.{u} (F.X 0) →ₗ[R] M :=
      (π.f 0).hom.comp ULift.moduleEquiv.toLinearMap
    let eK : LinearMap.ker (π.f 0).hom ≃ₗ[R] LinearMap.ker f :=
      ((ULift.moduleEquiv : ULift.{u} (F.X 0) ≃ₗ[R] F.X 0).ofSubmodule'
        (LinearMap.ker (π.f 0).hom)).symm
    refine ⟨ULift.{u} (F.X 0), inferInstance, inferInstance,
      Module.Free.of_equiv ULift.moduleEquiv.symm,
      Module.Finite.equiv ULift.moduleEquiv.symm, f, ?_, ?_⟩
    · exact ((ModuleCat.epi_iff_surjective _).mp
        (augmentation_epi π hπ.toIsFreeResolution)).comp ULift.moduleEquiv.surjective
    · exact (HasLengthLE.tail π hπ hF).toModuleLengthCore eK

@[stacks 064P "bounded finite-free resolution to module length"]
theorem HasLengthLE.toModuleLength
    {d : ℕ} (hM : HasLengthLE R M d) :
    Module.HasLengthFiniteFreeResolution R M d := by
  exact HasLengthLE.toModuleLength_universe hM

/-- A finite free presentation together with a bounded finite free resolution of its kernel
extends to a bounded finite free resolution of the target. -/
@[stacks 0CXD "successor step for bounded finite free resolutions"]
theorem HasLengthLE.succ_of_finiteFreePresentation
    {d : ℕ} {P₀ : ModuleCat R} (π₀ : P₀ ⟶ ModuleCat.of R M)
    (hπ₀ : Function.Surjective π₀.hom) (hP₀ : Module.Free R P₀)
    (hP₀finite : Module.Finite R P₀)
    (hK : HasLengthLE R (LinearMap.ker π₀.hom) d) :
    HasLengthLE R M (d + 1) := by
  obtain ⟨G, τ, hτ, hG⟩ := hK
  obtain ⟨H, ρ, hρ, hzero, hsucc⟩ :=
    exists_spliced_augmentation π₀ hπ₀ τ hτ.toIsFreeResolution
  refine ⟨H, ρ,
    { toIsFreeResolution := { toQuasiIso := hρ, termwise_free := ?_ }
      termwise_finite := ?_ }, ?_⟩
  · intro n
    cases n with
    | zero =>
      rw [hzero]
      exact hP₀
    | succ n =>
      rw [hsucc]
      exact hτ.termwise_free n
  · intro n
    cases n with
    | zero =>
      rw [hzero]
      exact hP₀finite
    | succ n =>
      rw [hsucc]
      exact hτ.termwise_finite n
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [hsucc]
      exact hG n (by omega)

/-- A positive-length finite free resolution begins with a surjective finite free presentation
whose kernel has the remaining shorter finite free resolution. -/
@[stacks 0CXD "finite free presentation from a bounded finite free resolution"]
theorem HasLengthLE.exists_finiteFreePresentation
    {n : ℕ} (hM : HasLengthLE R M (n + 1)) :
    ∃ (P₀ : ModuleCat R) (π₀ : P₀ ⟶ ModuleCat.of R M),
      Function.Surjective π₀.hom ∧
        Module.Free R P₀ ∧
          Module.Finite R P₀ ∧
            HasLengthLE R (LinearMap.ker π₀.hom) n := by
  obtain ⟨F, π, hπ, hF⟩ := hM
  exact ⟨F.X 0, π.f 0,
    (ModuleCat.epi_iff_surjective _).mp (augmentation_epi π hπ.toIsFreeResolution),
    hπ.termwise_free 0, hπ.termwise_finite 0, HasLengthLE.tail π hπ hF⟩

/-- The positive-length finite-free-resolution predicate is exactly its finite-free-presentation
recurrence. -/
@[stacks 0CXD "bounded finite free resolution successor recurrence"]
theorem HasLengthLE.succ_iff
    (n : ℕ) :
    HasLengthLE R M (n + 1) ↔
      ∃ (P₀ : ModuleCat R) (π₀ : P₀ ⟶ ModuleCat.of R M),
        Function.Surjective π₀.hom ∧
          Module.Free R P₀ ∧
            Module.Finite R P₀ ∧
              HasLengthLE R (LinearMap.ker π₀.hom) n := by
  constructor
  · exact HasLengthLE.exists_finiteFreePresentation
  · rintro ⟨P₀, π₀, hπ₀, hP₀, hP₀finite, hK⟩
    exact HasLengthLE.succ_of_finiteFreePresentation π₀ hπ₀ hP₀ hP₀finite hK

end FiniteFreeResolution

end ChainComplex
