module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Finite.Kernel
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Bounded
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Bounded finite-projective resolutions of modules

This leaf owns `CategoryTheory.ModuleCat.FiniteProjective.HasResolutionLE`, the finite-term,
finite-projective resolution predicate for `ModuleCat`.  `ModuleCat.HasFinProjResLE` is retained as
a transparent compatibility view for existing chapter consumers.  The categorical
bounded-resolution owner lives in `CategoryTheory.ProjectiveResolution.HasLengthLE`; this
module-level predicate is the finite-projective view used by module and commutative-algebra
applications.

The positive-length branch deliberately stores the terms in the full subcategory
`ModuleCat.FiniteProjective`.  Thus finiteness and projectivity are carried by the term owner and
are not repeated as ambient instance arguments at every consumer.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

namespace FiniteProjective

/-- A finite-projective resolution of `M` of length at most `d`.

For `d = 0`, this is finite projectivity of `M`.  For `d = n + 1`, it is the exact finite
sequence `P_{n+1} ⟶ ⋯ ⟶ P₀ ⟶ M`, with surjective augmentation and injective top differential,
where every `Pᵢ` is an object of `ModuleCat.FiniteProjective`. The zero branch is the canonical
predicate `Module.FiniteProjective R M`.
-/
@[stacks 0CXE "finite-projective resolution of bounded length"]
def HasResolutionLE
    (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  match d with
  | 0 => Module.FiniteProjective R M
  | n + 1 =>
      ∃ (P : Fin (n + 2) → ModuleCat.FiniteProjective.{u, v} R)
        (δ : (i : Fin (n + 1)) → P i.succ ⟶ P i.castSucc)
        (π : (P 0).obj ⟶ M),
        Function.Surjective π.hom ∧
          Function.Exact (δ 0).hom π.hom ∧
          (∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom) ∧
          Function.Injective (δ (Fin.last n)).hom

/-- In length zero, the finite-projective resolution predicate is exactly finite projectivity of
the target. -/
@[stacks 0CXE "finite-projective resolution at length zero"]
theorem HasResolutionLE.zero_iff
    (M : ModuleCat.{v} R) :
    HasResolutionLE M 0 ↔ Module.FiniteProjective R M := by
  rfl

/-- Forgetting finite-term data gives a categorical bounded projective resolution. -/
@[stacks 0CXE "finite-projective resolution forgets to a bounded projective resolution"]
theorem HasResolutionLE.hasLengthLE
    {M : ModuleCat.{v} R} {d : ℕ} (hM : HasResolutionLE M d) :
    CategoryTheory.ProjectiveResolution.HasLengthLE M d := by
  exact (by
    cases d with
    | zero =>
        letI : Module.Projective R M := hM.2
        exact (show CategoryTheory.ModuleCat.ProjectiveResolution.Coordinate.HasLengthLE M 0 from
          (inferInstance : Projective M)).toCanonical
    | succ n =>
        rcases hM with ⟨P, δ, π, hπ, h₀, hδ, hinj⟩
        refine (show CategoryTheory.ModuleCat.ProjectiveResolution.Coordinate.HasLengthLE M (n + 1) from ?_).toCanonical
        refine ⟨(fun i => (P i).obj), ?_, ?_⟩
        · intro i
          letI : Module.Projective R (P i).obj := (P i).property.2
          exact ModuleCat.projective_of_categoryTheory_projective (P i).obj
        · let δ' : (i : Fin (n + 1)) → (P i.succ).obj ⟶ (P i.castSucc).obj :=
            fun i => (δ i).hom
          let π' : (P 0).obj ⟶ M := π
          refine ⟨δ', π', ?_, ?_, ?_, ?_⟩
          · exact hπ
          · change Function.Exact (δ 0).hom π.hom
            exact h₀
          · change ∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom
            exact hδ
          · change Function.Injective (δ (Fin.last n)).hom
            exact hinj)

/-- Forgetting finite-term data gives the coordinate projective-resolution presentation.

This is distinct from `HasResolutionLE.hasLengthLE`: the latter lands in the canonical bundled
resolution predicate, while this theorem preserves the finite `Fin`-indexed exact sequence for
module-theoretic computations. -/
@[stacks 0CXE "finite-projective resolution forgets to a coordinate projective resolution"]
theorem HasResolutionLE.toCoordinate
    {M : ModuleCat.{v} R} {d : ℕ} (hM : HasResolutionLE M d) :
    CategoryTheory.ModuleCat.ProjectiveResolution.Coordinate.HasLengthLE M d := by
  cases d with
  | zero =>
      letI : Module.Projective R M := hM.2
      exact ModuleCat.projective_of_categoryTheory_projective M
  | succ n =>
      rcases hM with ⟨P, δ, π, hπ, h₀, hδ, hinj⟩
      refine ⟨(fun i => (P i).obj), ?_, ?_⟩
      · intro i
        letI : Module.Projective R (P i).obj := (P i).property.2
        exact ModuleCat.projective_of_categoryTheory_projective (P i).obj
      · let δ' : (i : Fin (n + 1)) → (P i.succ).obj ⟶ (P i.castSucc).obj :=
          fun i => (δ i).hom
        let π' : (P 0).obj ⟶ M := π
        refine ⟨δ', π', ?_, ?_, ?_, ?_⟩
        · exact hπ
        · change Function.Exact (δ 0).hom π.hom
          exact h₀
        · change ∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom
          exact hδ
        · change Function.Injective (δ (Fin.last n)).hom
          exact hinj

/-- A finite-projective resolution gives the corresponding projective-dimension bound directly.

This is the consumer-facing finite-term analogue of `HasResolutionLE.hasLengthLE`; users should
not need to route through the coordinate presentation merely to recover the bound. -/
@[stacks 0CXE "projective dimension from a finite-projective resolution"]
theorem HasResolutionLE.hasProjectiveDimensionLE
    {M : ModuleCat.{v} R} {d : ℕ} (hM : HasResolutionLE M d) :
    HasProjectiveDimensionLE M d := by
  exact hM.toCoordinate.hasProjectiveDimensionLE

private theorem finiteProjectiveResolution_succ_of_presentation
    {M P : ModuleCat.{v} R} (π : P ⟶ M) (hP : Module.FiniteProjective R P)
    (hπ : Function.Surjective π.hom) {n : ℕ}
    (hker : HasResolutionLE (ModuleCat.of R (LinearMap.ker π.hom)) n) :
    HasResolutionLE M (n + 1) := by
  let P₀ : ModuleCat.FiniteProjective.{u, v} R := ⟨P, hP⟩
  let K : ModuleCat.{v} R := ModuleCat.of R (LinearMap.ker π.hom)
  let ι : K ⟶ P := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
  cases n with
  | zero =>
      let Q : Fin 2 → ModuleCat.FiniteProjective.{u, v} R :=
        Fin.cases P₀ (fun _ => ⟨K, hker⟩)
      refine ⟨Q, (Fin.cases ⟨ι⟩ (fun i => Fin.elim0 i)), π, hπ, ?_, ?_, ?_⟩
      · exact LinearMap.exact_subtype_ker_map π.hom
      · intro i
        exact Fin.elim0 i
      · exact Subtype.val_injective
  | succ n =>
      rcases hker with ⟨Q, δ, ε, hε, h₀, hδ, hinj⟩
      let Q' : Fin (n + 3) → ModuleCat.FiniteProjective.{u, v} R :=
        Fin.cases P₀ Q
      let δ' : (i : Fin (n + 2)) → Q' i.succ ⟶ Q' i.castSucc :=
        Fin.cases ⟨ε ≫ ι⟩ (fun i => δ i)
      refine ⟨Q', δ', π, hπ, ?_, ?_, ?_⟩
      · exact (hε.comp_exact_iff_exact).mpr (LinearMap.exact_subtype_ker_map π.hom)
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Function.Injective.comp_exact_iff_exact
            (i := (LinearMap.ker π.hom).subtype) Subtype.val_injective).mpr h₀
        · exact hδ j
      · exact hinj

private theorem finiteProjectiveResolution_of_exact_topKernel
    {e : ℕ} {M : ModuleCat.{v} R} {F : Fin (e + 2) → ModuleCat.{v} R}
    (hF : ∀ i, Module.FiniteProjective R (F i))
    (δ : (i : Fin (e + 1)) → F i.succ ⟶ F i.castSucc) (π : F 0 ⟶ M)
    (hπ : Function.Surjective π.hom)
    (hExact₀ : Function.Exact (δ 0).hom π.hom)
    (hExact : ∀ i : Fin e, Function.Exact (δ i.succ).hom (δ i.castSucc).hom)
    (htop : Module.FiniteProjective R
      (ModuleCat.of R (LinearMap.ker (δ (Fin.last e)).hom))) :
    HasResolutionLE M (e + 2) := by
  induction e generalizing M with
  | zero =>
      let ε : F 1 →ₗ[R] LinearMap.ker π.hom :=
        (δ 0).hom.codRestrict _ (fun x => hExact₀.apply_apply_eq_zero x)
      have hε : Function.Surjective ε := by
        intro x
        obtain ⟨y, hy⟩ := (hExact₀ x.val).mp x.property
        exact ⟨y, Subtype.ext hy⟩
      apply finiteProjectiveResolution_succ_of_presentation π (hF 0) hπ
      apply finiteProjectiveResolution_succ_of_presentation (ModuleCat.ofHom ε) (hF 1) hε
      change Module.FiniteProjective R (LinearMap.ker ε)
      have hk : LinearMap.ker ε = LinearMap.ker (δ 0).hom :=
        LinearMap.ker_codRestrict _ _ _
      rw [hk]
      exact htop
  | succ e ih =>
      let ε : F 1 →ₗ[R] LinearMap.ker π.hom :=
        (δ 0).hom.codRestrict _ (fun x => hExact₀.apply_apply_eq_zero x)
      have hε : Function.Surjective ε := by
        intro x
        obtain ⟨y, hy⟩ := (hExact₀ x.val).mp x.property
        exact ⟨y, Subtype.ext hy⟩
      apply finiteProjectiveResolution_succ_of_presentation π (hF 0) hπ
      refine ih (fun i => hF i.succ) (fun i => δ i.succ) (ModuleCat.ofHom ε) hε ?_ ?_ ?_
      · intro x
        exact Subtype.ext_iff.trans (hExact 0 x)
      · intro i
        exact hExact i.succ
      · exact htop

/-- A projective resolution with finite terms truncates to a finite-projective resolution once its
`d`th canonical syzygy is projective.

The `Small.{v} R` hypothesis converts categorical projectivity to module projectivity.
The Noetherian and finite-module hypotheses are exactly what make the kernel terms finite.  The
canonical syzygy is the primary input; consumers that work with literal `ModuleCat` kernels can
transport their hypothesis through `kernelSyzygy.projective_iff` before calling this theorem. -/
@[stacks 0CXE "finite-projective resolution from a projective canonical syzygy"]
theorem HasResolutionLE.of_projectiveSyzygy
    {M : ModuleCat.{v} R} (P : CategoryTheory.ProjectiveResolution M) {d : ℕ}
    [Small.{v} R] [IsNoetherianRing R] [Module.Finite R M]
    (hfinite : ∀ n, n < d → Module.Finite R (P.complex.X n))
    (hP : Projective (P.syzygy d)) :
    HasResolutionLE M d := by
  cases d with
  | zero =>
      exact ⟨inferInstance, (IsProjective.iff_projective (R := R) M).mpr hP⟩
  | succ d =>
      have h_epi : Epi (P.π.f 0) := Limits.epi_of_isColimit_cofork P.isColimitCokernelCofork
      have hterm (i : ℕ) (hi : i < d + 1) :
          Module.FiniteProjective R (P.complex.X i) :=
        ⟨hfinite i hi, (IsProjective.iff_projective (R := R) _).mpr (P.projective i)⟩
      cases d with
      | zero =>
          let K := ModuleCat.of R (LinearMap.ker (P.π.f 0).hom)
          have hK : Module.FiniteProjective R K := by
            letI := (hterm 0 (by omega)).1
            have hKp : Projective K :=
              (Projective.iso_iff (ModuleCat.kernelIsoKer (P.π.f 0))).mp hP
            exact ⟨Module.Finite.of_injective (LinearMap.ker (P.π.f 0).hom).subtype
              Subtype.val_injective, (IsProjective.iff_projective (R := R) K).mpr hKp⟩
          exact finiteProjectiveResolution_succ_of_presentation (P.π.f 0)
            (hterm 0 (by omega)) ((ModuleCat.epi_iff_surjective (P.π.f 0)).mp h_epi) hK
      | succ e =>
          apply finiteProjectiveResolution_of_exact_topKernel
            (F := fun i : Fin (e + 2) => P.complex.X i.val)
            (fun i => hterm i.val i.isLt)
            (fun i => P.complex.d (i.val + 1) i.val) (P.π.f 0)
          · exact (ModuleCat.epi_iff_surjective (P.π.f 0)).mp h_epi
          · exact ModuleCat.ProjectiveResolution.exact_zero_hom P
          · intro i
            exact ModuleCat.ProjectiveResolution.exact_succ_hom P i.val
          · letI := (hterm (e + 1) (by omega)).1
            let K := ModuleCat.of R (LinearMap.ker (P.complex.d (e + 1) e).hom)
            have hKp : Projective K :=
              (Projective.iso_iff (ModuleCat.kernelIsoKer (P.complex.d (e + 1) e))).mp hP
            exact ⟨Module.Finite.of_injective
              (LinearMap.ker (P.complex.d (e + 1) e).hom).subtype Subtype.val_injective,
              (IsProjective.iff_projective (R := R) K).mpr hKp⟩

/-- A finite module over a Noetherian ring has a finite-projective resolution of any given
projective-dimension bound.

The construction obtains a finite free resolution and truncates it at the projective canonical
syzygy.  No ambient `HasProjectiveResolution` instance is required, because the finite free
resolution is constructed explicitly. The `Small.{v} R` hypothesis allows the free terms to
remain in `ModuleCat.{v} R` and recovers module projectivity from the categorical syzygy. -/
@[stacks 0CXE "finite-projective resolution from projective dimension"]
theorem HasResolutionLE.of_hasProjectiveDimensionLE
    {M : ModuleCat.{v} R} [Small.{v} R] [IsNoetherianRing R] [Module.Finite R M]
    {d : ℕ} (hM : HasProjectiveDimensionLE M d) :
    HasResolutionLE M d := by
  obtain ⟨F, π, hπ⟩ := ChainComplex.exists_finiteFreeResolution (R := R) (M := M)
  letI := hπ
  let P := ChainComplex.IsFreeResolution.toProjectiveResolution π
  apply HasResolutionLE.of_projectiveSyzygy P
  · intro n _
    exact ChainComplex.IsFiniteFreeResolution.finite π n
  · exact P.syzygy_projective_of_hasProjectiveDimensionLE hM

/-- For a finite module over a Noetherian ring, a projective-dimension bound is equivalent to a
bounded resolution by finite-projective modules.

This is the direct consumer bridge. It packages the two directional construction theorems so
callers do not need to reconstruct the equivalence from a resolution witness. The scalar ring
must be small in the universe of the modules; the two universes may otherwise differ. -/
@[stacks 0CXE "finite-projective resolution and projective dimension"]
theorem hasProjectiveDimensionLE_iff_hasResolutionLE
    {M : ModuleCat.{v} R} [Small.{v} R] [IsNoetherianRing R] [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ HasResolutionLE M d :=
  ⟨HasResolutionLE.of_hasProjectiveDimensionLE, HasResolutionLE.hasProjectiveDimensionLE⟩

/-- A positive-length finite-projective resolution begins with a finite-projective presentation
whose kernel has the remaining shorter finite-projective resolution.

The presenting term stays bundled in the finite-projective full subcategory, matching the term
owner used by the resolution itself. -/
@[stacks 0CXE "finite-projective resolution presentation"]
theorem HasResolutionLE.exists_presentation
    {M : ModuleCat.{v} R} {n : ℕ} (hM : HasResolutionLE M (n + 1)) :
    ∃ (P : ModuleCat.FiniteProjective.{u, v} R) (π : P.obj ⟶ M),
      Function.Surjective π.hom ∧
        HasResolutionLE (ModuleCat.of R (LinearMap.ker π.hom)) n := by
  rcases hM with ⟨P, δ, π, hπ, h₀, hδ, hinj⟩
  refine ⟨P 0, π, hπ, ?_⟩
  let ε : (P 1).obj →ₗ[R] LinearMap.ker π.hom :=
    (δ 0).hom.hom.codRestrict _ (fun x => h₀.apply_apply_eq_zero x)
  have hε : Function.Surjective ε := by
    intro x
    obtain ⟨y, hy⟩ := (h₀ x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩
  cases n with
  | zero =>
      have hεinj : Function.Injective ε := by
        intro x y h
        exact hinj (congrArg Subtype.val h)
      let e := LinearEquiv.ofBijective ε ⟨hεinj, hε⟩
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e⟩
  | succ n =>
      refine ⟨(fun i => P i.succ), (fun i => δ i.succ), ModuleCat.ofHom ε,
        hε, ?_, ?_, ?_⟩
      · intro x
        exact (Subtype.ext_iff.trans (hδ 0 x))
      · intro i
        exact hδ i.succ
      · exact hinj

/-- A finite-projective presentation of `M` extends a finite-projective resolution of its kernel
by one step.

The finite and projective hypotheses on the presenting object are kept together as
`Module.FiniteProjective`; this is the natural raw-module input when the object has not already
been bundled in `ModuleCat.FiniteProjective R`. -/
@[stacks 0CXE "successor construction for a finite-projective resolution"]
theorem HasResolutionLE.succ_of_presentation
    {M P : ModuleCat.{v} R} (π : P ⟶ M) (hP : Module.FiniteProjective R P)
    (hπ : Function.Surjective π.hom) {n : ℕ}
    (hker : HasResolutionLE (ModuleCat.of R (LinearMap.ker π.hom)) n) :
    HasResolutionLE M (n + 1) := by
  exact finiteProjectiveResolution_succ_of_presentation π hP hπ hker

/-- The successor finite-projective-resolution predicate is exactly the presentation recurrence.

Together with HasResolutionLE.exists_presentation, this is the recursive interface for
constructing or consuming a finite-projective resolution without unfolding coordinate data. -/
@[stacks 0CXE "finite-projective resolution successor recurrence"]
theorem HasResolutionLE.succ_iff
    (M : ModuleCat.{v} R) (n : ℕ) :
    HasResolutionLE M (n + 1) ↔
      ∃ (P : ModuleCat.FiniteProjective.{u, v} R) (π : P.obj ⟶ M),
        Function.Surjective π.hom ∧
          HasResolutionLE (ModuleCat.of R (LinearMap.ker π.hom)) n := by
  constructor
  · exact HasResolutionLE.exists_presentation
  · rintro ⟨P, π, hπ, hker⟩
    exact HasResolutionLE.succ_of_presentation π P.property hπ hker

/-- An exact finite prefix of finite-projective modules, whose top kernel is finite projective,
is a finite-projective resolution of its target.

This coordinate form accepts the original exact sequence directly.  It avoids forcing callers to
transport every term and differential through the full subcategory before applying the bounded
resolution API. -/
@[stacks 0CXE "finite-projective resolution from an exact prefix"]
theorem HasResolutionLE.of_exact_topKernel
    {e : ℕ} {M : ModuleCat.{v} R} {F : Fin (e + 2) → ModuleCat.{v} R}
    (hF : ∀ i, Module.FiniteProjective R (F i))
    (δ : (i : Fin (e + 1)) → F i.succ ⟶ F i.castSucc) (π : F 0 ⟶ M)
    (hπ : Function.Surjective π.hom)
    (hExact₀ : Function.Exact (δ 0).hom π.hom)
    (hExact : ∀ i : Fin e, Function.Exact (δ i.succ).hom (δ i.castSucc).hom)
    (htop : Module.FiniteProjective R
      (ModuleCat.of R (LinearMap.ker (δ (Fin.last e)).hom))) :
    HasResolutionLE M (e + 2) := by
  exact finiteProjectiveResolution_of_exact_topKernel hF δ π hπ hExact₀ hExact htop

end FiniteProjective

/-- Compatibility name for `FiniteProjective.HasResolutionLE`. New code should use the
namespace-first owner. -/
@[stacks 0CXE "finite-projective resolution compatibility view"]
abbrev HasFinProjResLE
    (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  FiniteProjective.HasResolutionLE M d

/-- In length zero, the compatibility view keeps the projective-first conjunction used by existing
chapter consumers. -/
@[stacks 0CXE "finite-projective resolution at length zero"]
theorem hasFinProjResLE_zero_iff
    (M : ModuleCat.{v} R) :
    HasFinProjResLE M 0 ↔
      Module.Projective R M ∧ Module.Finite R M := by
  change FiniteProjective.HasResolutionLE M 0 ↔ _
  rw [FiniteProjective.HasResolutionLE.zero_iff]
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

/-- The canonical finite-projective length-zero view through the compatibility name. -/
@[stacks 0CXE "finite-projective resolution at canonical length zero"]
theorem HasFinProjResLE.zero_iff
    (M : ModuleCat.{v} R) :
    HasFinProjResLE M 0 ↔ Module.FiniteProjective R M := by
  exact FiniteProjective.HasResolutionLE.zero_iff M

/-- The categorical bounded-resolution bridge through the compatibility name. -/
@[stacks 0CXE "finite-projective resolution forgets to a bounded projective resolution"]
theorem HasFinProjResLE.hasLengthLE
    {M : ModuleCat.{v} R} {d : ℕ} (hM : HasFinProjResLE M d) :
    CategoryTheory.ProjectiveResolution.HasLengthLE M d := by
  exact FiniteProjective.HasResolutionLE.hasLengthLE hM

end CategoryTheory.ModuleCat
