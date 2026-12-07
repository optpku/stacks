module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Coordinate projective resolutions of bounded length

This leaf owns the coordinate presentation of a bounded projective resolution in `ModuleCat`.
It is deliberately separate from `CategoryTheory.ProjectiveResolution.HasLengthLE`: the latter
quantifies over a bundled projective resolution, while this owner exposes the finite `Fin`
sequence and its linear-map exactness clauses for module-theoretic applications.

The historical Chap10 name `HasFiniteProjectiveResolutionLengthLE` is only a compatibility view;
the coordinate owner itself does not assert finite generation.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat.ProjectiveResolution

variable {R : Type u} [Ring R]

namespace Coordinate

/-- A coordinate projective resolution of `M` has length at most `d`.

For `d = 0`, this is projectivity of `M`. For `d = n + 1`, it is a finite exact coordinate
sequence of projective terms `P i` ending in a surjective augmentation to `M`, with exact
consecutive maps and an injective top differential.
-/
@[stacks 0CXC "coordinate projective resolution of bounded length"]
def HasLengthLE (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  match d with
  | 0 => Projective M
  | n + 1 =>
      ∃ (P : Fin (n + 2) → ModuleCat.{v} R),
        (∀ i, Projective (P i)) ∧
          ∃ (δ : (i : Fin (n + 1)) → P i.succ ⟶ P i.castSucc)
            (π : P 0 ⟶ M),
            Function.Surjective π.hom ∧
              Function.Exact (δ 0).hom π.hom ∧
              (∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom) ∧
                Function.Injective (δ (Fin.last n)).hom

/-- A coordinate projective resolution has length at most zero exactly when its target is projective.
-/
@[stacks 0CXC "zero-length coordinate projective resolution"]
theorem HasLengthLE.zero_iff (M : ModuleCat.{v} R) :
    HasLengthLE M 0 ↔ Projective M := Iff.rfl

/-- The positive-length coordinate predicate decomposes into a projective presentation and a
shorter coordinate resolution of its kernel.
-/
@[stacks 0CXC "successor decomposition of a coordinate projective resolution"]
theorem HasLengthLE.exists_projectivePresentation {M : ModuleCat.{v} R} {n : ℕ}
    (hM : HasLengthLE M (n + 1)) :
    ∃ (P₀ : ModuleCat.{v} R) (π : P₀ ⟶ M),
      Projective P₀ ∧
        Function.Surjective π.hom ∧
          HasLengthLE (ModuleCat.of R (LinearMap.ker π.hom)) n := by
  rcases hM with ⟨P, hP, δ, π, hπ, h₀, hδ, hinj⟩
  refine ⟨P 0, π, hP 0, hπ, ?_⟩
  let ε : P 1 →ₗ[R] LinearMap.ker π.hom :=
    (δ 0).hom.codRestrict _ (fun x => h₀.apply_apply_eq_zero x)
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
      exact (Projective.iso_iff e.toModuleIso).mp (hP 1)
  | succ n =>
      refine ⟨(fun i => P i.succ), (fun i => hP i.succ),
        (fun i => δ i.succ), ModuleCat.ofHom ε, hε, ?_, ?_, ?_⟩
      · intro x
        exact Subtype.ext_iff.trans (hδ 0 x)
      · intro i
        exact hδ i.succ
      · exact hinj

/-- A projective presentation and a shorter kernel resolution extend to the successor length.
-/
@[stacks 0CXC "successor construction for a coordinate projective resolution"]
theorem HasLengthLE.succ_of_projectivePresentation {M : ModuleCat.{v} R}
    {P₀ : ModuleCat.{v} R} (π : P₀ ⟶ M) (hP₀ : Projective P₀)
    (hπ : Function.Surjective π.hom) {n : ℕ}
    (hker : HasLengthLE (ModuleCat.of R (LinearMap.ker π.hom)) n) :
    HasLengthLE M (n + 1) := by
  let K : ModuleCat.{v} R := ModuleCat.of R (LinearMap.ker π.hom)
  let ι : K ⟶ P₀ := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
  cases n with
  | zero =>
      let Q : Fin 2 → ModuleCat.{v} R := Fin.cases P₀ (fun _ => K)
      refine ⟨Q, ?_, (Fin.cases ι (fun i => Fin.elim0 i)), π, hπ, ?_, ?_, ?_⟩
      · intro i
        exact Fin.cases hP₀ (fun _ => hker) i
      · exact LinearMap.exact_subtype_ker_map π.hom
      · intro i
        exact Fin.elim0 i
      · exact Subtype.val_injective
  | succ n =>
      rcases hker with ⟨Q, hQ, δ, ε, hε, h₀, hδ, hinj⟩
      let Q' : Fin (n + 3) → ModuleCat.{v} R := Fin.cases P₀ Q
      let δ' : (i : Fin (n + 2)) → Q' i.succ ⟶ Q' i.castSucc :=
        Fin.cases (ε ≫ ι) (fun i => δ i)
      refine ⟨Q', ?_, δ', π, hπ, ?_, ?_, ?_⟩
      · intro i
        exact Fin.cases hP₀ hQ i
      · exact (hε.comp_exact_iff_exact).mpr (LinearMap.exact_subtype_ker_map π.hom)
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Function.Injective.comp_exact_iff_exact
            (i := (LinearMap.ker π.hom).subtype) Subtype.val_injective).mpr h₀
        · exact hδ j
      · exact hinj

/-- The positive-length coordinate predicate is equivalent to the projective-presentation
recurrence exposed by `HasLengthLE.exists_projectivePresentation` and
`HasLengthLE.succ_of_projectivePresentation`.
-/
@[stacks 0CXC "coordinate projective resolution successor recurrence"]
theorem HasLengthLE.succ_iff (M : ModuleCat.{v} R) (n : ℕ) :
    HasLengthLE M (n + 1) ↔
    ∃ (P₀ : ModuleCat.{v} R) (π : P₀ ⟶ M),
      Projective P₀ ∧
          Function.Surjective π.hom ∧
            HasLengthLE (ModuleCat.of R (LinearMap.ker π.hom)) n := by
  constructor
  · exact HasLengthLE.exists_projectivePresentation
  · rintro ⟨P, π, hP, hπ, hker⟩
    exact HasLengthLE.succ_of_projectivePresentation π hP hπ hker

/-- Stacks `0CXC`: a coordinate bounded projective resolution determines the canonical
categorical bounded-resolution predicate. -/
@[stacks 0CXC "coordinate-to-categorical bounded projective resolution"]
theorem HasLengthLE.toCanonical {M : ModuleCat.{v} R} {d : ℕ}
    (hM : HasLengthLE M d) :
    CategoryTheory.ProjectiveResolution.HasLengthLE M d := sorry

/-- Stacks `0CXC`: a canonical bounded projective resolution admits its finite coordinate
description in `ModuleCat`. -/
@[stacks 0CXC "categorical-to-coordinate bounded projective resolution"]
theorem HasLengthLE.ofCanonical {M : ModuleCat.{v} R} {d : ℕ}
    (hM : CategoryTheory.ProjectiveResolution.HasLengthLE M d) :
    HasLengthLE M d := by
  cases d with
  | zero =>
      exact (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM.hasProjectiveDimensionLE
  | succ n =>
      obtain ⟨P, hP⟩ := hM
      have h_epi : Epi (P.π.f 0) := Limits.epi_of_isColimit_cofork P.isColimitCokernelCofork
      refine ⟨(fun i => P.complex.X i.val), (fun i => P.projective i.val),
        (fun i => P.complex.d (i.val + 1) i.val), P.π.f 0,
        (ModuleCat.epi_iff_surjective (P.π.f 0)).mp h_epi, ?_, ?_, ?_⟩
      · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀
      · intro i
        exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i.val)
      · have h_mono : Mono (P.complex.d (n + 1) n) :=
          (P.exact_succ n).mono_g ((hP (n + 2) (by omega)).eq_zero_of_src _)
        exact (ModuleCat.mono_iff_injective (P.complex.d (n + 1) n)).mp h_mono

/-- Stacks `0CXC`: a coordinate bounded projective resolution bounds the projective dimension of
its target. -/
@[stacks 0CXC "projective dimension from a coordinate bounded projective resolution"]
theorem HasLengthLE.hasProjectiveDimensionLE {M : ModuleCat.{v} R} {d : ℕ}
    (hM : HasLengthLE M d) :
    HasProjectiveDimensionLE M d := by
  induction d generalizing M with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hM
  | succ n ih =>
      obtain ⟨P₀, π, hP₀, hπ, hker⟩ := hM.exists_projectivePresentation
      haveI : Epi π := (ModuleCat.epi_iff_surjective _).mpr hπ
      have hS : (ShortComplex.mk (Limits.kernel.ι π) π (Limits.kernel.condition π)).ShortExact :=
        { exact := ShortComplex.exact_kernel π }
      have hdim : HasProjectiveDimensionLE (Limits.kernel π) n := by
        letI := ih hker
        exact hasProjectiveDimensionLT_of_iso (ModuleCat.kernelIsoKer π).symm (n + 1)
      exact (hS.hasProjectiveDimensionLT_X₃_iff n hP₀).mpr hdim

/-- Stacks `0CXC`: a projective-dimension bound yields a coordinate bounded projective resolution
once a projective resolution of the target is available.

The local `HasProjectiveResolution M` assumption is intentionally weaker than imposing
`Small.{v} R` or a global enough-projectives instance on `ModuleCat R`. -/
@[stacks 0CXC "coordinate bounded projective resolution from projective dimension"]
theorem HasLengthLE.of_hasProjectiveDimensionLE {M : ModuleCat.{v} R} {d : ℕ}
    [CategoryTheory.HasProjectiveResolution M] (hM : HasProjectiveDimensionLE M d) :
    HasLengthLE M d := by
  apply HasLengthLE.ofCanonical
  exact ((CategoryTheory.ProjectiveResolution.projectiveDimensionLE_tfae (X := M) d).out 0 1).mp hM

end Coordinate

/-- Stacks `0CXC`: the augmentation row of a projective resolution is exact when viewed as a
pair of linear maps. -/
@[stacks 0CXC "projective-resolution augmentation exactness"]
theorem exact_zero_hom
    {M : ModuleCat.{v} R} (P : CategoryTheory.ProjectiveResolution M) :
    Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀

/-- Stacks `0CXC`: two consecutive differentials of a projective resolution are exact when
viewed as linear maps. -/
@[stacks 0CXC "projective-resolution differential exactness"]
theorem exact_succ_hom
    {M : ModuleCat.{v} R} (P : CategoryTheory.ProjectiveResolution M) (n : ℕ) :
    Function.Exact (P.complex.d (n + 2) (n + 1)).hom (P.complex.d (n + 1) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n)

end CategoryTheory.ModuleCat.ProjectiveResolution
