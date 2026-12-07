module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.LinearAlgebra.LinearMap.CoefficientIdeal
public import ReasLib.LinearAlgebra.ProductRange

/-!
# The product-splitting locus of a split linear map

For a split map into a binary product, a chosen retraction determines two projectors of the
source.  The two cross-coordinate maps measure whether the image is a product of submodules.
Their coefficient ideals define a closed splitting locus, independent of the chosen retraction.
@stack 0F80
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace LinearMap.ProductRange

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N₁ : Type v} [AddCommGroup N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommGroup N₂] [Module R N₂]

/-- The endomorphism of the source obtained by projecting to the first target factor and then
using a chosen retraction. -/
@[stacks 0F80 "first splitting projector"]
def fstProjector (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] M :=
  (r.comp (LinearMap.inl R N₁ N₂)).comp ((LinearMap.fst R N₁ N₂).comp s)

/-- The endomorphism of the source obtained by projecting to the second target factor and then
using a chosen retraction. -/
@[stacks 0F80 "second splitting projector"]
def sndProjector (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] M :=
  (r.comp (LinearMap.inr R N₁ N₂)).comp ((LinearMap.snd R N₁ N₂).comp s)

/-- The first target coordinate contributed by the second projector. -/
@[stacks 0F80 "first cross-coordinate map"]
def fstCross (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] N₁ :=
  ((LinearMap.fst R N₁ N₂).comp s).comp (sndProjector s r)

/-- The second target coordinate contributed by the first projector. -/
@[stacks 0F80 "second cross-coordinate map"]
def sndCross (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] N₂ :=
  ((LinearMap.snd R N₁ N₂).comp s).comp (fstProjector s r)

/-- A split pair-valued map has product-shaped image exactly when its two cross-coordinate maps
vanish. -/
theorem identifiesWithProdSubmodules_iff_cross_eq_zero
    (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M)
    (hr : r.comp s = LinearMap.id) :
    s.identifiesWithProdSubmodules ↔ fstCross s r = 0 ∧ sndCross s r = 0 := by
  have hrs (m : M) : r (s m) = m := LinearMap.congr_fun hr m
  rw [LinearMap.identifiesWithProdSubmodules_iff_rangeIsProduct]
  constructor
  · rintro ⟨_, hp⟩
    have hfst (m : M) : ∃ n, s n = ((s m).1, 0) := by
      apply LinearMap.mem_range.mp
      rw [hp]
      exact ⟨⟨m, rfl⟩, Submodule.zero_mem _⟩
    have hsnd (m : M) : ∃ n, s n = (0, (s m).2) := by
      apply LinearMap.mem_range.mp
      rw [hp]
      exact ⟨Submodule.zero_mem _, ⟨m, rfl⟩⟩
    constructor
    · ext m
      obtain ⟨n, hn⟩ := hsnd m
      change (s (r (0, (s m).2))).1 = 0
      rw [← hn, hrs, hn]
    · ext m
      obtain ⟨n, hn⟩ := hfst m
      change (s (r ((s m).1, 0))).2 = 0
      rw [← hn, hrs, hn]
  · rintro ⟨hf, hg⟩
    refine ⟨fun x y h => by simpa only [hrs] using congrArg r h, ?_⟩
    have hsum (m : M) : fstProjector s r m + sndProjector s r m = m := by
      change r ((s m).1, 0) + r (0, (s m).2) = m
      rw [← map_add]
      simpa using hrs m
    have hf' (m : M) : (s (sndProjector s r m)).1 = 0 :=
      LinearMap.congr_fun hf m
    have hg' (m : M) : (s (fstProjector s r m)).2 = 0 :=
      LinearMap.congr_fun hg m
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩
    · rintro ⟨x, y⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
      refine ⟨fstProjector s r m + sndProjector s r n, ?_⟩
      have hm := congrArg (fun z => (s z).1) (hsum m)
      have hn := congrArg (fun z => (s z).2) (hsum n)
      simp only [map_add, Prod.fst_add, Prod.snd_add, hf', hg', add_zero,
        zero_add] at hm hn ⊢
      apply Prod.ext
      · simpa only [Prod.fst_add, hf', add_zero, LinearMap.comp_apply,
          LinearMap.fst_apply] using hm
      · simpa only [Prod.snd_add, hg', zero_add, LinearMap.comp_apply,
          LinearMap.snd_apply] using hn

/-- After arbitrary extension of scalars, product-shaped image is equivalent to vanishing of the
base changes of the two cross-coordinate maps. -/
theorem baseChangeIdentifiesWithProdSubmodules_iff_cross_eq_zero
    (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M)
    (hr : r.comp s = LinearMap.id)
    (S : Type*) [CommRing S] [Algebra R S] :
    s.baseChangeIdentifiesWithProdSubmodules S ↔
      (fstCross s r).baseChange S = 0 ∧ (sndCross s r).baseChange S = 0 := by
  let e := TensorProduct.prodRight R S S N₁ N₂
  let t := s.baseChangePairMap S
  let q := (r.baseChange S).comp e.symm.toLinearMap
  have hq : q.comp t = LinearMap.id := by
    ext m
    change r.baseChange S (e.symm (e (s.baseChange S (1 ⊗ₜ[R] m)))) = _
    simp only [e.symm_apply_apply, LinearMap.baseChange_tmul]
    simpa using congrArg (fun z => (1 : S) ⊗ₜ[R] z) (LinearMap.congr_fun hr m)
  have he₁ (x : N₁) : e.symm ((1 : S) ⊗ₜ[R] x, 0) =
      (1 : S) ⊗ₜ[R] (x, (0 : N₂)) := by
    apply e.symm_apply_eq.mpr
    simp [e]
  have he₂ (y : N₂) : e.symm (0, (1 : S) ⊗ₜ[R] y) =
      (1 : S) ⊗ₜ[R] ((0 : N₁), y) := by
    apply e.symm_apply_eq.mpr
    simp [e]
  have hfst : fstCross t q = (fstCross s r).baseChange S := by
    ext m
    simp [fstCross, sndProjector, t, q, he₂]
  have hsnd : sndCross t q = (sndCross s r).baseChange S := by
    ext m
    simp [sndCross, fstProjector, t, q, he₁]
  exact (identifiesWithProdSubmodules_iff_cross_eq_zero t q hq).trans
    (by rw [hfst, hsnd])

/-- The ideal cutting out the locus where a split pair-valued map has product-shaped image. -/
@[stacks 0F80 "product-splitting ideal"]
def splittingIdeal (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : Ideal R :=
  coefficientIdeal (fstCross s r) + coefficientIdeal (sndCross s r)

/-- A retraction of a pair-valued linear map, recorded at the linear-map level. -/
@[stacks 0F80 "linear retraction of a product-valued map"]
def Retraction (s : M →ₗ[R] N₁ × N₂) :=
  { r : N₁ × N₂ →ₗ[R] M // r.comp s = LinearMap.id }

/-- The canonical product-splitting locus ideal, defined as the infimum of the splitting ideals
attached to all retractions.  If no retraction exists, this has the standard empty-infimum value
`⊤`. -/
@[stacks 0F80 "canonical product-splitting locus ideal"]
def locusIdeal (s : M →ₗ[R] N₁ × N₂) : Ideal R :=
  ⨅ r : Retraction s, splittingIdeal s r.1

/-- The splitting ideal is finitely generated when the source is finite and both targets are
projective. -/
theorem splittingIdeal_fg [Module.Finite R M]
    [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) :
    (splittingIdeal s r).FG := by
  classical
  rcases coefficientIdeal_fg (fstCross s r) with ⟨A, hA⟩
  rcases coefficientIdeal_fg (sndCross s r) with ⟨B, hB⟩
  refine ⟨A ∪ B, ?_⟩
  simp only [splittingIdeal, Finset.coe_union, Ideal.span_union, hA, hB, add_eq_sup]

/-- An algebra kills the splitting ideal exactly when the corresponding base-changed map has
product-shaped image. -/
theorem splittingIdeal_le_ker_iff
    [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M)
    (hr : r.comp s = LinearMap.id)
    (S : Type*) [CommRing S] [Algebra R S] :
    splittingIdeal s r ≤ RingHom.ker (algebraMap R S) ↔
      s.baseChangeIdentifiesWithProdSubmodules S := by
  rw [splittingIdeal, add_le_iff,
    coefficientIdeal_le_ker_iff_baseChange_eq_zero,
    coefficientIdeal_le_ker_iff_baseChange_eq_zero]
  exact (baseChangeIdentifiesWithProdSubmodules_iff_cross_eq_zero s r hr S).symm

/-- For a split map, the splitting ideal is independent of the chosen retraction. -/
theorem splittingIdeal_eq
    [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (r r' : N₁ × N₂ →ₗ[R] M)
    (hr : r.comp s = LinearMap.id) (hr' : r'.comp s = LinearMap.id) :
    splittingIdeal s r = splittingIdeal s r' := by
  have hle (r₁ r₂ : N₁ × N₂ →ₗ[R] M)
      (h₁ : r₁.comp s = LinearMap.id) (h₂ : r₂.comp s = LinearMap.id) :
      splittingIdeal s r₁ ≤ splittingIdeal s r₂ := by
    let I := splittingIdeal s r₂
    have hker : RingHom.ker (algebraMap R (R ⧸ I)) = I := by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    have h₂' : splittingIdeal s r₂ ≤ RingHom.ker (algebraMap R (R ⧸ I)) := by
      rw [hker]
    have hp := (splittingIdeal_le_ker_iff s r₂ h₂ (R ⧸ I)).mp h₂'
    have h₁' := (splittingIdeal_le_ker_iff s r₁ h₁ (R ⧸ I)).mpr hp
    rwa [hker] at h₁'
  exact le_antisymm (hle r r' hr hr') (hle r' r hr' hr)

/-- For a split map with projective targets, the canonical locus ideal agrees with the ideal
computed from any displayed retraction. -/
theorem locusIdeal_eq_splittingIdeal
    [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M)
    (hr : r.comp s = LinearMap.id) :
    locusIdeal s = splittingIdeal s r := by
  apply le_antisymm
  · exact iInf_le (fun r' : Retraction s => splittingIdeal s r'.1) ⟨r, hr⟩
  · refine le_iInf (fun r' => ?_)
    exact le_of_eq (splittingIdeal_eq s r r'.1 hr r'.2)

/-- For a split map with projective targets, an algebra kills the canonical locus ideal exactly
when the base-changed map has product-shaped image. -/
theorem locusIdeal_le_ker_iff
    [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (hs : IsSplitMono (ModuleCat.ofHom s))
    (S : Type*) [CommRing S] [Algebra R S] :
    locusIdeal s ≤ RingHom.ker (algebraMap R S) ↔
      s.baseChangeIdentifiesWithProdSubmodules S := by
  let sm : SplitMono (ModuleCat.ofHom s) := Classical.choice hs.exists_splitMono
  let r : N₁ × N₂ →ₗ[R] M := sm.retraction.hom
  have hr : r.comp s = LinearMap.id := by
    have h := congrArg ModuleCat.Hom.hom sm.id
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id] using h
  rw [locusIdeal_eq_splittingIdeal s r hr]
  exact splittingIdeal_le_ker_iff s r hr S

/-- The canonical product-splitting locus ideal is finitely generated for a split map from a
finite module to a product of projective modules. -/
theorem locusIdeal_fg
    [Module.Finite R M] [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (hs : IsSplitMono (ModuleCat.ofHom s)) :
    (locusIdeal s).FG := by
  let sm : SplitMono (ModuleCat.ofHom s) := Classical.choice hs.exists_splitMono
  let r : N₁ × N₂ →ₗ[R] M := sm.retraction.hom
  have hr : r.comp s = LinearMap.id := by
    have h := congrArg ModuleCat.Hom.hom sm.id
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id] using h
  rw [locusIdeal_eq_splittingIdeal s r hr]
  exact splittingIdeal_fg s r

/-- A split map from a finite module to a product of projective modules has a finitely generated
ideal which universally cuts out its product-splitting locus. -/
theorem exists_fgIdeal_of_finite_source
    [Module.Finite R M] [Module.Projective R N₁] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (hs : IsSplitMono (ModuleCat.ofHom s)) :
    ∃ J : Ideal R, J.FG ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S],
        J ≤ RingHom.ker (algebraMap R S) ↔
          s.baseChangeIdentifiesWithProdSubmodules S := by
  refine ⟨locusIdeal s, locusIdeal_fg s hs, ?_⟩
  exact fun S _ _ => locusIdeal_le_ker_iff s hs S

/-- Stacks Project, Lemma 15.97.7 (Tag 0F80): the product-splitting locus of a split injection
between finite projective modules is cut out by a finitely generated ideal. -/
@[stacks 0F80 "product-splitting locus of a split injection"]
theorem exists_fgIdeal
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N₁] [Module.Projective R N₁]
    [Module.Finite R N₂] [Module.Projective R N₂]
    (s : M →ₗ[R] N₁ × N₂) (hs : IsSplitMono (ModuleCat.ofHom s)) :
    ∃ J : Ideal R, J.FG ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S],
        J ≤ RingHom.ker (algebraMap R S) ↔
          s.baseChangeIdentifiesWithProdSubmodules S := by
  exact exists_fgIdeal_of_finite_source s hs

end LinearMap.ProductRange
