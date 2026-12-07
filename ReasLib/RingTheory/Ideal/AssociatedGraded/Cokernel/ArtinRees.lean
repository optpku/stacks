module

public import ReasLib.RingTheory.Filtration.ArtinRees.LinearMap
import ReasLib.RingTheory.Filtration.ArtinRees.Perturbation
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated graded cokernels under Artin--Rees perturbations

This leaf owns the explicit degreewise comparison between the associated
graded modules of two cokernels.  The construction uses a common quotient
presentation inside `I ^ n N`; its public endpoint is a degree-preserving
linear equivalence over `Ideal.AssociatedGraded.ring I`. The perturbed maps
are required to form a complex; this supplies the perturbed Artin--Rees bound
without Noetherian or Jacobson hypotheses.

@stack 07VF
-/

@[expose] public section

open scoped DirectSum Pointwise
open LinearMap

universe u v w x

noncomputable section

namespace Ideal.AssociatedGraded.Cokernel

variable {A : Type u} [CommRing A]
variable {L : Type v} [AddCommGroup L] [Module A L]
variable {M : Type w} [AddCommGroup M] [Module A M]
variable {N : Type x} [AddCommGroup N] [Module A N]

/-- The denominator in the ambient `I ^ n N` presentation of the degree-`n`
associated graded piece of `N ⧸ LinearMap.range g`. -/
@[stacks 07VF "denominator of an associated-graded cokernel piece"]
abbrev denominator (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    Submodule A (stage I N n) :=
  Submodule.comap (stage I N n).subtype
    (stage I N (n + 1) ⊔ LinearMap.range g ⊓ stage I N n)

/-- The quotient map `N → N ⧸ LinearMap.range g` sends the degree-`n`
filtration stage into the corresponding stage of the cokernel. -/
theorem stageMap_mem (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) (z : stage I N n) :
    (LinearMap.range g).mkQ z.1 ∈ stage I (N ⧸ LinearMap.range g) n := by
  exact Ideal.PowerSubmodule.map_mem I (LinearMap.range g).mkQ n z.2

/-- The stage map induced by `N → N ⧸ LinearMap.range g`. -/
@[stacks 07VF "stage map to the cokernel filtration"]
def stageMap (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    stage I N n →ₗ[A] stage I (N ⧸ LinearMap.range g) n :=
  LinearMap.codRestrict (stage I (N ⧸ LinearMap.range g) n)
    ((LinearMap.range g).mkQ.comp (stage I N n).subtype)
    (stageMap_mem I g n)

/-- The ambient-stage map to the degree-`n` associated graded piece of the
cokernel of `g`. -/
@[stacks 07VF "map to an associated-graded cokernel piece"]
def pieceMap (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    stage I N n →ₗ[A] piece I (N ⧸ LinearMap.range g) n :=
  ((stage I (N ⧸ LinearMap.range g) (n + 1)).submoduleOf
      (stage I (N ⧸ LinearMap.range g) n)).mkQ.comp (stageMap I g n)

/-- The kernel of `pieceMap` is its explicit ambient denominator. -/
theorem pieceMap_ker (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    LinearMap.ker (pieceMap I g n) = denominator I g n := by
  have hmap : (stage I N (n + 1)).map (LinearMap.range g).mkQ =
      stage I (N ⧸ LinearMap.range g) (n + 1) := by
    change (I ^ (n + 1) • (⊤ : Submodule A N)).map (LinearMap.range g).mkQ =
      I ^ (n + 1) • (⊤ : Submodule A (N ⧸ LinearMap.range g))
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  have hpre : Submodule.comap (LinearMap.range g).mkQ
      (stage I (N ⧸ LinearMap.range g) (n + 1)) =
      LinearMap.range g ⊔ stage I N (n + 1) := by
    rw [← hmap, Submodule.comap_map_mkQ]
  ext z
  change (Submodule.Quotient.mk (stageMap I g n z) :
      piece I (N ⧸ LinearMap.range g) n) = 0 ↔
    z.1 ∈ stage I N (n + 1) ⊔ LinearMap.range g ⊓ stage I N n
  rw [Submodule.Quotient.mk_eq_zero]
  change z.1 ∈ Submodule.comap (LinearMap.range g).mkQ
      (stage I (N ⧸ LinearMap.range g) (n + 1)) ↔ _
  rw [hpre]
  constructor
  · intro hz
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hz
    have hs' : s ∈ stage I N n :=
      Ideal.PowerSubmodule.stage_antitone I (Nat.le_succ n) hs
    have hr' : r ∈ stage I N n := by
      have h : r = z.1 - s := by rw [← hrs, add_sub_cancel_right]
      rw [h]
      exact Submodule.sub_mem _ z.2 hs'
    exact Submodule.mem_sup.mpr ⟨s, hs, r, ⟨hr, hr'⟩, by
      simpa only [add_comm] using hrs⟩
  · intro hz
    obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.mp hz
    exact Submodule.mem_sup.mpr ⟨r, hr.1, s, hs, by
      simpa only [add_comm] using hsr⟩

/-- Every class in a cokernel's degree-`n` associated graded piece lifts
from the ambient stage `I ^ n N`. -/
theorem pieceMap_surjective (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    Function.Surjective (pieceMap I g n) := by
  have hs : Function.Surjective (stageMap I g n) := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.PowerSubmodule.map_surjective I
      (LinearMap.range g).mkQ (Submodule.mkQ_surjective _) n y
    exact ⟨z, hz⟩
  exact (Submodule.mkQ_surjective _).comp hs

/-- The explicit ambient quotient model of a cokernel's degree-`n`
associated graded piece. -/
@[stacks 07VF "ambient quotient model of a cokernel piece"]
def internalPieceEquiv (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    (stage I N n ⧸ denominator I g n) ≃ₗ[A]
      piece I (N ⧸ LinearMap.range g) n :=
  (Submodule.quotEquivOfEq _ _ (pieceMap_ker I g n).symm).trans
    ((pieceMap I g n).quotKerEquivOfSurjective (pieceMap_surjective I g n))

/-- The ambient quotient presentation sends the class of a stage representative
back to its canonical class in the cokernel piece. -/
@[simp] theorem internalPieceEquiv_mk (I : Ideal A) (g : M →ₗ[A] N)
    (n : ℕ) (z : stage I N n) :
    internalPieceEquiv I g n (Submodule.Quotient.mk z) = pieceMap I g n z := by
  simp [internalPieceEquiv]

/-- A perturbation of an exact complex that remains a complex gives the same
ambient denominator in every associated graded degree, under the stated
Artin--Rees bounds. -/
theorem denominator_eq_of_congr_mod_pow_and_artinRees
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (n : ℕ) :
    denominator I g n = denominator I g' n := by
  have hle (g g' : M →ₗ[A] N) (hg : g.IsArtinReesBound I c)
      (hgg' : LinearMap.range (g' - g) ≤ stage I N (c + 1)) :
      stage I N (n + 1) ⊔ LinearMap.range g ⊓ stage I N n ≤
        stage I N (n + 1) ⊔ LinearMap.range g' ⊓ stage I N n := by
    refine sup_le le_sup_left ?_
    intro y hy
    have hlift : y ∈ (stage I M (n - c)).map g := by
      by_cases hcn : c ≤ n
      · exact hg n hcn hy
      · simpa [stage, Ideal.PowerSubmodule.stage,
          Nat.sub_eq_zero_of_le (by omega : n ≤ c)] using hy.1
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hlift
    have hshift : (stage I M (n - c)).map (g' - g) ≤ stage I N (n + 1) := by
      calc
        (stage I M (n - c)).map (g' - g) =
            I ^ (n - c) • LinearMap.range (g' - g) := by
          rw [stage, Ideal.PowerSubmodule.stage, Submodule.map_smul'', Submodule.map_top]
        _ ≤ I ^ (n - c) • (I ^ (c + 1) • (⊤ : Submodule A N)) :=
          smul_mono_right _ hgg'
        _ = stage I N ((n - c) + (c + 1)) := by
          rw [← Submodule.mul_smul, ← pow_add]
        _ ≤ stage I N (n + 1) := Ideal.PowerSubmodule.stage_antitone I (by omega)
    have hdiff : g' x - g x ∈ stage I N (n + 1) :=
      hshift (Submodule.mem_map_of_mem hx)
    have hg'x : g' x ∈ stage I N n := by
      have hd := Ideal.PowerSubmodule.stage_antitone I (Nat.le_succ n) hdiff
      simpa only [sub_add_cancel] using (stage I N n).add_mem hd hy.2
    exact Submodule.mem_sup.mpr
      ⟨g x - g' x, by simpa only [neg_sub] using (stage I N (n + 1)).neg_mem hdiff,
        g' x, ⟨LinearMap.mem_range_self g' x, hg'x⟩, sub_add_cancel _ _⟩
  have hg' := hf.of_exact_of_congr_mod_pow hg hexact hff' hgg' hcomplex'
  have hreverse : LinearMap.range (g - g') ≤ stage I N (c + 1) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    simpa only [LinearMap.sub_apply, neg_sub] using
      (stage I N (c + 1)).neg_mem (hgg' (LinearMap.mem_range_self (g' - g) x))
  exact congrArg (Submodule.comap (stage I N n).subtype)
    (le_antisymm (hle g g' hg hgg') (hle g' g hg' hreverse))

/-- Lemma 15.4.2, degree `n`: an Artin--Rees perturbation induces a
canonical equivalence of the degree-`n` associated graded cokernel pieces. -/
@[stacks 07VF "degreewise associated graded cokernel equivalence"]
def pieceEquiv
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (n : ℕ) :
    piece I (N ⧸ LinearMap.range g) n ≃ₗ[A]
      piece I (N ⧸ LinearMap.range g') n :=
  (internalPieceEquiv I g n).symm.trans <|
    (Submodule.quotEquivOfEq _ _
      (denominator_eq_of_congr_mod_pow_and_artinRees
        I hf hg hexact hff' hgg' hcomplex' n)).trans <|
      internalPieceEquiv I g' n

/-- The degreewise comparison preserves the class of every ambient representative. -/
@[simp] theorem pieceEquiv_pieceMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) (n : ℕ) (z : stage I N n) :
    pieceEquiv I hf hg hexact hff' hgg' hcomplex' n (pieceMap I g n z) =
      pieceMap I g' n z := by
  change internalPieceEquiv I g' n
    (Submodule.quotEquivOfEq _ _ _ ((internalPieceEquiv I g n).symm
      (pieceMap I g n z))) = _
  rw [← internalPieceEquiv_mk I g n z, LinearEquiv.symm_apply_apply,
    Submodule.quotEquivOfEq_mk, internalPieceEquiv_mk]

/-- Homogeneous scalars act on a direct-sum generator by the homogeneous action. -/
theorem grade_smul_lof (I : Ideal A) (P : Type*) [AddCommGroup P] [Module A P]
    (d n : ℕ) (a : grade I d) (z : piece I P n) :
    (a : ring I) • DirectSum.lof A ℕ (piece I P) n z =
      DirectSum.lof A ℕ (piece I P) (d + n) (gradeSMul I d n a z) := by
  change (DirectSum.decompose (grade I) (a : ring I)) •
    (DirectSum.of (piece I P) n z) = DirectSum.of (piece I P) (d + n) _
  rw [DirectSum.decompose_coe]
  exact DirectSum.Gmodule.of_smul_of (fun n ↦ ↥(grade I n)) (piece I P) a z

/-- The canonical ambient-piece map commutes with homogeneous multiplication. -/
theorem pieceMap_gradeSMul (I : Ideal A) (g : M →ₗ[A] N)
    (d n : ℕ) (x : stage I A d) (y : stage I N n) :
    gradeSMul I d n (stageClassLinear I d x) (pieceMap I g n y) =
      pieceMap I g (d + n) ⟨(x : A) • (y : N), smul_mem_stage I x y⟩ := by
  change gradeSMul I d n (stageClassLinear I d x)
    (Submodule.Quotient.mk (stageMap I g n y)) = _
  rw [gradeSMul_stageClass]
  rfl

/-- The direct-sum map assembled from the degreewise cokernel equivalences. -/
@[stacks 07VF "direct-sum associated-graded comparison map"]
def linearMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g) →ₗ[A]
      gradedModule I (N ⧸ LinearMap.range g') :=
  DirectSum.lmap fun n ↦ (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n).toLinearMap

/-- The direct-sum map assembled from the inverse degreewise equivalences. -/
@[stacks 07VF "inverse direct-sum associated-graded comparison"]
def linearInvMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g') →ₗ[A]
      gradedModule I (N ⧸ LinearMap.range g) :=
  DirectSum.lmap fun n ↦ (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n).symm.toLinearMap

/-- The inverse direct-sum map is a left inverse to the forward map. -/
theorem linearInvMap_comp_linearMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    (linearInvMap I hf hg hexact hff' hgg' hcomplex').comp
      (linearMap I hf hg hexact hff' hgg' hcomplex') = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  ext z
  simp [linearMap, linearInvMap]

/-- The inverse direct-sum map is a right inverse to the forward map. -/
theorem linearMap_comp_linearInvMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    (linearMap I hf hg hexact hff' hgg' hcomplex').comp
      (linearInvMap I hf hg hexact hff' hgg' hcomplex') = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  ext z
  simp [linearMap, linearInvMap]

/-- The underlying `A`-linear equivalence of the associated graded
cokernels, assembled degreewise. -/
@[stacks 07VF "underlying linear associated graded cokernel equivalence"]
def linearEquiv
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g) ≃ₗ[A]
      gradedModule I (N ⧸ LinearMap.range g') :=
  LinearEquiv.ofLinear
    (linearMap I hf hg hexact hff' hgg' hcomplex')
    (linearInvMap I hf hg hexact hff' hgg' hcomplex')
    (linearMap_comp_linearInvMap I hf hg hexact hff' hgg' hcomplex')
    (linearInvMap_comp_linearMap I hf hg hexact hff' hgg' hcomplex')

/-- The underlying linear equivalence acts on each direct-sum generator by
the corresponding degreewise equivalence. -/
@[stacks 07VF "degreewise action of the underlying cokernel equivalence"]
theorem linearEquiv_lof
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (n : ℕ) (z : piece I (N ⧸ LinearMap.range g) n) :
    linearEquiv I hf hg hexact hff' hgg' hcomplex'
        (DirectSum.lof A ℕ (piece I (N ⧸ LinearMap.range g)) n z) =
      DirectSum.lof A ℕ (piece I (N ⧸ LinearMap.range g')) n
        (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n z) := by
  change linearMap I hf hg hexact hff' hgg' hcomplex' _ = _
  exact DirectSum.lmap_lof _ n z

/-- The direct-sum comparison commutes with the canonical action of
`Ideal.AssociatedGraded.ring I`. -/
theorem linearMap_map_smul
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (a : ring I) (z : gradedModule I (N ⧸ LinearMap.range g)) :
    linearMap I hf hg hexact hff' hgg' hcomplex' (a • z) =
      a • linearMap I hf hg hexact hff' hgg' hcomplex' z := by
  classical
  have hhom (d n : ℕ) (a : grade I d)
      (z : piece I (N ⧸ LinearMap.range g) n) :
      pieceEquiv I hf hg hexact hff' hgg' hcomplex' (d + n)
          (gradeSMul I d n a z) =
        gradeSMul I d n a (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n z) := by
    obtain ⟨x, rfl⟩ := stageClassLinear_surjective I d a
    obtain ⟨y, rfl⟩ := pieceMap_surjective I g n z
    rw [pieceMap_gradeSMul, pieceEquiv_pieceMap, pieceEquiv_pieceMap,
      pieceMap_gradeSMul]
  induction a using DirectSum.Decomposition.inductionOn (grade I) with
  | zero => simp
  | @homogeneous d a =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | @of n z =>
      change linearMap I hf hg hexact hff' hgg' hcomplex'
        ((a : ring I) • DirectSum.lof A ℕ _ n z) = _
      rw [grade_smul_lof]
      simp only [linearMap, DirectSum.lmap_lof, DirectSum.lmap_of, LinearEquiv.coe_coe]
      rw [hhom]
      exact (grade_smul_lof I (N ⧸ LinearMap.range g') d n a
        (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n z)).symm
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]

/-- The inverse direct-sum comparison commutes with the canonical action of
`Ideal.AssociatedGraded.ring I`. -/
theorem linearInvMap_map_smul
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (a : ring I) (z : gradedModule I (N ⧸ LinearMap.range g')) :
    linearInvMap I hf hg hexact hff' hgg' hcomplex' (a • z) =
      a • linearInvMap I hf hg hexact hff' hgg' hcomplex' z := by
  apply (linearEquiv I hf hg hexact hff' hgg' hcomplex').injective
  change linearMap I hf hg hexact hff' hgg' hcomplex' _ =
    linearMap I hf hg hexact hff' hgg' hcomplex' _
  have hright (x : gradedModule I (N ⧸ LinearMap.range g')) :
      linearMap I hf hg hexact hff' hgg' hcomplex'
        (linearInvMap I hf hg hexact hff' hgg' hcomplex' x) = x :=
    LinearMap.congr_fun
      (linearMap_comp_linearInvMap I hf hg hexact hff' hgg' hcomplex') x
  rw [linearMap_map_smul, hright, hright]

/-- The associated graded cokernel comparison as a linear map over
`Ideal.AssociatedGraded.ring I`. -/
@[stacks 07VF "associated-graded cokernel comparison map"]
def map
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g) →ₗ[ring I]
      gradedModule I (N ⧸ LinearMap.range g') where
  toFun := linearMap I hf hg hexact hff' hgg' hcomplex'
  map_add' := (linearMap I hf hg hexact hff' hgg' hcomplex').map_add
  map_smul' := linearMap_map_smul I hf hg hexact hff' hgg' hcomplex'

/-- The inverse associated graded cokernel comparison as a linear map over
`Ideal.AssociatedGraded.ring I`. -/
@[stacks 07VF "inverse associated-graded cokernel comparison"]
def invMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g') →ₗ[ring I]
      gradedModule I (N ⧸ LinearMap.range g) where
  toFun := linearInvMap I hf hg hexact hff' hgg' hcomplex'
  map_add' := (linearInvMap I hf hg hexact hff' hgg' hcomplex').map_add
  map_smul' := linearInvMap_map_smul I hf hg hexact hff' hgg' hcomplex'

/-- The forward `Gr_I(A)`-linear map followed by its inverse is the identity. -/
theorem map_comp_invMap
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    (map I hf hg hexact hff' hgg' hcomplex').comp
      (invMap I hf hg hexact hff' hgg' hcomplex') = LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact LinearMap.congr_fun
    (linearMap_comp_linearInvMap I hf hg hexact hff' hgg' hcomplex') z

/-- The inverse `Gr_I(A)`-linear map followed by the forward map is the identity. -/
theorem invMap_comp_map
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    (invMap I hf hg hexact hff' hgg' hcomplex').comp
      (map I hf hg hexact hff' hgg' hcomplex') = LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact LinearMap.congr_fun
    (linearInvMap_comp_linearMap I hf hg hexact hff' hgg' hcomplex') z

/-- Lemma 15.4.2: an Artin--Rees perturbation induces a degree-preserving
`Gr_I(A)`-linear equivalence between the associated graded cokernels. -/
@[stacks 07VF "associated graded cokernel equivalence"]
def equiv
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    gradedModule I (N ⧸ LinearMap.range g) ≃ₗ[ring I]
      gradedModule I (N ⧸ LinearMap.range g') :=
  LinearEquiv.ofLinear
    (map I hf hg hexact hff' hgg' hcomplex')
    (invMap I hf hg hexact hff' hgg' hcomplex')
    (map_comp_invMap I hf hg hexact hff' hgg' hcomplex')
    (invMap_comp_map I hf hg hexact hff' hgg' hcomplex')

/-- The `Gr_I(A)`-linear equivalence acts degreewise on direct-sum
generators. -/
@[stacks 07VF "graded action of the associated graded cokernel equivalence"]
theorem equiv_lof
    (I : Ideal A) {c : ℕ} {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : LinearMap.range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : LinearMap.range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0)
    (n : ℕ) (z : piece I (N ⧸ LinearMap.range g) n) :
    equiv I hf hg hexact hff' hgg' hcomplex'
        (DirectSum.lof A ℕ (piece I (N ⧸ LinearMap.range g)) n z) =
      DirectSum.lof A ℕ (piece I (N ⧸ LinearMap.range g')) n
        (pieceEquiv I hf hg hexact hff' hgg' hcomplex' n z) := by
  exact linearEquiv_lof I hf hg hexact hff' hgg' hcomplex' n z

end Ideal.AssociatedGraded.Cokernel
