module

public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.LocalHypercover
import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology.Coskeleton
import ReasLib.AlgebraicTopology.Cech.Nerve.Coskeletal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of augmented simplicial presheaves

This leaf records the local-hypercover hypotheses under which an augmented
simplicial presheaf has the expected homology sheaves.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits
open Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

namespace SimplicialObject.Augmented.IsLocalHypercover.Homology

-- Use all small limits of presheaves directly, avoiding the imported finite-index
-- enumeration lemmas when constructing this coskeleton.
private theorem presheafPointwiseCoskeleton (n : ℕ)
    (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ Cᵒᵖ ⥤ Type (max w v)) :
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F :=
  fun Δ ↦ ((inferInstance : HasLimitsOfSize.{0, 0} (Cᵒᵖ ⥤ Type (max w v))).has_limits_of_shape
    (StructuredArrow Δ (SimplexCategory.Truncated.inclusion n).op)).has_limit
      (StructuredArrow.proj Δ (SimplexCategory.Truncated.inclusion n).op ⋙ F)

attribute [local instance] presheafPointwiseCoskeleton

set_option backward.isDefEq.respectTransparency false in
/-- In degree `p > 0`, the actual free abelian sheaf complex only sees degrees
`p + 1`, `p`, and `p - 1`. Thus a coskeleton retaining degree `p + 1` preserves
exactness in degree `p`. No local-hypercover assumption or left exactness of
sheafification is needed for this finite-degree comparison. -/
theorem exactAt_iff_cosk [HasWeakSheafify J AddCommGrpCat.{max w v}]
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v)))
    (p n : ℕ) (hp : 0 < p) (hn : p + 1 ≤ n) :
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (A.left ⋙ J.freeAbelianSheafFunctor)).ExactAt p ↔
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((SimplicialObject.cosk n).obj A.left ⋙ J.freeAbelianSheafFunctor)).ExactAt p := by
  let η := (SimplicialObject.coskAdj n).unit.app A.left
  have hη (j : ℕ) (hj : j ≤ n) : IsIso (η.app (op ⦋j⦌)) := by
    let q : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋j⦌, hj⟩
    let ε := (SimplicialObject.coskAdj n).counit.app
      ((SimplicialObject.truncation n).obj A.left)
    have h := NatTrans.congr_app
      ((SimplicialObject.coskAdj n).left_triangle_components A.left) q
    change η.app (op ⦋j⦌) ≫ ε.app q = 𝟙 _ at h
    haveI : IsIso (η.app (op ⦋j⦌) ≫ ε.app q) := by
      rw [h]
      infer_instance
    exact (isIso_comp_right_iff (η.app (op ⦋j⦌)) (ε.app q)).mp inferInstance
  let φ := (AlgebraicTopology.alternatingFaceMapComplex _).map
    (Functor.whiskerRight η J.freeAbelianSheafFunctor)
  have hφ (j : ℕ) (hj : j ≤ n) : IsIso (φ.f j) := by
    letI := hη j hj
    change IsIso (J.freeAbelianSheafFunctor.map (η.app (op ⦋j⦌)))
    infer_instance
  -- These are exactly the incoming, middle, and outgoing terms of `sc'`.
  letI := hφ (p + 1) hn
  letI := hφ p (by omega)
  letI := hφ (p - 1) (by omega)
  have hprev : (ComplexShape.down ℕ).prev p = p + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.down ℕ).next p = p - 1 :=
    (ComplexShape.down ℕ).next_eq' (by change p - 1 + 1 = p; omega)
  rw [HomologicalComplex.exactAt_iff' _ _ _ _ hprev hnext,
    HomologicalComplex.exactAt_iff' _ _ _ _ hprev hnext]
  let f := (HomologicalComplex.shortComplexFunctor' _ (ComplexShape.down ℕ)
    (p + 1) p (p - 1)).map φ
  letI : IsIso f.τ₁ := hφ (p + 1) hn
  letI : IsIso f.τ₂ := hφ p (by omega)
  letI : IsIso f.τ₃ := hφ (p - 1) (by omega)
  haveI : IsIso f := ShortComplex.isIso_of_isIso f
  exact ShortComplex.exact_iff_of_iso (asIso f)

set_option autoImplicit false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Positive-degree exactness for the free-abelian-sheaf complex of a local hypercover.

The proof transports the local Čech primitives along the canonical finite coskeleton tower,
including its special first arrow over the augmentation target. Local exactness is transported
before sheafification, so no site-sized coefficient-universe restriction is needed. Only the
last step uses weak sheafification; the strong-sheafification facade below is a corollary. -/
theorem exactAt_of_isLocalHypercover
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}
    (hA : A.IsLocalHypercover J) {p : ℕ} (hp : 0 < p) :
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (A.left ⋙ J.freeAbelianSheafFunctor)).ExactAt p := by
  letI := hA.zero
  let pcf := SimplicialPresheaf.Homology.presheafComplexFunctor (C := C)
  have hbase : Sheafification.LocalExactness.IsLocallyExact J
      ((pcf.obj (Coskeleton.relativeZero A).left).sc p) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    change Sheafification.LocalExactness.IsLocallyExact J
      ((SimplicialPresheaf.Homology.LocalCech.presheafComplex A.zeroMap).sc (q + 1))
    dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor]
    rw [ChainComplex.prev, ChainComplex.next_nat_succ,
      show q + 1 + 1 = q + 2 by omega]
    exact SimplicialPresheaf.Homology.LocalCech.presheafComplex_locallyExact J A.zeroMap q
  have htower (n : ℕ) : Sheafification.LocalExactness.IsLocallyExact J
      ((pcf.obj (Coskeleton.level A.left (n + 1))).sc p) := by
    induction n with
    | zero =>
        apply (SimplicialPresheaf.Homology.Comparison.locallyExact_iff_of_coskeletal_surjective
          J (Coskeleton.firstToRelativeZero A) 1 p ?_
          (Coskeleton.firstToRelativeZero_locallySurjective hA)
          (Coskeleton.level_isCoskeletal A.left 1 1 (le_refl _))
          (Arrow.cechNerve.isCoskeletalOne (Arrow.mk A.zeroMap))).2 hbase
        intro j hj
        have : j = 0 := by omega
        subst j
        exact Coskeleton.firstToRelativeZero_zero_isIso A
    | succ n ih =>
        exact (SimplicialPresheaf.Homology.Comparison.locallyExact_iff_of_coskeletal_surjective
          J (Coskeleton.succToSelf A.left (n + 1)) (n + 2) p
          (fun j hj ↦ Coskeleton.lowDegree_isIso A.left (n + 1) j (by omega))
          (Coskeleton.succToSelf_locallySurjective hA n)
          (Coskeleton.level_isCoskeletal A.left (n + 2) (n + 2) (le_refl _))
          (Coskeleton.level_isCoskeletal A.left (n + 1) (n + 2) (by omega))).2 ih
  -- Retain the incoming term p+1 as well as p and p-1. The three
  -- isomorphisms used by exactAt_iff_cosk are checked in its proof above.
  apply (exactAt_iff_cosk J A p (p + 1) hp (le_refl _)).2
  exact SimplicialPresheaf.Homology.weak_exactAt_of_locallyExact J _ p (htower p)

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}

/-- Lemma 25.4.4 (1): a local hypercover has vanishing positive-degree homology sheaves. -/
@[stacks 01GE "positive degrees"]
theorem succ_isZero (hA : A.IsLocalHypercover J) (n : ℕ) :
    IsZero ((SimplicialPresheaf.Homology.functor J (n + 1)).obj A.left) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  exact exactAt_of_isLocalHypercover J hA (p := n + 1) (by omega)

/-- Lemma 25.4.4 (2): the degree-zero homology of a local hypercover is the free abelian sheaf on
its augmentation target. -/
@[stacks 01GE "degree zero"]
theorem augmentationMap_isIso (hA : A.IsLocalHypercover J) :
    IsIso (SimplicialPresheaf.Homology.augmentationMap J A) := sorry

end SimplicialObject.Augmented.IsLocalHypercover.Homology

end CategoryTheory
