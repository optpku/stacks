module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.Tactic

/-!
# Opposite model of the alternating coface complex

This module isolates the variance bridge used by the cosimplicial Dold--Kan correspondence.
It identifies the alternating coface complex with the unopposite of the alternating face complex
of the corresponding simplicial object in the opposite category.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology
open Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]


/-! Reversal is separate from passage to the opposite category. In particular its
alternating-complex comparison requires triangular, rather than linear, signs. -/
namespace reversal

set_option backward.isDefEq.respectTransparency false

/-- Reverse the simplex indices, without changing variance or degree objects. -/
def obj (U : CosimplicialObject A) : CosimplicialObject A := SimplexCategory.rev ⋙ U

/-- Reversal on cosimplicial objects and their morphisms. -/
def functor : CosimplicialObject A ⥤ CosimplicialObject A where
  obj := obj
  map f := Functor.whiskerLeft SimplexCategory.rev f

omit [Preadditive A] in
@[simp] theorem δ (U : CosimplicialObject A) {n : ℕ} (i : Fin (n + 2)) :
    (obj U).δ i = U.δ i.rev := by
  simp [obj, CosimplicialObject.δ]

omit [Preadditive A] in
@[simp] theorem σ (U : CosimplicialObject A) {n : ℕ} (i : Fin (n + 1)) :
    (obj U).σ i = U.σ i.rev := by
  simp [obj, CosimplicialObject.σ]

/-- The degreewise identities compare double reversal with the original object. -/
def twiceIso (U : CosimplicialObject A) : obj (obj U) ≅ U :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    change U.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)) ≫ 𝟙 _ =
      𝟙 _ ≫ U.map f
    simp)

omit [Preadditive A] in
@[simp] theorem twiceIso_hom_app (U : CosimplicialObject A) (n : ℕ) :
    (twiceIso U).hom.app ⦋n⦌ = 𝟙 _ := rfl

/-- The signs forced by the reversal differential equation, normalized in degree zero. -/
def sign : ℕ → ℤ
  | 0 => 1
  | n + 1 => (-1) ^ (n + 1) * sign n

@[simp] theorem sign_zero : sign 0 = 1 := rfl
@[simp] theorem sign_succ (n : ℕ) : sign (n + 1) = (-1) ^ (n + 1) * sign n := rfl

theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sign_succ]
    calc
      _ = ((-1 : ℤ) ^ (n + 1) * (-1) ^ (n + 1)) * (sign n * sign n) := by ring
      _ = 1 := by rw [← pow_two, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; simp [ih]

/-- Uniqueness makes the sign recurrence part of the API rather than an arbitrary choice. -/
theorem sign_unique (e : ℕ → ℤ) (h0 : e 0 = 1)
    (hs : ∀ n, e (n + 1) = (-1) ^ (n + 1) * e n) : e = sign := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, sign_succ, ih]

/-- The coefficient identity behind reindexing the alternating coface sum. -/
theorem reversed_coefficient (n : ℕ) (i : Fin (n + 2)) :
    (-1 : ℤ) ^ (i.rev : ℕ) = (-1) ^ (n + 1) * (-1) ^ (i : ℕ) := by
  have hv : (i.rev : ℕ) + (i : ℕ) = n + 1 := by simp [Fin.val_rev]; omega
  have hi : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul]; simp
  calc
    _ = ((-1 : ℤ) ^ (i.rev : ℕ) * (-1) ^ (i : ℕ)) * (-1) ^ (i : ℕ) := by rw [mul_assoc, hi, mul_one]
    _ = _ := by rw [← pow_add, hv]

/-- Reversing the cofaces multiplies the degree `n` differential by `(-1)^(n+1)`. -/
theorem differential (U : CosimplicialObject A) (n : ℕ) :
    AlternatingCofaceMapComplex.objD (obj U) n =
      (-1 : ℤ) ^ (n + 1) • AlternatingCofaceMapComplex.objD U n := by
  simp only [AlternatingCofaceMapComplex.objD, δ, Finset.smul_sum, smul_smul]
  apply Finset.sum_bij (fun i _ => i.rev)
  · simp
  · intro i _ j _ h
    simpa using congrArg Fin.rev h
  · intro j _
    exact ⟨j.rev, by simp, by simp⟩
  · intro i _
    rw [← reversed_coefficient n i.rev, Fin.rev_rev]

/-- The signed identities give the actual comparison of alternating complexes. -/
def map (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj (obj U) :=
  CochainComplex.ofHom (fun n => sign n • 𝟙 (U.obj ⦋n⦌)) (fun n => by
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d]
    change (sign n • 𝟙 (U.obj ⦋n⦌)) ≫ AlternatingCofaceMapComplex.objD (obj U) n =
      AlternatingCofaceMapComplex.objD U n ≫ (sign (n + 1) • 𝟙 (U.obj ⦋n + 1⦌))
    rw [differential]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Category.comp_id, smul_smul, sign_succ, mul_comm])

@[simp] theorem map_f (U : CosimplicialObject A) (n : ℕ) :
    (map U).f n = sign n • 𝟙 _ := rfl

/-- The inverse uses the same signs; no inverse is extracted from an existence theorem. -/
def iso (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ≅ (alternatingCofaceMapComplex A).obj (obj U) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := sign n • 𝟙 (U.obj ⦋n⦌)
      inv := sign n • 𝟙 (U.obj ⦋n⦌)
      hom_inv_id := by
        change (sign n • 𝟙 (U.obj ⦋n⦌)) ≫ (sign n • 𝟙 (U.obj ⦋n⦌)) = 𝟙 (U.obj ⦋n⦌)
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Category.id_comp, smul_smul, sign_sq, one_smul]
      inv_hom_id := by
        change (sign n • 𝟙 (U.obj ⦋n⦌)) ≫ (sign n • 𝟙 (U.obj ⦋n⦌)) = 𝟙 (U.obj ⦋n⦌)
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Category.id_comp, smul_smul, sign_sq, one_smul] })
    (fun i j _ => (map U).comm i j)

@[simp] theorem iso_hom_f (U : CosimplicialObject A) (n : ℕ) :
    (iso U).hom.f n = sign n • 𝟙 _ := rfl

@[simp] theorem iso_inv_f (U : CosimplicialObject A) (n : ℕ) :
    (iso U).inv.f n = sign n • 𝟙 _ := rfl

/-- Naturality of the signed reversal comparison. -/
theorem naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ (iso V).hom =
      (iso U).hom ≫ (alternatingCofaceMapComplex A).map
        (Functor.whiskerLeft SimplexCategory.rev f) := by
  ext n
  change f.app ⦋n⦌ ≫ (sign n • 𝟙 (V.obj ⦋n⦌)) =
    (sign n • 𝟙 (U.obj ⦋n⦌)) ≫ f.app ⦋n⦌
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id,
    Category.id_comp]

/-- Naturality of the explicit inverse signed comparison. -/
theorem inv_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map (Functor.whiskerLeft SimplexCategory.rev f) ≫
      (iso V).inv = (iso U).inv ≫ (alternatingCofaceMapComplex A).map f := by
  ext n
  change f.app ⦋n⦌ ≫ (sign n • 𝟙 (V.obj ⦋n⦌)) =
    (sign n • 𝟙 (U.obj ⦋n⦌)) ≫ f.app ⦋n⦌
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id,
    Category.id_comp]

/-- Two signed reversals agree with the identity after the double-reversal comparison. -/
theorem twice (U : CosimplicialObject A) :
    (iso U).hom ≫ (iso (obj U)).hom ≫
      (alternatingCofaceMapComplex A).map (twiceIso U).hom = 𝟙 _ := by
  ext n
  change (sign n • 𝟙 (U.obj ⦋n⦌)) ≫
    ((sign n • 𝟙 (U.obj ⦋n⦌)) ≫ 𝟙 (U.obj ⦋n⦌)) = 𝟙 (U.obj ⦋n⦌)
  simp only [Category.comp_id, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul, sign_sq, one_smul]

end reversal

namespace alternatingCoface
namespace opposite

set_option backward.isDefEq.respectTransparency false

/-- The alternating face complex of the opposite simplicial object, transported back to `A`. -/
@[stacks 019I "opposite-simplicial model of the alternating coface complex"]
abbrev complex :
    CosimplicialObject A ⥤ CochainComplex A ℕ :=
  ((CategoryTheory.cosimplicialSimplicialEquiv A).functor ⋙
      (AlgebraicTopology.alternatingFaceMapComplex Aᵒᵖ)).rightOp ⋙
    HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

/-- The identity degreewise maps intertwine the source-facing and opposite-simplicial
differentials. -/
@[stacks 019I "differential compatibility of the opposite-model comparison"]
theorem appIso.comm
    (U : CosimplicialObject A) (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j) :
    (Iso.refl (((alternatingCofaceMapComplex A).obj U).X i)).hom ≫
        (complex.obj U).d i j =
      ((alternatingCofaceMapComplex A).obj U).d i j ≫
        (Iso.refl (((alternatingCofaceMapComplex A).obj U).X j)).hom := by
  change i + 1 = j at hij
  subst j
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  change ((AlternatingFaceMapComplex.obj U.op).d (i + 1) i).unop =
    (AlternatingCofaceMapComplex.obj U).d i (i + 1)
  simp only [AlternatingFaceMapComplex.obj, AlternatingCofaceMapComplex.obj,
    ChainComplex.of_d, CochainComplex.of_d]
  exact (AlternatingCofaceMapComplex.d_eq_unop_d U i).symm

/-- The canonical objectwise comparison between the alternating coface complex and its
opposite-simplicial model. -/
@[stacks 019I "objectwise opposite-model comparison"]
def appIso (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ≅ complex.obj U :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
    (appIso.comm U)

/-- The forward opposite-model comparison is the identity in every degree. -/
@[simp, stacks 019I "forward component of the opposite-model comparison"]
theorem appIso.hom.f (U : CosimplicialObject A) (n : ℕ) :
    (appIso U).hom.f n = 𝟙 _ := rfl

/-- The inverse opposite-model comparison is the identity in every degree. -/
@[simp, stacks 019I "inverse component of the opposite-model comparison"]
theorem appIso.inv.f (U : CosimplicialObject A) (n : ℕ) :
    (appIso U).inv.f n = 𝟙 _ := rfl

/-- The objectwise comparisons with the opposite-simplicial model are natural. -/
@[reassoc, stacks 019I "naturality of the opposite-model comparison"]
theorem appIso.naturality
    {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫
        (appIso V).hom =
      (appIso U).hom ≫ complex.map f := by
  ext n
  change f.app ⦋n⦌ ≫ 𝟙 _ = 𝟙 _ ≫ f.app ⦋n⦌
  simp

/-- The alternating coface complex is naturally isomorphic to the transported alternating face
complex of the opposite simplicial object. -/
@[stacks 019I "opposite model of the alternating coface complex"]
def iso :
    alternatingCofaceMapComplex A ≅ complex :=
  NatIso.ofComponents appIso (fun f ↦ appIso.naturality f)

/-- The component of the opposite-model natural isomorphism is the objectwise comparison. -/
@[simp, stacks 019I "component of the opposite-model natural isomorphism"]
theorem iso.app (U : CosimplicialObject A) :
    (iso (A := A)).app U = appIso U := rfl

end opposite
end alternatingCoface

end CategoryTheory.CosimplicialObject.DoldKan
