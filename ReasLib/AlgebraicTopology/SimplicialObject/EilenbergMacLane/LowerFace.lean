module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Signed
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Splitting.LowerFace
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Truncation
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0199

# Lower-face normalized Moore complexes of Eilenberg--MacLane objects

The canonical `eilenbergMacLane` object is the Mathlib `Γ₀` construction. This file exposes its
source-facing lower-face degree comparison using the signed normalized Moore functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The lower-face normalized subobject of the canonical `K(B, k)` is the top subobject in its
distinguished degree.  This is the source-facing term computation; the canonical object itself is
the `Γ₀(single)` construction from `eilenbergMacLane.functor`. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face top subobject"]
theorem subobject_eq_top (B : A) (k : ℕ) :
    normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k = ⊤ := by
  cases k with
  | zero => exact normalizedMoore.lowerFace.subobject.zero _
  | succ n =>
    have hz : IsZero ((eilenbergMacLane B (n + 1)).obj (op ⦋n⦌)) := by
      apply (IsZero.iff_id_eq_zero _).2
      apply (AlgebraicTopology.DoldKan.Γ₀.splitting
        ((single A (ComplexShape.down ℕ) (n + 1)).obj B)).hom_ext'
      intro a
      exact (isZero_single_obj_X (ComplexShape.down ℕ) (n + 1) B a.1.unop.len
        (by have := SimplexCategory.len_le_of_epi a.e; change a.1.unop.len ≤ n at this
            omega)).eq_of_src _ _
    rw [normalizedMoore.lowerFace.subobject.add_one]
    apply top_unique
    apply Finset.le_inf
    intro j hj
    rw [hz.eq_of_tgt ((eilenbergMacLane B (n + 1)).δ j.castSucc) 0,
      kernelSubobject_zero]

/-- The lower-face normalized subobject of `K(B, k)` is zero in every degree different from `k`.
This is the subobject-level form of the off-degree vanishing statement and is useful before
passing to the signed chain-complex owner. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face off-degree subobject"]
theorem subobject_eq_bot (B : A) (k i : ℕ) (h : i ≠ k) :
    normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) i = ⊥ := by
  let U := eilenbergMacLane B k
  have ht (j : ℕ) (hj : j = k) : normalizedMoore.lowerFace.subobject U j = ⊤ := by
    subst j
    exact subobject_eq_top B k
  have hp : normalizedMoore.lowerFace.splitting.projection U i = 0 := by
    apply (AlgebraicTopology.DoldKan.Γ₀.splitting
      ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
    intro a
    by_cases ha : a.1.unop.len = k
    · haveI : IsIso (normalizedMoore.lowerFace.subobject U a.1.unop.len).arrow :=
        (Subobject.isIso_arrow_iff_eq_top _).2 (ht _ ha)
      have hne : Splitting.IndexSet.id (op ⦋i⦌) ≠ a := by
        intro heq
        have he := congrArg (fun b : Splitting.IndexSet (op ⦋i⦌) ↦ b.1.unop.len) heq
        exact h (he.trans ha)
      have hz : U.map a.e.op ≫ normalizedMoore.lowerFace.splitting.projection U i = 0 := by
        apply (cancel_epi (normalizedMoore.lowerFace.subobject U a.1.unop.len).arrow).mp
        rw [← Category.assoc, comp_zero]
        exact Splitting.cofan_inj_πSummand_eq_zero
          (normalizedMoore.lowerFace.splitting U) _ _ hne
      rw [Splitting.cofan_inj_eq, Category.assoc]
      change _ ≫ (U.map a.e.op ≫ normalizedMoore.lowerFace.splitting.projection U i) = _
      rw [hz, comp_zero, comp_zero]
    · exact (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len ha).eq_of_src _ _
  have hz : IsZero (normalizedMoore.lowerFace.subobject U i : A) := by
    apply (IsZero.iff_id_eq_zero _).2
    rw [← normalizedMoore.lowerFace.splitting.inclusion_comp_projection U i, hp, comp_zero]
  rw [← Subobject.mk_arrow (normalizedMoore.lowerFace.subobject U i)]
  exact Subobject.mk_eq_bot_iff_zero.mpr (hz.eq_of_src _ _)

/-- The degree-`k` lower-face normalized term of the canonical `K(B, k)` is explicitly identified
with `B`.  The map is built from the normalized subobject arrow, the truncation comparison, and
the canonical top component of the concentrated object. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face degree comparison"]
noncomputable def objIso (B : A) (k : ℕ) :
    ((AlgebraicTopology.normalizedMooreComplex.lowerFace (A := A)).obj
      (eilenbergMacLane B k)).X k ≅ B where
  hom :=
    (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k).arrow ≫
      (eilenbergMacLane.degreeIso B k).hom
  inv :=
    (eilenbergMacLane.degreeIso B k).inv ≫
      normalizedMoore.lowerFace.splitting.projection (eilenbergMacLane B k) k
  hom_inv_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact normalizedMoore.lowerFace.splitting.inclusion_comp_projection _ _
  inv_hom_id := by
    haveI : IsIso (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 (subobject_eq_top B k)
    have h : normalizedMoore.lowerFace.splitting.projection (eilenbergMacLane B k) k ≫
        (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k).arrow = 𝟙 _ := by
      apply (cancel_epi (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k).arrow).mp
      rw [← Category.assoc, normalizedMoore.lowerFace.splitting.inclusion_comp_projection]
      simp
    simp only [Category.assoc]
    rw [← Category.assoc (normalizedMoore.lowerFace.splitting.projection _ _) _, h]
    simp

/-- The forward map of the canonical lower-face Eilenberg--MacLane degree comparison. -/
@[simp, stacks 0199 "canonical Eilenberg-MacLane lower-face degree comparison map"]
theorem objIso_hom (B : A) (k : ℕ) :
    (objIso B k).hom =
      (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) k).arrow ≫
        (eilenbergMacLane.degreeIso B k).hom := rfl

/-- The inverse map of the canonical lower-face Eilenberg--MacLane degree comparison. -/
@[simp, stacks 0199 "canonical Eilenberg-MacLane lower-face degree comparison inverse"]
theorem objIso_inv (B : A) (k : ℕ) :
    (objIso B k).inv =
      (eilenbergMacLane.degreeIso B k).inv ≫
        normalizedMoore.lowerFace.splitting.projection (eilenbergMacLane B k) k := rfl

/-- The canonical lower-face degree comparison is natural in the coefficient object. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face degree naturality"]
theorem objIso.hom_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    ((eilenbergMacLane.functor k ⋙
        AlgebraicTopology.normalizedMooreComplex.lowerFace).map f).f k ≫
          (objIso D k).hom =
      (objIso B k).hom ≫ f := by
  change normalizedMoore.lowerFace.subobject.map ((eilenbergMacLane.functor k).map f) k ≫
      ((normalizedMoore.lowerFace.subobject (eilenbergMacLane D k) k).arrow ≫
        (eilenbergMacLane.degreeIso D k).hom) = _
  rw [← Category.assoc, normalizedMoore.lowerFace.subobject.map.arrow,
    Category.assoc, eilenbergMacLane.degreeIso.hom_naturality]
  rw [objIso_hom, Category.assoc]

/-- The inverse canonical lower-face degree comparison is natural in the coefficient object. -/
@[stacks 0199 "inverse canonical Eilenberg-MacLane lower-face degree naturality"]
theorem objIso.inv_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    f ≫ (objIso D k).inv =
      (objIso B k).inv ≫
        ((eilenbergMacLane.functor k ⋙
          AlgebraicTopology.normalizedMooreComplex.lowerFace).map f).f k := by
  rw [← cancel_mono (objIso D k).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [objIso.hom_naturality, Iso.inv_hom_id_assoc]

/-- The degree-`k` lower-face normalized term comparison is functorial in coefficients. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face degreewise comparison"]
noncomputable def evalIso (k : ℕ) :
    (eilenbergMacLane.functor k ⋙
      AlgebraicTopology.normalizedMooreComplex.lowerFace) ⋙
        HomologicalComplex.eval A (ComplexShape.down ℕ) k ≅ 𝟭 A :=
  NatIso.ofComponents (fun B ↦ objIso B k) (fun f ↦ objIso.hom_naturality k f)

/-- The component of the canonical lower-face degreewise comparison is `objIso`. -/
@[simp, stacks 0199 "canonical Eilenberg-MacLane lower-face comparison component"]
theorem evalIso_app (k : ℕ) (B : A) :
    (evalIso (A := A) k).app B = objIso B k := rfl

/-- Away from degree `k`, the lower-face normalized terms of the canonical Eilenberg-MacLane
functor are zero. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face off-degree vanishing"]
theorem isZero_comp_eval (k i : ℕ) (h : i ≠ k) :
    IsZero
      ((eilenbergMacLane.functor k ⋙
        AlgebraicTopology.normalizedMooreComplex.lowerFace) ⋙
        HomologicalComplex.eval A (ComplexShape.down ℕ) i) := by
  apply (Functor.isZero_iff _).2
  intro B
  change IsZero (normalizedMoore.lowerFace.subobject (eilenbergMacLane B k) i : A)
  rw [subobject_eq_bot B k i h]
  exact (isZero_zero A).of_iso Subobject.botCoeIsoZero

/-- Away from degree `k`, the lower-face normalized term of `K(B, k)` is zero. -/
@[stacks 0199 "canonical Eilenberg-MacLane lower-face object off-degree vanishing"]
theorem isZero (B : A) (k i : ℕ) (h : i ≠ k) :
    IsZero
      (((AlgebraicTopology.normalizedMooreComplex.lowerFace (A := A)).obj
        (eilenbergMacLane B k)).X i) := by
  exact (Functor.isZero_iff _).1 (isZero_comp_eval (A := A) k i h) B

end CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore.lowerFace
