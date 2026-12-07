module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.Logic.Small.Basic

/-!
# Small support of an existing coproduct

A small family of additive functors to small abelian groups which jointly detects zero
objects bounds the nonzero support of any *given* coproduct. No coproduct existence or
preservation assumption is needed. Removing zero summands and shrinking the support keeps
the original vertex, so closure under small coproducts implies closure under all existing
coproducts, even when the indexing universe is independent of the coefficient universe.
-/

@[expose] public section

noncomputable section

universe k t u v

namespace CategoryTheory.Preadditive.LargeCoproducts

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type t} {X : I → C} {c : Cofan X}

/-- The projection to a summand, constructed from the supplied universal property. -/
def projection (hc : IsColimit c) (i : I) : c.pt ⟶ X i := by
  classical
  exact Cofan.IsColimit.desc hc
    (fun j ↦ if h : j = i then eqToHom (congrArg X h) else 0)

@[simp]
theorem inj_projection_self (hc : IsColimit c) (i : I) :
    c.inj i ≫ projection hc i = 𝟙 (X i) := by
  classical
  simp [projection]

@[simp]
theorem inj_projection_of_ne (hc : IsColimit c) {i j : I} (h : j ≠ i) :
    c.inj j ≫ projection hc i = 0 := by
  classical
  simp [projection, h]

/-- The original vertex and injections restricted to the nonzero summands. -/
def supportCofan (c : Cofan X) : Cofan (fun i : {i // ¬ IsZero (X i)} ↦ X i.1) :=
  Cofan.mk c.pt (fun i ↦ c.inj i.1)

/-- Removing zero summands preserves the supplied coproduct, including empty support. -/
def supportIsColimit (hc : IsColimit c) : IsColimit (supportCofan c) := by
  classical
  let extend (s : Cofan (fun i : {i // ¬ IsZero (X i)} ↦ X i.1)) : Cofan X :=
    { pt := s.pt
      ι := Discrete.natTrans
        (fun i ↦ if h : IsZero (X i.as) then 0 else s.inj ⟨i.as, h⟩) }
  refine Cofan.IsColimit.mk _ (fun s ↦ hc.desc (extend s)) ?_ ?_
  · intro s i
    change c.inj i.1 ≫ hc.desc (extend s) = s.inj i
    have h := Cofan.IsColimit.inj_desc (extend s) hc i.1
    change c.inj i.1 ≫ hc.desc (extend s) =
      (if h : IsZero (X i.1) then 0 else s.inj ⟨i.1, h⟩) at h
    simpa only [dif_neg i.2] using h
  · intro s m hm
    change c.pt ⟶ s.pt at m
    change ∀ j, c.inj j.1 ≫ m = s.inj j at hm
    change m = hc.desc (extend s)
    apply Cofan.IsColimit.hom_ext hc
    intro i
    calc
      c.inj i ≫ m = (extend s).inj i := by
        by_cases h : IsZero (X i)
        · exact h.eq_of_src _ _
        · change c.inj i ≫ m = (if h : IsZero (X i) then 0 else s.inj ⟨i, h⟩)
          simpa only [dif_neg h] using hm ⟨i, h⟩
      _ = c.inj i ≫ hc.desc (extend s) :=
        (Cofan.IsColimit.inj_desc (extend s) hc i).symm

/-- A small additive detecting family forces the support of an existing coproduct to be
small. The embedding sends a summand to the set of images of its nonzero elements in all
detectors. Projections distinguish these sets. In particular no choice of witnesses, nor
preservation of the coproduct by a detector, is required. -/
theorem small_support {A : Type k} (F : A → C ⥤ AddCommGrpCat.{k})
    [∀ a, (F a).Additive]
    (detect : ∀ Y : C, (∀ a, IsZero ((F a).obj Y)) → IsZero Y)
    (hc : IsColimit c) : Small.{k} {i // ¬ IsZero (X i)} := by
  classical
  let S := {i // ¬ IsZero (X i)}
  let images (i : S) : Set (Σ a, (F a).obj c.pt) :=
    {y | ∃ x : (F y.1).obj (X i.1), x ≠ 0 ∧ (F y.1).map (c.inj i.1) x = y.2}
  refine small_of_injective (f := images) ?_
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have witness : ∃ a, ∃ x : (F a).obj (X i.1), x ≠ 0 := by
    by_contra h
    apply i.2
    apply detect
    intro a
    have hz : ∀ x : (F a).obj (X i.1), x = 0 := by
      intro x
      by_contra hx
      exact h ⟨a, x, hx⟩
    letI : Subsingleton ((F a).obj (X i.1)) :=
      ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton _
  obtain ⟨a, x, hx⟩ := witness
  have mem : (⟨a, (F a).map (c.inj i.1) x⟩ : Σ a, (F a).obj c.pt) ∈ images i :=
    ⟨x, hx, rfl⟩
  rw [hij] at mem
  obtain ⟨z, _, hz⟩ := mem
  have he := congrArg (fun y ↦ (F a).map (projection hc i.1) y) hz
  have hi : (F a).map (projection hc i.1) ((F a).map (c.inj i.1) x) = x := by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, inj_projection_self,
      Functor.map_id, AddCommGrpCat.id_apply]
  have hj : (F a).map (projection hc i.1) ((F a).map (c.inj j.1) z) = 0 := by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp,
      inj_projection_of_ne hc (Ne.symm hne), Functor.map_zero]
    rfl
  exact hx (hi.symm.trans (he.symm.trans hj))

/-- Shrink a certified small support, retaining exactly the original vertex. The `Small`
certificate can be supplied by `small_support`. -/
def smallSupportCofan [Small.{k} {i // ¬ IsZero (X i)}] (c : Cofan X) :
    Cofan (fun j : Shrink.{k} {i // ¬ IsZero (X i)} ↦
      X ((equivShrink {i // ¬ IsZero (X i)}).symm j).1) :=
  Cofan.mk c.pt (fun j ↦ c.inj ((equivShrink {i // ¬ IsZero (X i)}).symm j).1)

/-- The shrunk support is a coproduct at the same vertex, also when it is empty. -/
def smallSupportIsColimit [Small.{k} {i // ¬ IsZero (X i)}] (hc : IsColimit c) :
    IsColimit (smallSupportCofan.{k} c) :=
  (Cofan.isColimitEquivOfEquiv (equivShrink {i // ¬ IsZero (X i)}).symm
    (supportCofan c)) (supportIsColimit hc)

/-- Closure at the coefficient universe implies closure for a specified existing coproduct.
No invariance under isomorphisms is needed: the reduced cofan has the very same vertex. -/
theorem prop_of_isColimit {A : Type k} (F : A → C ⥤ AddCommGrpCat.{k})
    [∀ a, (F a).Additive]
    (detect : ∀ Y : C, (∀ a, IsZero ((F a).obj Y)) → IsZero Y)
    (P : ObjectProperty C)
    (closed : ∀ J : Type k, P.IsClosedUnderColimitsOfShape (Discrete J))
    (hc : IsColimit c) (hX : ∀ i, P (X i)) : P c.pt := by
  letI := small_support F detect hc
  letI := closed (Shrink.{k} {i // ¬ IsZero (X i)})
  change P (smallSupportCofan.{k} c).pt
  exact P.prop_of_isColimit (c := smallSupportCofan.{k} c)
    (smallSupportIsColimit.{k} hc) (fun j ↦ hX _)

/-- The reusable object-property interface for arbitrary independent index universes.
It is a theorem, rather than a global instance; it asserts closure of existing colimits
and does not assert existence of large coproducts. -/
theorem isClosedUnderColimitsOfShape {A : Type k} (F : A → C ⥤ AddCommGrpCat.{k})
    [∀ a, (F a).Additive]
    (detect : ∀ Y : C, (∀ a, IsZero ((F a).obj Y)) → IsZero Y)
    (P : ObjectProperty C)
    (closed : ∀ J : Type k, P.IsClosedUnderColimitsOfShape (Discrete J)) (I : Type t) :
    P.IsClosedUnderColimitsOfShape (Discrete I) where
  colimitsOfShape_le := by
    rintro Y ⟨s⟩
    let c : Cofan (fun i : I ↦ s.diag.obj ⟨i⟩) := Cofan.mk Y (fun i ↦ s.ι.app ⟨i⟩)
    let extend (d : Cofan (fun i : I ↦ s.diag.obj ⟨i⟩)) : Cocone s.diag :=
      { pt := d.pt, ι := Discrete.natTrans (fun i ↦ d.inj i.as) }
    have hc : IsColimit c := by
      refine Cofan.IsColimit.mk c (fun d ↦ s.isColimit.desc (extend d)) ?_ ?_
      · intro d i
        exact s.isColimit.fac (extend d) ⟨i⟩
      · intro d m hm
        apply s.isColimit.hom_ext
        rintro ⟨i⟩
        rw [s.isColimit.fac]
        exact hm i
    exact prop_of_isColimit F detect P closed hc (fun i ↦ s.prop_diag_obj ⟨i⟩)

end CategoryTheory.Preadditive.LargeCoproducts
