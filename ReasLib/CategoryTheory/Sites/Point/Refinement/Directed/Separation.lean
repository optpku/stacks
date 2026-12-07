module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Family.CoverLifting
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.PresheafFiber

/-!
# Separation by directed refinements

This file owns separation of raw presheaf-fiber sections and the directed
refinement existence statements that preserve separation while adding
finite-cover lifts.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r q w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}

/-- `R.Separates F s s'` means that the presheaf-fiber map induced by `R` distinguishes the
two source sections. -/
def Separates [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) (F : Cᵒᵖ ⥤ Type q)
    (s s' : R.sourcePresheafFiber.obj F) : Prop :=
  R.presheafFiberMap.app F s ≠ R.presheafFiberMap.app F s'

namespace Separates

/-- The identity directed refinement separates two raw presheaf-fiber sections
exactly when they are distinct. -/
@[simp]
theorem id_iff [LocallySmall.{q} C]
    (T : DirectedInverseSystem.{u, v, r, q} C) (F : Cᵒᵖ ⥤ Type q)
    (s s' : T.presheafFiber.obj F) :
    (DirectedRefinement.id T).Separates F s s' ↔ s ≠ s' := sorry

/-- Separation by a composite directed refinement is separation by the second
factor after applying the first presheaf-fiber map. -/
@[simp]
theorem comp_iff [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, w', q} R.target.diagram)
    (F : Cᵒᵖ ⥤ Type q) (s s' : R.sourcePresheafFiber.obj F) :
    (R.comp Q).Separates F s s' ↔
      Q.Separates F (R.presheafFiberMap.app F s)
        (R.presheafFiberMap.app F s') := sorry

/-- Lemma 7.39.1 (00YO): unequal raw sheaf-fiber sections can remain separate after a directed
refinement whose fiber map lifts a prescribed element through a finite covering family.
Only pullbacks along the arrows of this family are required. -/
@[stacks 00YO]
theorem existsCoverLift
    {J : GrothendieckTopology C} [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') {W : C} (cover : SemiRepresentableFamily.Over.{w'} W)
    [Finite cover.index] (h_cover : cover.toSieve ∈ J W)
    [∀ i : cover.index, HasPullbacksAlong (cover.obj i).hom]
    (f : (EssentiallySmallFiber.fiberMax S).obj W) :
    ∃ R : DirectedRefinement.{u, v, w, w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        NatTrans.CoverLift.{u, v, max u v w, w'} R.fiberMap cover f := sorry

/-- The chosen-cover form of Lemma 7.39.1. The local pullbacks come from
`K.HasPullbacks`, and `hK` says that its chosen covers generate `J`-covering sieves.
For a site precoverage one can take `J = K.toGrothendieck` and
`hK = K.le_toPrecoverage_toGrothendieck`. -/
theorem existsCoverLift_of_precoverage
    {J : GrothendieckTopology C} (K : Precoverage C) [K.HasPullbacks]
    (hK : K ≤ J.toPrecoverage) [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') {W : C} (cover : SemiRepresentableFamily.Over.{w'} W)
    [Finite cover.index] (h_cover : SemiRepresentableFamily.Over.IsCovering K cover)
    (f : (EssentiallySmallFiber.fiberMax S).obj W) :
    ∃ R : DirectedRefinement.{u, v, w, w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        NatTrans.CoverLift.{u, v, max u v w, w'} R.fiberMap cover f := by
  letI (i : cover.index) : HasPullbacksAlong (cover.obj i).hom := by
    intro X g
    letI : HasPullback (cover.obj i).hom g :=
      (K.hasPullbacks_of_mem g h_cover).hasPullback (Presieve.ofArrows.mk i)
    exact hasPullback_symmetry (cover.obj i).hom g
  exact existsCoverLift S h_ne cover (hK W h_cover) f

/-- Lemma 7.39.2 (00YP) for the specified covering families of a precoverage `K`.
Pullbacks are required only for arrows of these chosen covers. Every such cover is
`J`-covering by `hK`; no closure axioms on `K` are needed since the proof uses
base-change stability in `J`. Taking `J = K.toGrothendieck` recovers the site statement.

The conclusion concerns finite chosen `K`-covers, rather than all families generating
`J`-covering sieves. These are different notions when not all pullbacks exist. -/
@[stacks 00YP]
theorem existsFiniteCoverLifts_of_precoverage
    {J : GrothendieckTopology C} (K : Precoverage C) [K.HasPullbacks]
    (hK : K ≤ J.toPrecoverage) [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') :
    ∃ R : DirectedRefinement.{u, v, w, max u v w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        ∀ {W : C} (cover : SemiRepresentableFamily.Over.{w} W) [Finite cover.index]
          (_ : SemiRepresentableFamily.Over.IsCovering K cover)
          (f : (EssentiallySmallFiber.fiberMax S).obj W),
          NatTrans.CoverLift.{u, v, max u v w, w} R.fiberMap cover f := sorry

/-- The sieve-saturated form of 00YP, available when all pullbacks exist.
The chosen-cover owner is `existsFiniteCoverLifts_of_precoverage`. -/
theorem existsFiniteCoverLifts
    {J : GrothendieckTopology C} [HasPullbacks C] [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') :
    ∃ R : DirectedRefinement.{u, v, w, max u v w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        NatTrans.FiniteCoverLifts.{u, v, max u v w, w} R.fiberMap J := by
  exact existsFiniteCoverLifts_of_precoverage J.toPrecoverage le_rfl S h_ne

namespace Target

/-- A strengthened separating refinement has lifts for every target-fiber element
through every finite chosen `K`-cover. Only the covering arrows of `K` need pullbacks. -/
theorem existsFiniteCoverLifts_of_precoverage
    {J : GrothendieckTopology C} (K : Precoverage C) [K.HasPullbacks]
    (hK : K ≤ J.toPrecoverage) [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') :
    ∃ R : DirectedRefinement.{u, v, w, max u v w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        ∀ {W : C} (cover : SemiRepresentableFamily.Over.{w} W) [Finite cover.index]
          (_ : SemiRepresentableFamily.Over.IsCovering K cover) (f : R.target.fiber.obj W),
          ∃ i : cover.index, ∃ y : R.target.fiber.obj (cover.obj i).left,
            R.target.fiber.map (cover.obj i).hom y = f := sorry

/-- The sieve-saturated target-fiber form, specialized from chosen covers using
global pullbacks. -/
theorem existsFiniteCoverLifts
    {J : GrothendieckTopology C} [HasPullbacks C] [IsDirected ι (fun a b => a ≤ b)]
    (S : ιᵒᵖ ⥤ C) {F : Sheaf J (Type (max u v w))}
    {s s' : (EssentiallySmallFiber.presheafFiberMax S).obj
      ((sheafToPresheaf J (Type (max u v w))).obj F)}
    (h_ne : s ≠ s') :
    ∃ R : DirectedRefinement.{u, v, w, max u v w, max u v w} S,
      R.Separates ((sheafToPresheaf J (Type (max u v w))).obj F) s s' ∧
        Functor.FiniteCoverLifts.{u, v, max u v w, w} R.target.fiber J := by
  exact existsFiniteCoverLifts_of_precoverage J.toPrecoverage le_rfl S h_ne

end Target

end Separates

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
