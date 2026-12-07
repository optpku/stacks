module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.SndFiber.Basic

/-!
# Inverse costructured-arrow comparison for a second pseudo-pullback fibre

This leaf constructs the inverse functor from a fixed second fibre to costructured arrows. The
recovered structure map is the stored pseudo-pullback comparison followed by the target transport
induced by the second-projection endpoint equality.
-/

@[expose] public section

universe uC vC uX vX uY vY

namespace CategoryTheory

open BasedCategory
open BasedFunctor
open Functor
open Functor.Fiber
open CategoryTheory.Limits
open Functor.IsHomLift

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]
variable {pX : X ⥤ C} {pY : Y ⥤ C}

namespace BasedCategory.PseudoPullback
namespace SndFiber

variable {U : C}
variable (F : BasedCategory.ofFunctor pX ⥤ᵇ BasedCategory.ofFunctor pY)
variable (G : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ BasedCategory.ofFunctor pY)

section FromFiberImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The common base of an object in the fixed second fibre is `f.left`. -/
private theorem fromFiberBaseEq
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    PseudoPullback.baseObj Q.1 = f.left := by
  exact (PseudoPullback.fiberObj Q.1).snd.2.symm.trans (congrArg Over.left Q.2)

/-- The first component of a second-fibre object, transported to the standard fibre of `pX`. -/
private def fromFiberLeft
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    pX.Fiber f.left :=
  ⟨PseudoPullback.fstObj Q.1,
    (PseudoPullback.fiberObj Q.1).fst.2.trans
      (fromFiberBaseEq F G f Q)⟩

/-- The ambient structure arrow recovered from a second-fibre object.

Its non-Prop payload is the stored comparison followed by target transport along `Q.2`; target
transport is deliberately on the right, matching the costructured-arrow orientation. -/
private def fromFiberHomVal
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    ((F.fiberFunctor f.left).obj (fromFiberLeft F G f Q)).1 ⟶
      ((G.fiberFunctor f.left).obj (Fiber.mk rfl)).1 :=
  PseudoPullback.comparison Q.1 ≫
    eqToHom (congrArg G.toFunctor.obj Q.2)

/-- The recovered structure arrow is vertical over `f.left`. -/
private theorem fromFiberHomValIsHomLift
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    pY.IsHomLift (𝟙 f.left) (fromFiberHomVal F G f Q) := by
  change pY.IsHomLift (𝟙 f.left)
    (PseudoPullback.comparison Q.1 ≫ eqToHom (congrArg G.toFunctor.obj Q.2))
  haveI : pY.IsHomLift (𝟙 f.left) (PseudoPullback.comparison Q.1) := by
    rw [← fromFiberBaseEq F G f Q]
    exact PseudoPullback.comparison.isHomLift Q.1
  infer_instance

/-- The structure arrow recovered in the standard fibre of `pY`. -/
private def fromFiberHom
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    (F.fiberFunctor f.left).obj (fromFiberLeft F G f Q) ⟶
      (G.fiberFunctor f.left).obj (Fiber.mk rfl) :=
  ⟨fromFiberHomVal F G f Q, fromFiberHomValIsHomLift F G f Q⟩

/-- The costructured arrow recovered from an object in the fixed second fibre. -/
private def fromFiberObj
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    costructuredArrow F G f :=
  CostructuredArrow.mk (fromFiberHom F G f Q)

/-- The ambient arrow underlying the left component of a recovered map. -/
private def fromFiberLeftMapVal
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    (fromFiberLeft F G f Q).1 ⟶ (fromFiberLeft F G f R).1 :=
  PseudoPullback.fstMap α.1

/-- The recovered left-component map is vertical over `f.left`. -/
private theorem fromFiberLeftMapValIsHomLift
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    pX.IsHomLift (𝟙 f.left) (fromFiberLeftMapVal F G f α) := by
  change pX.IsHomLift (𝟙 f.left) (PseudoPullback.fstMap α.1)
  have hbase : PseudoPullback.baseMap α.1 =
      eqToHom (fromFiberBaseEq F G f Q) ≫ 𝟙 f.left ≫
        eqToHom (fromFiberBaseEq F G f R).symm :=
    (conj_eqToHom_iff_heq _ _ (fromFiberBaseEq F G f Q)
      (fromFiberBaseEq F G f R)).2 (fiberMap.base F G f α)
  letI : pX.IsHomLift (PseudoPullback.baseMap α.1) (PseudoPullback.fstMap α.1) :=
    PseudoPullback.fstMap.isHomLift α.1
  have hxQ : pX.obj (PseudoPullback.fstObj Q.1) = PseudoPullback.baseObj Q.1 :=
    (PseudoPullback.fiberObj Q.1).fst.2
  have hxR : pX.obj (PseudoPullback.fstObj R.1) = PseudoPullback.baseObj R.1 :=
    (PseudoPullback.fiberObj R.1).fst.2
  apply IsHomLift.of_fac' pX _ _ (hxQ.trans (fromFiberBaseEq F G f Q))
    (hxR.trans (fromFiberBaseEq F G f R))
  calc
    _ = eqToHom hxQ ≫ PseudoPullback.baseMap α.1 ≫ eqToHom hxR.symm :=
      IsHomLift.fac' pX (PseudoPullback.baseMap α.1) (PseudoPullback.fstMap α.1)
    _ = eqToHom hxQ ≫
        (eqToHom (fromFiberBaseEq F G f Q) ≫ 𝟙 f.left ≫
          eqToHom (fromFiberBaseEq F G f R).symm) ≫ eqToHom hxR.symm :=
      congrArg (fun k ↦ eqToHom hxQ ≫ k ≫ eqToHom hxR.symm) hbase
    _ = _ := by simp only [Category.assoc, Category.id_comp, eqToHom_trans]

/-- The first pseudo-pullback component packaged as a map in the standard fibre of `pX`. -/
private def fromFiberLeftMap
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    fromFiberLeft F G f Q ⟶ fromFiberLeft F G f R :=
  ⟨fromFiberLeftMapVal F G f α,
    fromFiberLeftMapValIsHomLift F G f α⟩

/-- The recovered left map satisfies the costructured-arrow triangle. -/
private theorem fromFiberMapComm
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    (F.fiberFunctor f.left).map (fromFiberLeftMap F G f α) ≫
        fromFiberHom F G f R =
      fromFiberHom F G f Q := by
  apply Functor.Fiber.hom_ext
  change F.toFunctor.map (PseudoPullback.fstMap α.1) ≫
      (PseudoPullback.comparison R.1 ≫ eqToHom (congrArg G.toFunctor.obj R.2)) =
    PseudoPullback.comparison Q.1 ≫ eqToHom (congrArg G.toFunctor.obj Q.2)
  letI : (PseudoPullback.snd F G).toFunctor.IsHomLift (𝟙 f) α.1 := α.2
  have hs : PseudoPullback.sndMap α.1 =
      eqToHom Q.2 ≫ 𝟙 f ≫ eqToHom R.2.symm :=
    IsHomLift.fac' (PseudoPullback.snd F G).toFunctor (𝟙 f) α.1
  have htransport : G.toFunctor.map (PseudoPullback.sndMap α.1) ≫
      eqToHom (congrArg G.toFunctor.obj R.2) =
        eqToHom (congrArg G.toFunctor.obj Q.2) := by
    calc
      _ = G.toFunctor.map (eqToHom Q.2 ≫ 𝟙 f ≫ eqToHom R.2.symm) ≫
          eqToHom (congrArg G.toFunctor.obj R.2) :=
        congrArg (fun k ↦ G.toFunctor.map k ≫
          eqToHom (congrArg G.toFunctor.obj R.2)) hs
      _ = _ := by
        simp only [Functor.map_comp, eqToHom_map, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
        erw [G.toFunctor.map_id f, Category.comp_id]
  calc
    _ = (F.toFunctor.map (PseudoPullback.fstMap α.1) ≫
        PseudoPullback.comparison R.1) ≫ eqToHom (congrArg G.toFunctor.obj R.2) :=
      (Category.assoc _ _ _).symm
    _ = (PseudoPullback.comparison Q.1 ≫
        G.toFunctor.map (PseudoPullback.sndMap α.1)) ≫
          eqToHom (congrArg G.toFunctor.obj R.2) :=
      congrArg (fun k ↦ k ≫ eqToHom (congrArg G.toFunctor.obj R.2))
        (PseudoPullback.comm α.1).w
    _ = PseudoPullback.comparison Q.1 ≫
        (G.toFunctor.map (PseudoPullback.sndMap α.1) ≫
          eqToHom (congrArg G.toFunctor.obj R.2)) := Category.assoc _ _ _
    _ = _ := congrArg (PseudoPullback.comparison Q.1 ≫ ·) htransport

/-- The costructured-arrow morphism recovered from a fixed-second-fibre morphism. -/
private def fromFiberMap
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    fromFiberObj F G f Q ⟶ fromFiberObj F G f R :=
  CostructuredArrow.homMk (fromFiberLeftMap F G f α)
    (fromFiberMapComm F G f α)

/-- The recovered costructured-arrow map preserves identities. -/
private theorem fromFiberMapId
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    fromFiberMap F G f (𝟙 Q) = 𝟙 (fromFiberObj F G f Q) := by
  apply CostructuredArrow.hom_ext
  apply Functor.Fiber.hom_ext
  change PseudoPullback.fstMap (𝟙 Q.1) = 𝟙 (PseudoPullback.fstObj Q.1)
  rfl

/-- The recovered costructured-arrow map preserves composition. -/
private theorem fromFiberMapComp
    (f : Over U)
    {Q R S : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) (β : R ⟶ S) :
    fromFiberMap F G f (α ≫ β) =
      fromFiberMap F G f α ≫ fromFiberMap F G f β := by
  apply CostructuredArrow.hom_ext
  apply Functor.Fiber.hom_ext
  change PseudoPullback.fstMap (α.1 ≫ β.1) =
    PseudoPullback.fstMap α.1 ≫ PseudoPullback.fstMap β.1
  rfl

end Implementation

/-- Forget the redundant fixed second component and retain the first component with the
comparison-to-`G(f)` map as a costructured arrow. -/
@[stacks 02Y5 "(1) formal dual inverse costructured-arrow comparison"]
def comparisonInverse
    (f : Over U) :
    ((PseudoPullback.snd F G).toFunctor).Fiber f ⥤
      costructuredArrow F G f where
  obj := Implementation.fromFiberObj F G f
  map := Implementation.fromFiberMap F G f
  map_id := Implementation.fromFiberMapId F G f
  map_comp := Implementation.fromFiberMapComp F G f

end FromFiberImplementation

/-- The recovered costructured arrow retains the first total-category object. -/
@[simp] theorem comparisonInverse.obj.left
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    ((comparisonInverse F G f).obj Q).left.1 =
      PseudoPullback.fstObj Q.1 := by rfl

/-- The recovered structure map is comparison followed by target endpoint transport. -/
@[simp] theorem comparisonInverse.obj.comparisonHom
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    ((comparisonInverse F G f).obj Q).hom.1 =
      PseudoPullback.comparison Q.1 ≫
        eqToHom (congrArg G.toFunctor.obj Q.2) := by rfl

/-- The recovered comparison has the inverse already stored by the pseudo-pullback,
with the opposite endpoint transport supplied by the outer-fibre equality. -/
def comparisonInverse.obj.homInv
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    (G.fiberFunctor f.left).obj (Fiber.mk rfl) ⟶
      ((F.fiberFunctor f.left).obj ((comparisonInverse F G f).obj Q).left) :=
  ⟨eqToHom (congrArg G.toFunctor.obj Q.2.symm) ≫
      (PseudoPullback.comparisonIsoApp Q.1).inv, by
    change pY.IsHomLift (𝟙 f.left)
      (eqToHom (congrArg G.toFunctor.obj Q.2.symm) ≫
        (PseudoPullback.comparisonIsoApp Q.1).inv)
    haveI : pY.IsHomLift (𝟙 f.left) (PseudoPullback.comparisonIsoApp Q.1).inv := by
      rw [← fiberObj.base F G f Q]
      exact PseudoPullback.comparisonIsoApp.inv.isHomLift Q.1
    exact IsHomLift.comp_eqToHom_lift pY (𝟙 f.left)
      (PseudoPullback.comparisonIsoApp Q.1).inv
      (congrArg G.toFunctor.obj Q.2.symm)⟩

/-- The inverse comparison uses exactly the stored inverse and endpoint transport. -/
@[simp] theorem comparisonInverse.obj.homInv_val
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    (comparisonInverse.obj.homInv F G f Q).1 =
      eqToHom (congrArg G.toFunctor.obj Q.2.symm) ≫
      (PseudoPullback.comparisonIsoApp Q.1).inv := rfl

/-- The structure map recovered from a fixed second fibre is canonically invertible. -/
@[stacks 02Y5 "formal dual recovered comparison isomorphism instance"]
instance comparisonInverse.obj.hom.isIso
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    IsIso ((comparisonInverse F G f).obj Q).hom :=
  ⟨⟨comparisonInverse.obj.homInv F G f Q, by
      apply Functor.Fiber.hom_ext
      exact (PseudoPullback.comparisonIsoApp Q.1 ≪≫
        eqToIso (congrArg G.toFunctor.obj Q.2)).hom_inv_id, by
      apply Functor.Fiber.hom_ext
      exact (PseudoPullback.comparisonIsoApp Q.1 ≪≫
        eqToIso (congrArg G.toFunctor.obj Q.2)).inv_hom_id⟩⟩

/-- After forgetting the standard fibre, the recovered isomorphism is the pseudo-pullback
comparison followed by target transport induced by the second-projection equality. -/
@[simp, stacks 02Y5 "formal dual inverse comparison object isomorphism"]
theorem comparisonInverse.obj.homIso
    (f : Over U)
    (Q : ((PseudoPullback.snd F G).toFunctor).Fiber f) :
    (Fiber.fiberInclusion : pY.Fiber f.left ⥤ Y).mapIso
        (@asIso _ _ _ _ ((comparisonInverse F G f).obj Q).hom
          (comparisonInverse.obj.hom.isIso F G f Q)) =
      PseudoPullback.comparisonIsoApp Q.1 ≪≫
        G.toFunctor.mapIso (eqToIso Q.2) := by
  apply Iso.ext
  change ((comparisonInverse F G f).obj Q).hom.1 =
    PseudoPullback.comparison Q.1 ≫ G.toFunctor.map (eqToHom Q.2)
  rw [comparisonInverse.obj.comparisonHom]
  rw [← eqToHom_map]

/-- The left component of a recovered costructured-arrow morphism is the first
pseudo-pullback component map. -/
@[simp] theorem comparisonInverse.map.left
    (f : Over U)
    {Q R : ((PseudoPullback.snd F G).toFunctor).Fiber f}
    (α : Q ⟶ R) :
    ((comparisonInverse F G f).map α).left.1 =
      PseudoPullback.fstMap α.1 := by rfl

end SndFiber
end BasedCategory.PseudoPullback

end CategoryTheory
