module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.CategoryTheory.Adjunction.Whiskering
import StacksCheckRecall

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Presheaf TopCat TopCat.Presheaf TopologicalSpace

noncomputable section

universe u

namespace TopCat.Presheaf

/- The site-generic inverse-image functor is the reusable mathlib owner, including for modules over
possibly noncommutative ring presheaves. -/
recall PresheafOfModules.pullback

variable {X Y : TopCat.{u}}
variable (f : X ⟶ Y) (𝒪 : Y.Presheaf CommRingCat.{u})

/- Lemma 6.24.2: under the Stacks convention that rings are commutative with `1`, inverse image
along `f : X ⟶ Y` sends presheaves of `𝒪`-modules functorially to presheaves of
`f_p 𝒪`-modules. -/
@[stacks 008T "inverse image of presheaves of modules along a continuous map"]
#check
  (PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪) :
    PresheafOfModules (ringPresheafOfComm 𝒪) ⥤
      PresheafOfModules (ringPresheafOfComm ((pullback CommRingCat f).obj 𝒪)))

/-- The canonical comparison from the additive inverse image to the underlying presheaf of
the module inverse image. It is the additive mate of the underlying module adjunction unit;
in particular, its construction uses neither a chosen inverse nor an unproved isomorphism. -/
noncomputable def modulePullbackToPresheafComparison :
    PresheafOfModules.toPresheaf (ringPresheafOfComm 𝒪) ⋙ pullback AddCommGrpCat.{u} f ⟶
      PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪) ⋙
        PresheafOfModules.toPresheaf
          (ringPresheafOfComm ((pullback CommRingCat f).obj 𝒪)) :=
  (((pullbackPushforwardAdjunction AddCommGrpCat.{u} f).whiskerRight
      (PresheafOfModules (ringPresheafOfComm 𝒪))).homEquiv _ _).symm
    (Functor.whiskerRight
      (PresheafOfModules.pullbackPushforwardAdjunction
        (commRingPresheafPullbackUnit f 𝒪)).unit
      (PresheafOfModules.toPresheaf (ringPresheafOfComm 𝒪)))

/-- The comparison is normalized by the two adjunction units. -/
theorem modulePullbackToPresheafComparison_unit
    (𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪)) :
    (pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv 𝒢.presheaf _
      ((modulePullbackToPresheafComparison f 𝒪).app 𝒢) =
      (PresheafOfModules.toPresheaf _).map
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (commRingPresheafPullbackUnit f 𝒪)).unit.app 𝒢) := by
  change (pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _
    (((pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _).symm _) = _
  exact Equiv.apply_symm_apply _ _

/-- The comparison identifies the module inverse image with the concrete additive inverse
image, naturally in the module presheaf. No inverse is extracted from this proof obligation. -/
@[stacks 008T "comparison with the underlying inverse-image presheaf"]
theorem modulePullbackToPresheafComparison_isIso :
    IsIso (modulePullbackToPresheafComparison f 𝒪) := by
  sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On sections from any open neighbourhood `V` of `f(U)`, the comparison carries the
original scalar action to the action of the corresponding ring section. These are precisely
the generators of the directed colimits in 008F, so this specifies the action in 008T. -/
@[stacks 008T "scalar action on the directed-colimit generators"]
theorem modulePullbackToPresheafComparison_smul
    (𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪))
    (U : Opens X) (V : Opens Y) (i : U ⟶ (Opens.map f).obj V)
    (r : 𝒪.obj (Opposite.op V)) (m : 𝒢.obj (Opposite.op V)) :
    let ι𝒢 := ((pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app 𝒢.presheaf).app
      (Opposite.op V) ≫ ((pullback AddCommGrpCat.{u} f).obj 𝒢.presheaf).map i.op
    let ι𝒪 := ((pullbackPushforwardAdjunction CommRingCat f).unit.app 𝒪).app
      (Opposite.op V) ≫ ((pullback CommRingCat f).obj 𝒪).map i.op
    let c := ((modulePullbackToPresheafComparison f 𝒪).app 𝒢).app (Opposite.op U)
    c (ι𝒢 (r • m)) = @SMul.smul
      ((ringPresheafOfComm ((pullback CommRingCat f).obj 𝒪)).obj (Opposite.op U))
      (((PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪)).obj 𝒢).obj
        (Opposite.op U)) inferInstance (ι𝒪 r) (c (ι𝒢 m)) := by
  dsimp only
  let M := (PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪)).obj 𝒢
  let η := (PresheafOfModules.pullbackPushforwardAdjunction
    (commRingPresheafPullbackUnit f 𝒪)).unit.app 𝒢
  have hu := modulePullbackToPresheafComparison_unit f 𝒪 𝒢
  rw [Adjunction.homEquiv_unit] at hu
  have hv := NatTrans.congr_app hu (Opposite.op V)
  have hi :
      (((pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app 𝒢.presheaf).app
          (Opposite.op V) ≫ ((pullback AddCommGrpCat.{u} f).obj 𝒢.presheaf).map i.op) ≫
        ((modulePullbackToPresheafComparison f 𝒪).app 𝒢).app (Opposite.op U) =
      ((PresheafOfModules.toPresheaf _).map η).app (Opposite.op V) ≫
        M.presheaf.map i.op := by
    rw [Category.assoc, NatTrans.naturality, ← Category.assoc]
    exact congrArg (fun k => k ≫ M.presheaf.map i.op) hv
  have hx (x : 𝒢.obj (Opposite.op V)) :
      ((modulePullbackToPresheafComparison f 𝒪).app 𝒢).app (Opposite.op U)
        ((((pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app 𝒢.presheaf).app
            (Opposite.op V) ≫ ((pullback AddCommGrpCat.{u} f).obj 𝒢.presheaf).map i.op) x) =
      M.map i.op (η.app (Opposite.op V) x) :=
    ConcreteCategory.congr_hom hi x
  rw [hx, hx]
  change M.map i.op ((η.app (Opposite.op V)).hom (r • m)) = _
  rw [(η.app (Opposite.op V)).hom.map_smul]
  exact M.map_smul i.op _ _

end TopCat.Presheaf
