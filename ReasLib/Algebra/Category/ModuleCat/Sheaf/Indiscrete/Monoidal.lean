module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.Topology.Sheaves.Ring.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal module sheaves on indiscrete spaces

For a commutative ring sheaf on a nonempty indiscrete space, generation from the top open is
strong monoidal.  The tensorator is built explicitly from the bilinear universal properties of
module tensor products and module-sheaf tensor products. Their inverse laws, naturality, and
monoidal coherence are verified on pure tensor sections.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace TopCat.Sheaf.ringSheafOfComm

/-- The section rings of the underlying ring sheaf retain their canonical commutative ring
structure. -/
@[stacks 01BH "commutative sections of an underlying ring sheaf"]
instance commRing {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)
    (U : (Opens X)ᵒᵖ) : CommRing ((TopCat.Sheaf.ringSheafOfComm O).obj.obj U) :=
  inferInstanceAs (CommRing (O.obj.obj U))

end TopCat.Sheaf.ringSheafOfComm

namespace SheafOfModules.Indiscrete

variable {X : TopCat.{u}} [IndiscreteTopology X] [Nonempty X]
variable (O : TopCat.Sheaf CommRingCat.{u} X)

variable {G H K : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)}

/-- The components of a restriction-compatible bilinear map on an indiscrete space,
reconstructed from its component on the top open. -/
public noncomputable def bilinearMapOfTopApp
    (b : G.val.obj (op (⊤ : Opens X)) →ₗ[O.obj.obj (op ⊤)]
      H.val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)] K.val.obj (op ⊤))
    (U : (Opens X)ᵒᵖ) :
    G.val.obj U →ₗ[O.obj.obj U] H.val.obj U →ₗ[O.obj.obj U] K.val.obj U :=
  @dite
    (G.val.obj U →ₗ[O.obj.obj U] H.val.obj U →ₗ[O.obj.obj U] K.val.obj U)
    (U = op (⊤ : Opens X)) (Classical.propDecidable _)
    (fun hU ↦
      Eq.mp
        (congrArg
          (fun V : (Opens X)ᵒᵖ ↦
            G.val.obj V →ₗ[O.obj.obj V] H.val.obj V →ₗ[O.obj.obj V] K.val.obj V)
          hU).symm
        b)
    (fun _ ↦ 0)

/-- The bilinear components reconstructed from the top open commute with restrictions. -/
theorem bilinearMapOfTopApp_naturality
    (b : G.val.obj (op (⊤ : Opens X)) →ₗ[O.obj.obj (op ⊤)]
      H.val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)] K.val.obj (op ⊤))
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (x : G.val.obj U) (y : H.val.obj U) :
    K.val.map i (bilinearMapOfTopApp O b U x y) =
      bilinearMapOfTopApp O b V (G.val.map i x) (H.val.map i y) := by
  classical
  by_cases hV : V = op (⊤ : Opens X)
  · subst V
    have hU : U = op (⊤ : Opens X) :=
      congrArg op (top_le_iff.mp i.unop.le)
    subst U
    have hi : i = 𝟙 (op (⊤ : Opens X)) := Subsingleton.elim _ _
    subst i
    simp [bilinearMapOfTopApp]
  · have hVbot : V = op (⊥ : Opens X) :=
      congrArg op (V.unop.eq_bot_or_top.resolve_right (fun h ↦
        hV (congrArg op h)))
    subst V
    letI : Subsingleton (K.val.obj (op (⊥ : Opens X))) :=
      AddCommGrpCat.subsingleton_of_isZero
        (TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf
          (TopCat.Sheaf.ringSheafOfComm O)).obj K)).isZero
    have hK : ∀ x y : K.val.obj (op (⊥ : Opens X)), x = y := by
      exact AddCommGrpCat.subsingleton_of_isZero
        (TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf
          (TopCat.Sheaf.ringSheafOfComm O)).obj K)).isZero |>.allEq
    exact hK _ _

/-- A restriction-compatible bilinear map on an indiscrete space, reconstructed from its
component on the top open. -/
@[stacks 01BH "bilinear maps reconstructed from the top open"]
public noncomputable def bilinearMapOfTop
    (b : G.val.obj (op (⊤ : Opens X)) →ₗ[O.obj.obj (op ⊤)]
      H.val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)] K.val.obj (op ⊤)) :
    SheafOfModules.RingedSite.SectionBilinearMap
      (J := Opens.grothendieckTopology X) O G H K where
  app := bilinearMapOfTopApp O b
  naturality := bilinearMapOfTopApp_naturality O b

/-- Reconstructing an indiscrete bilinear map recovers its prescribed top-open component. -/
@[simp]
theorem bilinearMapOfTop_app_top
    (b : G.val.obj (op (⊤ : Opens X)) →ₗ[O.obj.obj (op ⊤)]
      H.val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)] K.val.obj (op ⊤)) :
    (bilinearMapOfTop O b).app (op (⊤ : Opens X)) = b := by
  simp [bilinearMapOfTop, bilinearMapOfTopApp]

/-- The top-open bilinear map from two generated module sheaves to the generated sheaf of their
module tensor product. -/
noncomputable def tensorBilinearTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M).val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)]
      ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤) →ₗ[O.obj.obj (op ⊤)]
        ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N)).val.obj
          (op ⊤) :=
  ((TensorProduct.mk _ M N).compl₁₂
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).hom.hom
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).hom.hom).compr₂
    (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv.hom

/-- The canonical restriction-compatible bilinear map defining the tensorator of generation from
the top open. -/
noncomputable def tensorBilinear
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    SheafOfModules.RingedSite.SectionBilinearMap
      (J := Opens.grothendieckTopology X) O
      ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
      ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N)
      ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N)) :=
  bilinearMapOfTop O (tensorBilinearTop O M N)

/-- The forward tensorator for generation of module sheaves from the top open. -/
noncomputable def tensorHom
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N ⟶
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N) :=
  (tensorBilinear O M N).hom

/-- The pure-tensor function on top-open modules, valued in the top sections of the tensor product
of their generated sheaves. -/
noncomputable def tensorLiftPureTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) (y : N) :
    (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤)) :=
  SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)

set_option maxHeartbeats 1000000 in
/-- The top-open pure-tensor map is additive in its right argument. -/
theorem tensorLiftPureTop_add_right
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) (y y' : N) :
    tensorLiftPureTop O M N x (y + y') =
      tensorLiftPureTop O M N x y + tensorLiftPureTop O M N x y'  := by
  unfold tensorLiftPureTop
  change SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv (y + y')) =
      SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y) +
      SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y')
  rw [map_add]
  exact SheafOfModules.RingedSite.tensorSection_add_right (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y')

set_option maxHeartbeats 1000000 in
/-- The top-open pure-tensor map is linear in its right argument. -/
theorem tensorLiftPureTop_smul_right
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) (r : (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤)) (y : N) :
    tensorLiftPureTop O M N x (r • y) = r • tensorLiftPureTop O M N x y  := by
  unfold tensorLiftPureTop
  change SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv (r • y)) =
      r • SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)
  rw [map_smul]
  change _ = (RingHom.id ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤))) r • _
  exact SheafOfModules.RingedSite.tensorSection_smul_right
    (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
    (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
    r ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)

/-- Right-linear top-open pure tensoring for the inverse tensorator. -/
noncomputable def tensorLiftRightTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) :
    N →ₗ[(TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤)]
      (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤)) where
  toFun := tensorLiftPureTop O M N x
  map_add' := tensorLiftPureTop_add_right O M N x
  map_smul' := tensorLiftPureTop_smul_right O M N x

set_option maxHeartbeats 5000000 in
/-- Right-linear top-open pure tensoring is additive in its left argument. -/
theorem tensorLiftRightTop_add
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x x' : M) :
    tensorLiftRightTop O M N (x + x') =
      tensorLiftRightTop O M N x + tensorLiftRightTop O M N x'  := by
  ext y
  change tensorLiftPureTop O M N (x + x') y = _
  unfold tensorLiftPureTop
  change SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv (x + x'))
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y) =
      SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y) +
      SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x')
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)
  rw [map_add]
  exact LinearMap.congr_fun
    (SheafOfModules.RingedSite.tensorSectionRight_add (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x'))
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)

set_option maxHeartbeats 5000000 in
/-- Right-linear top-open pure tensoring is linear in its left argument. -/
theorem tensorLiftRightTop_smul
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (r : (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤)) (x : M) :
    tensorLiftRightTop O M N (r • x) = r • tensorLiftRightTop O M N x  := by
  ext y
  change tensorLiftPureTop O M N (r • x) y = _
  unfold tensorLiftPureTop
  change SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M) (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv (r • x))
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y) =
      r • SheafOfModules.RingedSite.tensorSection (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
        (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)
  rw [map_smul]
  exact LinearMap.congr_fun
    (SheafOfModules.RingedSite.tensorSectionRight_smul
      (F := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
      (G := (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) O (op ⊤) r
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x))
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y)

/-- The bilinear top-open pure-tensor map defining the inverse tensorator. -/
@[stacks 01BH "bilinear top-open map for the inverse tensorator"]
noncomputable def tensorLiftBilinearTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    M →ₗ[(TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤)]
      N →ₗ[(TopCat.Sheaf.ringSheafOfComm O).obj.obj (op ⊤)]
        (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤)) where
  toFun := tensorLiftRightTop O M N
  map_add' := tensorLiftRightTop_add O M N
  map_smul' := tensorLiftRightTop_smul O M N

/-- The tensor lift from the tensor product of two top-open modules to the top value of the
tensor product of their generated sheaves. -/
noncomputable def tensorLiftTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    M ⊗ N ⟶
      (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤)) :=
  ModuleCat.ofHom (TensorProduct.lift (tensorLiftBilinearTop O M N))

/-- The inverse tensorator for generation of module sheaves from the top open. -/
noncomputable def tensorInv
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N) ⟶
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N :=
  homOfTop _ _
    ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).hom ≫
      tensorLiftTop O M N)

/-- Evaluation of the tensor lift on a pure tensor. -/
@[simp]
theorem tensorLiftTop_tmul
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) (y : N) :
    tensorLiftTop O M N (x ⊗ₜ y) = tensorLiftPureTop O M N x y := rfl

/-- Evaluation of the inverse tensorator at the top open. -/
@[simp]
theorem tensorInv_app_top
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (tensorInv O M N).val.app (op ⊤) =
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).hom ≫
        tensorLiftTop O M N := by
  exact homOfTop_app_top _ _ _

/-- The inverse tensorator sends pure tensors to pure tensor sections. -/
@[simp]
theorem tensorInv_app_top_tmul
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : M) (y : N) :
    (tensorInv O M N).val.app (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y)) =
        tensorLiftPureTop O M N x y := by
  rw [tensorInv_app_top]
  change ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv ≫
    (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).hom ≫
    tensorLiftTop O M N) (x ⊗ₜ y) = _
  simp

/-- The forward tensorator evaluates on pure tensor sections at the top open. -/
@[simp]
theorem tensorHom_app_top_tensorSection
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (x : ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M).val.obj (op ⊤))
    (y : ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.obj (op ⊤)) :
    (tensorHom O M N).val.app (op ⊤)
      (SheafOfModules.RingedSite.tensorSection O (op ⊤) x y) =
        (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv
          ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).hom x ⊗ₜ
            (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).hom y) := by
  change ((tensorBilinear O M N).hom.val.app (op ⊤)).hom _ = _
  rw [SheafOfModules.RingedSite.SectionBilinearMap.hom_tensorSection.{u, u, u}]
  simp [tensorBilinear, tensorBilinearTop]
  rfl

/-- The forward and inverse tensorators compose to the identity on the tensor product sheaf. -/
theorem tensorHom_tensorInv
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    tensorHom O M N ≫ tensorInv O M N =
      𝟙 ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N) := by
  apply SheafOfModules.RingedSite.SectionBilinearMap.tensorHom_ext.{u, u, u} (O := O)
  intro U x y
  by_cases hU : U = op (⊤ : Opens X)
  · subst U
    change (tensorInv O M N).val.app (op ⊤)
      ((tensorHom O M N).val.app (op ⊤)
        (SheafOfModules.RingedSite.tensorSection O (op ⊤) x y)) = _
    rw [tensorHom_app_top_tensorSection, tensorInv_app_top_tmul]
    unfold tensorLiftPureTop
    congr 1
    · exact congrArg (fun f ↦ f x)
        (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).hom_inv_id
    · exact congrArg (fun f ↦ f y)
        (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).hom_inv_id
  · have hUbot : U = op (⊥ : Opens X) :=
      congrArg op (U.unop.eq_bot_or_top.resolve_right (fun h ↦ hU (congrArg op h)))
    subst U
    exact (AddCommGrpCat.subsingleton_of_isZero
      (TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf
        (TopCat.Sheaf.ringSheafOfComm O)).obj
          ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
            (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N))).isZero).allEq _ _

/-- The inverse and forward tensorators compose to the identity on the generated tensor sheaf. -/
theorem tensorInv_tensorHom
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    tensorInv O M N ≫ tensorHom O M N =
      𝟙 ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N)) := by
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv).mp
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change (tensorHom O M N).val.app (op ⊤)
    ((tensorInv O M N).val.app (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y))) = _
  rw [tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw [tensorHom_app_top_tensorSection]
  have hx : (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).hom
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x) = x :=
    congrArg (fun f ↦ f x)
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv_hom_id
  have hy : (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).hom
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv y) = y :=
    congrArg (fun f ↦ f y)
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv_hom_id
  rw [hx, hy]
  rfl

/-- Generation from the top open canonically preserves tensor products. -/
@[stacks 01BH "tensor products on an indiscrete space"]
noncomputable def tensorIso
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ⊗
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N ≅
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj (M ⊗ N) where
  hom := tensorHom O M N
  inv := tensorInv O M N
  hom_inv_id := tensorHom_tensorInv O M N
  inv_hom_id := tensorInv_tensorHom O M N

/-- Generation from the top open canonically preserves the tensor unit. -/
@[stacks 01BH "tensor unit on an indiscrete space"]
noncomputable def unitTensorIso :
    𝟙_ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ≅
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj
        (𝟙_ (ModuleCat.{u}
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))) :=
  (SheafOfModules.RingedSite.unitIsoTensorUnit
      (J := Opens.grothendieckTopology X) (𝒪 := O)).symm ≪≫
    isoOfTop _ _
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O)
        (𝟙_ (ModuleCat.{u}
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))))).symm

/-- Maps of generated sheaves computed through the top-value identification. -/
@[simp]
theorem ofTopFunctor_map_top_inv_apply
    {M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))}
    (f : M ⟶ N) (x : M) :
    ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map f).val.app (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x) =
        (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).inv (f x) := by
  change ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv ≫
    (ofTopHom f).val.app (op ⊤)) x = _
  rw [ofTopHom, homOfTop_app_top]
  simp
  rfl

/-- Naturality of the inverse tensorator in its left argument. -/
theorem tensorIso_inv_natural_left
    {M M' : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))}
    (f : M ⟶ M')
    (N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (tensorIso O M N).inv ≫
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map f ▷
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N =
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (f ▷ N) ≫
        (tensorIso O M' N).inv := by
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv).mp
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map f ▷
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N).val.app (op ⊤))
      ((tensorInv O M N).val.app (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y))) =
    (tensorInv O M' N).val.app (op ⊤)
      (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (f ▷ N)).val.app (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y)))
  rw [tensorInv_app_top_tmul, ofTopFunctor_map_top_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw (config := { transparency := .default })
    [← tensorHom_id, SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}]
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
    LinearMap.id_apply, ofTopFunctor_map_top_inv_apply]

/-- Naturality of the inverse tensorator in its right argument. -/
theorem tensorIso_inv_natural_right
    {N N' : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))}
    (M : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))))
    (f : N ⟶ N') :
    (tensorIso O M N).inv ≫
        (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map f =
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (M ◁ f) ≫
        (tensorIso O M N').inv := by
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv).mp
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map f).val.app (op ⊤))
      ((tensorInv O M N).val.app (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y))) =
    (tensorInv O M N').val.app (op ⊤)
      (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (M ◁ f)).val.app (op ⊤)
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv (x ⊗ₜ y)))
  rw [tensorInv_app_top_tmul, ofTopFunctor_map_top_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw (config := { transparency := .default })
    [← id_tensorHom, SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}]
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
    LinearMap.id_apply, ofTopFunctor_map_top_inv_apply]

omit [IndiscreteTopology X] [Nonempty X] in
/-- Right whiskering acts on the left factor of a pure top-open tensor section. -/
theorem tensorSection_whiskerRight_top
    {F F' : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)}
    (f : F ⟶ F') (G : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))
    (x : F.val.obj (op (⊤ : Opens X))) (y : G.val.obj (op ⊤)) :
    (f ▷ G).val.app (op ⊤) (SheafOfModules.RingedSite.tensorSection O (op ⊤) x y) =
      SheafOfModules.RingedSite.tensorSection O (op ⊤) (f.val.app (op ⊤) x) y := by
  rw [← tensorHom_id]
  exact SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}
    O f (𝟙 G) (op ⊤) x y

omit [IndiscreteTopology X] [Nonempty X] in
/-- Left whiskering acts on the right factor of a pure top-open tensor section. -/
theorem tensorSection_whiskerLeft_top
    (F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))
    {G G' : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)} (g : G ⟶ G')
    (x : F.val.obj (op (⊤ : Opens X))) (y : G.val.obj (op ⊤)) :
    (F ◁ g).val.app (op ⊤) (SheafOfModules.RingedSite.tensorSection O (op ⊤) x y) =
      SheafOfModules.RingedSite.tensorSection O (op ⊤) x (g.val.app (op ⊤) y) := by
  rw [← id_tensorHom]
  exact SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}
    O (𝟙 F) g (op ⊤) x y

set_option maxHeartbeats 1000000 in
/-- Associativity coherence of the inverse tensorator. -/
theorem tensorIso_inv_associativity
    (M N P : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (tensorIso O (M ⊗ N) P).inv ≫
        (tensorIso O M N).inv ▷
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj P ≫
        (α_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
          ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N)
          ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj P)).hom =
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (α_ M N P).hom ≫
        (tensorIso O M (N ⊗ P)).inv ≫
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁
            (tensorIso O N P).inv := by
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) ((M ⊗ N) ⊗ P)).inv).mp
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  change (α_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)
    ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj N)
    ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj P)).hom.val.app (op ⊤)
      (((tensorInv O M N ▷ (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj P).val.app
        (op ⊤)) ((tensorInv O (M ⊗ N) P).val.app (op ⊤)
          ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) ((M ⊗ N) ⊗ P)).inv
            ((x ⊗ₜ y) ⊗ₜ z)))) =
    (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁ tensorInv O N P).val.app
      (op ⊤)) ((tensorInv O M (N ⊗ P)).val.app (op ⊤)
        (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (α_ M N P).hom).val.app (op ⊤)
          ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) ((M ⊗ N) ⊗ P)).inv
            ((x ⊗ₜ y) ⊗ₜ z))))
  rw [tensorInv_app_top_tmul, ofTopFunctor_map_top_inv_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply, tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw [tensorSection_whiskerRight_top, tensorSection_whiskerLeft_top]
  simp only [tensorInv_app_top_tmul, tensorLiftPureTop]
  exact SheafOfModules.RingedSite.tensorSection_assoc.{u, u, u} O (op ⊤) _ _ _

/-- The inverse unit comparison preserves the normalized top-open scalar. -/
@[simp]
theorem unitTensorIso_inv_app_top
    (r : (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))) :
    (unitTensorIso O).inv.val.app (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (𝟙_ _)).inv r) =
        (SheafOfModules.RingedSite.unitIsoTensorUnit
          (J := Opens.grothendieckTopology X) (𝒪 := O)).hom.val.app (op ⊤) r := by
  simp only [unitTensorIso, Iso.trans_inv, Iso.symm_inv,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, isoOfTop_inv_app_top]
  change (SheafOfModules.RingedSite.unitIsoTensorUnit
    (J := Opens.grothendieckTopology X) (𝒪 := O)).hom.val.app (op ⊤)
      ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (𝟙_ _)).hom
        ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (𝟙_ _)).inv r)) = _
  exact congrArg
    ((SheafOfModules.RingedSite.unitIsoTensorUnit
      (J := Opens.grothendieckTopology X) (𝒪 := O)).hom.val.app (op ⊤))
    (congrArg (fun f ↦ f r)
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (𝟙_ _)).inv_hom_id)

omit [IndiscreteTopology X] [Nonempty X] in
/-- Left tensor-unit normalization on top-open pure tensor sections. -/
theorem tensorSection_leftUnitor_top
    (F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))
    (r : O.obj.obj (op (⊤ : Opens X))) (x : F.val.obj (op ⊤)) :
    (λ_ F).hom.val.app (op ⊤)
      (SheafOfModules.RingedSite.tensorSection O (op ⊤)
        ((SheafOfModules.RingedSite.unitIsoTensorUnit
          (J := Opens.grothendieckTopology X) (𝒪 := O)).hom.val.app (op ⊤) r) x) =
      r • x := by
  rw [← braiding_rightUnitor]
  change (ρ_ F).hom.val.app (op ⊤)
    ((β_ (𝟙_ _) F).hom.val.app (op ⊤)
      (SheafOfModules.RingedSite.tensorSection O (op ⊤) _ x)) = _
  exact (congrArg ((ρ_ F).hom.val.app (op ⊤))
    (SheafOfModules.RingedSite.tensorSection_braiding.{u, u, u} O (op ⊤) _ x)).trans
      (SheafOfModules.RingedSite.tensorSection_rightUnitor.{u, u, u} O (op ⊤) x r)

/-- Left-unit coherence of the inverse tensorator. -/
theorem tensorIso_inv_left_unitality
    (M : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (λ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).inv =
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (λ_ M).inv ≫
        (tensorIso O (𝟙_ _) M).inv ≫
          (unitTensorIso O).inv ▷
            (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M := by
  apply (cancel_mono (λ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).hom).mp
  rw [Iso.inv_hom_id]
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv).mp
  ext x
  change (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x =
    (λ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).hom.val.app (op ⊤)
      (((unitTensorIso O).inv ▷ (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M).val.app (op ⊤)
        ((tensorInv O (𝟙_ _) M).val.app (op ⊤)
          (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (λ_ M).inv).val.app (op ⊤)
            ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x))))
  rw [ofTopFunctor_map_top_inv_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw (config := { transparency := .default })
    [← tensorHom_id, SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}]
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
    LinearMap.id_apply, unitTensorIso_inv_app_top]
  rw (config := { transparency := .default })
    [tensorSection_leftUnitor_top, one_smul]

/-- Right-unit coherence of the inverse tensorator. -/
theorem tensorIso_inv_right_unitality
    (M : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    (ρ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).inv =
      (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (ρ_ M).inv ≫
        (tensorIso O M (𝟙_ _)).inv ≫
          (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁
            (unitTensorIso O).inv := by
  apply (cancel_mono (ρ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).hom).mp
  rw [Iso.inv_hom_id]
  apply hom_ext_top
  apply (cancel_epi (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv).mp
  ext x
  change (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x =
    (ρ_ ((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M)).hom.val.app (op ⊤)
      (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).obj M ◁ (unitTensorIso O).inv).val.app (op ⊤)
        ((tensorInv O M (𝟙_ _)).val.app (op ⊤)
          (((ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).map (ρ_ M).inv).val.app (op ⊤)
            ((topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).inv x))))
  rw [ofTopFunctor_map_top_inv_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    tensorInv_app_top_tmul]
  unfold tensorLiftPureTop
  rw (config := { transparency := .default })
    [← id_tensorHom, SheafOfModules.RingedSite.tensorSection_naturality.{u, u, u}]
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
    LinearMap.id_apply, unitTensorIso_inv_app_top]
  rw (config := { transparency := .default })
    [SheafOfModules.RingedSite.tensorSection_rightUnitor.{u, u, u}, one_smul]

/-- The concrete strong-monoidal core for generation of module sheaves from the top open. -/
@[stacks 01BH "strong monoidal core of top-open generation"]
noncomputable def ofTopFunctorCoreMonoidal :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).CoreMonoidal :=
  Functor.CoreMonoidal.mk' (unitTensorIso O) (tensorIso O)
    (tensorIso_inv_natural_left O) (tensorIso_inv_natural_right O)
    (tensorIso_inv_associativity O) (tensorIso_inv_left_unitality O)
    (tensorIso_inv_right_unitality O)

/-- Generation of module sheaves from the top open of a nonempty indiscrete space is canonically
strong monoidal. -/
@[stacks 01BH "monoidal generation from the top open", implicit_reducible]
noncomputable instance ofTopFunctorMonoidal :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).Monoidal :=
  (ofTopFunctorCoreMonoidal O).toMonoidal

end SheafOfModules.Indiscrete
