module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.Algebra.Category.Grp.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.CategoryTheory.Sites.HigherDirectImage

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The geometric stalk of the pushforward of a set-valued étale sheaf along a finite
morphism is isomorphic to the product of its stalks over the same-field geometric fiber. -/
theorem finitePushforward_stalk_product [IsFinite f] (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIsomorphic
      ((GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj
        (((smallEtalePullback f).sheafPushforwardContinuous (Type u)
          Y.smallEtaleTopology X.smallEtaleTopology).obj F))
      (piObj (fun x : GeometricPoint.Fiber f ybar =>
        (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F)) := sorry

/- The following declarations expose the canonical comparison underlying the
  existential formula above.  The comparison is defined by evaluating a
  pushforward section on the pullback of an étale neighbourhood, then taking
  the canonical germ at the chosen lift. -/

noncomputable def finitePushforward_stalk_fiber
    (ybar : GeometricPoint Y)
    (x : GeometricPoint.Fiber f ybar) {U : Y.Etale}
    (α : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj U) :
    (GeometricPoint.toSmallEtalePoint x.point).fiber.obj
      ((smallEtalePullback f).obj U) := by
  refine Over.homMk (pullback.lift (f := U.hom) (g := f) α.left x.point.hom ?_) ?_
  · exact α.w.trans (GeometricPoint.Fiber.point_comp x).symm
  · change pullback.lift (f := U.hom) (g := f) α.left x.point.hom _ ≫
      pullback.snd U.hom f = x.point.hom
    exact pullback.lift_snd _ _ _

noncomputable def finitePushforward_stalk_section
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    (x : GeometricPoint.Fiber f ybar) (U : Y.Etale)
    (α : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj U) :
    ((((smallEtalePullback f).sheafPushforwardContinuous (Type u)
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).obj.obj (op U)) ⟶
      (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F := by
  change F.obj.obj (op ((smallEtalePullback f).obj U)) ⟶
    (GeometricPoint.toSmallEtalePoint x.point).presheafFiber.obj F.obj
  exact (GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber
    ((smallEtalePullback f).obj U) (finitePushforward_stalk_fiber f ybar x α) F.obj

/- This is the compatibility needed by `presheafFiberDesc`; it is a named
  proposition so that the remaining proof obligation is visible to clients. -/
theorem finitePushforward_stalk_section_naturality
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    (x : GeometricPoint.Fiber f ybar) {U V : Y.Etale} (g : U ⟶ V)
    (α : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj U) :
    (((smallEtalePullback f).sheafPushforwardContinuous (Type u)
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).obj.map g.op ≫
        finitePushforward_stalk_section f ybar F x U α =
      finitePushforward_stalk_section f ybar F x V
        ((GeometricPoint.toSmallEtalePoint ybar).fiber.map g α) := by
  sorry

/- The canonical map from the pushforward stalk to the stalk at a fixed lift. -/
noncomputable def finitePushforward_stalk_map
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    (x : GeometricPoint.Fiber f ybar) :
    (GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj
      (((smallEtalePullback f).sheafPushforwardContinuous (Type u)
        Y.smallEtaleTopology X.smallEtaleTopology).obj F) ⟶
      (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F :=
  (GeometricPoint.toSmallEtalePoint ybar).presheafFiberDesc
    (finitePushforward_stalk_section f ybar F x)
    (fun {_ _} g α ↦ finitePushforward_stalk_section_naturality f ybar F x g α)

theorem finitePushforward_stalk_map_spec
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    (x : GeometricPoint.Fiber f ybar) (U : Y.Etale)
    (α : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj U) :
    (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber U α
        (((smallEtalePullback f).sheafPushforwardContinuous (Type u)
          Y.smallEtaleTopology X.smallEtaleTopology |>.obj F).obj) ≫
        finitePushforward_stalk_map f ybar F x =
      finitePushforward_stalk_section f ybar F x U α :=
  (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc
    (finitePushforward_stalk_section f ybar F x)
    (fun {_ _} g α ↦ finitePushforward_stalk_section_naturality f ybar F x g α) U α

/- The canonical product of all component maps. -/
noncomputable def finitePushforward_stalk_product_map
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u)) :
    (GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj
      (((smallEtalePullback f).sheafPushforwardContinuous (Type u)
        Y.smallEtaleTopology X.smallEtaleTopology).obj F) ⟶
      piObj (fun x : GeometricPoint.Fiber f ybar =>
        (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) :=
  Limits.Pi.lift fun x ↦ finitePushforward_stalk_map f ybar F x

theorem finitePushforward_stalk_product_map_π
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    (x : GeometricPoint.Fiber f ybar) :
    finitePushforward_stalk_product_map f ybar F ≫ Limits.Pi.π _ x =
      finitePushforward_stalk_map f ybar F x := by
  exact Limits.Pi.lift_π _ _

/- The finite pushforward formula says precisely that this specified canonical
  product map is invertible. -/
theorem finitePushforward_stalk_product_map_isIso
    (ybar : GeometricPoint Y) (F : Sheaf X.smallEtaleTopology (Type u))
    [IsFinite f] :
    IsIso (finitePushforward_stalk_product_map f ybar F) := by
  sorry

/-- The geometric stalk of the pushforward of an abelian étale sheaf along a finite
morphism is isomorphic to the coproduct of its stalks over the same-field geometric fiber. -/
theorem finitePushforward_stalk_coprod [IsFinite f] (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIsomorphic
      ((GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj
        (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).obj F))
      (sigmaObj (fun x : GeometricPoint.Fiber f ybar =>
        (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F)) := sorry

/-- All positive higher direct images of an abelian étale sheaf along a finite
morphism of schemes are zero. -/
theorem finiteHigherDirectImage_isZero
    [IsFinite f]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (hq : 0 < q) :
    IsZero
      (higherDirectImage (smallEtalePullback f) F q :
        Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) := sorry

end AlgebraicGeometry.Scheme.Etale
