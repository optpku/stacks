module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map

/-!
# Cartesian base change of geometric lifts

A cartesian square identifies lifts of a geometric point with lifts of its
image, preserving the source field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint.Fiber

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)

private theorem lift_ext {U S : Scheme.{u}} {j : U ⟶ S} {s : GeometricPoint S}
    {x y : Fiber j s} (h : x.lift = y.lift) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- A cartesian square identifies same-field geometric lifts over the two bases. -/
def baseChangeEquiv (ybar' : GeometricPoint Y') :
    Fiber f' ybar' ≃ Fiber f (ybar'.map g) where
  toFun x' := ⟨x'.lift ≫ g', by
    change (x'.lift ≫ g') ≫ f = ybar'.hom ≫ g
    rw [Category.assoc, h_cart.w, ← Category.assoc, x'.fac]⟩
  invFun x :=
    ⟨h_cart.lift x.lift ybar'.hom (by exact x.fac),
      h_cart.lift_snd _ _ _⟩
  left_inv x' := by
    apply lift_ext
    apply h_cart.hom_ext
    · exact h_cart.lift_fst _ _ _
    · exact (h_cart.lift_snd _ _ _).trans x'.fac.symm
  right_inv x := by
    apply lift_ext
    exact h_cart.lift_fst _ _ _

/-- The forward map on geometric lifts is postcomposition with the top arrow. -/
theorem baseChangeEquiv_apply (ybar' : GeometricPoint Y')
    (x' : Fiber f' ybar') :
    (baseChangeEquiv f g f' g' h_cart ybar' x').lift = x'.lift ≫ g' :=
  rfl

/-- The inverse map on geometric lifts is the cartesian lift of the two morphisms. -/
theorem baseChangeEquiv_symm_apply (ybar' : GeometricPoint Y')
    (x : Fiber f (ybar'.map g)) :
    ((baseChangeEquiv f g f' g' h_cart ybar').symm x).lift =
      h_cart.lift x.lift ybar'.hom
        (x.fac.trans (GeometricPoint.map_hom ybar' g)) :=
  rfl

/-- Postcomposing a cartesian geometric lift recovers the original geometric point. -/
theorem baseChangeEquiv_symm_point (ybar' : GeometricPoint Y')
    (x : Fiber f (ybar'.map g)) :
    (((baseChangeEquiv f g f' g' h_cart ybar').symm x).point).map g' =
      x.point := by
  letI : IsAlgClosed ybar'.K := ybar'.isAlgClosed
  change GeometricPoint.of ybar'.K
    (h_cart.lift x.lift ybar'.hom _ ≫ g') = GeometricPoint.of ybar'.K x.lift
  congr 1
  exact h_cart.lift_fst _ _ _

end AlgebraicGeometry.Scheme.GeometricPoint.Fiber

end

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)

/-- The specified cartesian square identifies the scheme-theoretic geometric
fibres over exactly the same algebraically closed field. -/
noncomputable def geometricFiberBaseChangeIso (ybar' : GeometricPoint Y') :
    geometricFiber f' ybar' ≅ geometricFiber f (ybar'.map g) :=
  ((geometricFiber_isPullback f' ybar').paste_horiz h_cart).flip.isoPullback

/-- The comparison preserves the projection to the source field. -/
@[reassoc (attr := simp)]
theorem geometricFiberBaseChangeIso_hom_toPoint (ybar' : GeometricPoint Y') :
    (geometricFiberBaseChangeIso f g f' g' h_cart ybar').hom ≫
        geometricFiberToPoint f (ybar'.map g) = geometricFiberToPoint f' ybar' :=
  IsPullback.isoPullback_hom_fst _

/-- Its projection to `X` is the projection to `X'` followed by `g'`. -/
@[reassoc (attr := simp)]
theorem geometricFiberBaseChangeIso_hom_toX (ybar' : GeometricPoint Y') :
    (geometricFiberBaseChangeIso f g f' g' h_cart ybar').hom ≫
        geometricFiberToX f (ybar'.map g) = geometricFiberToX f' ybar' ≫ g' :=
  IsPullback.isoPullback_hom_snd _

end AlgebraicGeometry.Scheme.Hom
