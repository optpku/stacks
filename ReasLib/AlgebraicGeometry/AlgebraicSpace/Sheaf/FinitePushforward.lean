module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.Lift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.FMapHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-!
# Stalks of finite pushforwards on algebraic spaces

The geometric stalk of a finite pushforward is the product of the stalks over the
same-field geometric fiber.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The finite-pushforward stalk formula identifies the canonical comparison: on every
commuting square of pointed étale neighborhoods, its component is restriction of a
pushforward section followed by the germ at the source point.  These computation rules
specify the isomorphism uniquely, rather than merely asserting that its endpoints are
isomorphic.  This is a proposition; no isomorphism data is selected from it. -/
theorem finite_pushforward_stalk_product_canonical
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsFinite f]
    (ybar : GeometricPoint Y) (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    ∃! e : GeometricPoint.stalk ybar ((sheafPushforwardType f).obj F).obj ≅
        ((x : CategoryTheory.Over.mk ybar.hom ⟶ CategoryTheory.Over.mk f) →
          GeometricPoint.stalk (GeometricPoint.ofHom ybar x.left) F.obj),
      ∀ (x : CategoryTheory.Over.mk ybar.hom ⟶ CategoryTheory.Over.mk f)
        (N : GeometricPoint.SmallEtaleNeighborhood ybar)
        (M : GeometricPoint.SmallEtaleNeighborhood (GeometricPoint.ofHom ybar x.left))
        (g : M.toSite.left ⟶ N.toSite.left)
        (w : M.toSite.hom ≫ f = ofOverMap g ≫ N.toSite.hom)
        (_hg : M.overHom ≫ g = N.overHom)
        (σ : ((sheafPushforwardType f).obj F).obj.obj (Opposite.op N.toSite)),
        e.hom (GeometricPoint.toStalk N σ) x =
          GeometricPoint.toStalk M
            (FMap.ofPushforwardHom_app (𝟙 ((sheafPushforwardType f).obj F))
              (EtaleSquare.ofSchemeMap M.toSite N.toSite g w) σ) := by
  sorry

/-- The geometric stalk of the pushforward of a set-valued small étale sheaf along a finite
morphism of algebraic spaces is isomorphic to the product of its stalks over the same-field
geometric fiber. -/
theorem finite_pushforward_stalk_product
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsFinite f]
    (ybar : GeometricPoint Y) (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    IsIsomorphic
      (GeometricPoint.stalk ybar ((sheafPushforwardType f).obj F).obj)
      ((x : CategoryTheory.Over.mk ybar.hom ⟶ CategoryTheory.Over.mk f) →
        GeometricPoint.stalk (GeometricPoint.ofHom ybar x.left) F.obj) :=
  let ⟨e, _, _⟩ := finite_pushforward_stalk_product_canonical f ybar F
  ⟨e⟩

end AlgebraicGeometry.AlgebraicSpace
