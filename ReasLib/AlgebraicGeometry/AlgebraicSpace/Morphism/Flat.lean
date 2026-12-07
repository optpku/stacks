module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Flat morphisms of algebraic spaces

Flatness of a morphism of algebraic spaces is tested on étale scheme squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is flat when every
commutative square with étale vertical arrows from schemes has flat top arrow. -/
class Flat {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- Every étale scheme square over `f` has flat top arrow. -/
  of_etale {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
      (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
      (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
      (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
      (w : a ≫ f = yoneda.map h ≫ b) :
    AlgebraicGeometry.Flat h.left

/-- A morphism of algebraic spaces is flat exactly when every étale scheme
square over it has flat top arrow. -/
theorem flat_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Flat f ↔
      ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
        (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
        (over (@AlgebraicGeometry.Etale)).presheaf a →
          (over (@AlgebraicGeometry.Etale)).presheaf b →
            a ≫ f = yoneda.map h ≫ b → AlgebraicGeometry.Flat h.left := by
  constructor
  · intro hf
    exact hf.of_etale
  · intro hf
    exact ⟨hf⟩

namespace Flat

/-- An étale scheme square over a flat morphism of algebraic spaces has flat
top arrow. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Flat f]
    {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = yoneda.map h ≫ b) : AlgebraicGeometry.Flat h.left :=
  Flat.of_etale a b h ha hb w

/-- The specified map on global sections of affine étale charts is flat. -/
theorem appTop {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Flat f]
    {U V : Over S} [IsAffine U.left] [IsAffine V.left]
    (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = yoneda.map h ≫ b) : h.left.appTop.hom.Flat := by
  letI := Flat.spec f a b h ha hb w
  exact h.left.flat_appTop

/-- Module flatness uses the algebra structure from the specified chart ring map,
not an independently inferred algebra structure. -/
theorem moduleFlat_appTop {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Flat f]
    {U V : Over S} [IsAffine U.left] [IsAffine V.left]
    (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = yoneda.map h ≫ b) :
    letI := h.left.appTop.hom.toAlgebra
    Module.Flat Γ(V.left, ⊤) Γ(U.left, ⊤) :=
  Flat.appTop f a b h ha hb w

/-- The identity morphism of an algebraic space is flat. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Flat (𝟙 X) := sorry

end Flat

end AlgebraicGeometry.AlgebraicSpace
