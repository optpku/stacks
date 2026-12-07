module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-! Affine representable morphisms of algebraic spaces. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

namespace Affine

/-- For a relatively representable morphism, the canonical affine predicate is
equivalent to affinity of every represented pullback over an affine scheme. -/
theorem iff_forall_isPullback_representable
    (hf : yoneda.relativelyRepresentable f) :
    Affine f ↔
      ∀ {Z : Over S} [AlgebraicGeometry.IsAffine Z.left]
        (g : yoneda.obj Z ⟶ Y.functorOfPoints),
        AlgebraicGeometry.IsAffine (hf.pullback g).left :=
  sorry

end Affine

/-- A relatively representable morphism is affine in the presheaf sense
exactly when it is affine in the canonical algebraic-space sense. -/
theorem isAffineHom_presheaf_iff_affine
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (over (@IsAffineHom : MorphismProperty Scheme.{u})).presheaf f ↔
      Affine f :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
