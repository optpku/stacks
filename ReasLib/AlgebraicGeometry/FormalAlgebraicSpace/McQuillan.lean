module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.LimitSurjectivity

/-!
# McQuillan affine formal algebraic spaces

A McQuillan affine formal algebraic space admits a directed affine thickening
presentation with surjective projections from compatible families of global
sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A functor of points on schemes over `S` is a McQuillan affine formal
algebraic space when it is a formal algebraic space and some directed affine
thickening presentation has surjective inverse-limit projections on global sections. -/
@[mk_iff]
class IsMcQuillanAffine {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) : Prop extends IsFormalAlgebraicSpace X where
  /-- There is a directed affine thickening presentation whose inverse-limit
  projections on global sections are surjective. -/
  exists_surjective_limit_colimit :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
      IsDirectedAffineThickeningColimit D X ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S)

namespace IsMcQuillanAffine

/-- A McQuillan affine formal algebraic space admits a directed thickening
presentation with surjective inverse-limit projections on global sections. -/
theorem spec {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) [IsMcQuillanAffine X] :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
      IsDirectedAffineThickeningColimit D X ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S) :=
  sorry

/-- A functor of points is a McQuillan affine formal algebraic space if and
only if it is a formal algebraic space admitting a directed affine thickening
presentation with surjective inverse-limit projections on global sections. -/
theorem iff {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) :
    IsMcQuillanAffine X ↔
      IsFormalAlgebraicSpace X ∧
      ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
        IsDirectedAffineThickeningColimit D X ∧
          Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S) :=
  sorry

/-- The representable functor of an affine scheme over `S` is a McQuillan
affine formal algebraic space, via the constant directed system. -/
instance instYoneda {S : Scheme.{u}} (U : Over S) [IsAffine U.left] :
    IsMcQuillanAffine (yoneda.obj U) :=
  sorry

end IsMcQuillanAffine

end AlgebraicGeometry.FormalAlgebraicSpace
