module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan.Reconstruction

/-!
# McQuillan affine formal algebraic spaces, functor of points

The auxiliary McQuillan predicate and its directed affine thickening
characterization are retained for the functor-of-points facade. The canonical
chosen-site predicate is faithfully compared to it by the ULift transport
criterion checked below; the section condition is specialized via `Over.forget`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace
open AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

universe u

#check (AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine :
    ∀ {S : Scheme.{u}}, ((Over S)ᵒᵖ ⥤ Type u) → Prop)

#check (AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine.spec :
    ∀ {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) [IsMcQuillanAffine X],
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
      IsDirectedAffineThickeningColimit D X ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S))

#check (AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine.iff :
    ∀ {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u),
    IsMcQuillanAffine X ↔
      IsFormalAlgebraicSpace X ∧
      ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
        IsDirectedAffineThickeningColimit D X ∧
          Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S))

#check (AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine.instYoneda :
    ∀ {S : Scheme.{u}} (U : Over S) [IsAffine U.left],
      IsMcQuillanAffine (yoneda.obj U))


/- The canonical chosen-site owner and the auxiliary functor presentation are
faithfully transported by the comparison theorem. -/
#check (AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison.isMcQuillan_fullUlift_iff :
    ∀ {S : Scheme.{u}} (F : Sheaf (Scheme.fppfTopology.over S) (Type u)),
      AlgebraicGeometry.IsMcQuillan (𝒮 := AlgebraicGeometry.ChosenBigFppfSite.full.{u})
          ((AlgebraicGeometry.ChosenBigFppfSite.fullUliftSheafFunctor S).obj F) ↔
        AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine F.obj)

example {S : Scheme.{u}} (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsMcQuillan (𝒮 := AlgebraicGeometry.ChosenBigFppfSite.full.{u})
        ((AlgebraicGeometry.ChosenBigFppfSite.fullUliftSheafFunctor S).obj F) ↔
      AlgebraicGeometry.FormalAlgebraicSpace.IsMcQuillanAffine F.obj :=
  AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison.isMcQuillan_fullUlift_iff F
