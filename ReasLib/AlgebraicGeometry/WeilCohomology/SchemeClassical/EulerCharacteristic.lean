module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.Degree
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.Diagonal
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
noncomputable section

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

/-- The represented smooth structure supplies the finite-type instance used
in the relative dimension functions below; no extra assumption is introduced. -/
local instance representedSmoothEuler (X : V) : Smooth (T.scheme.obj X).hom := T.smooth X

/-- The alternating cohomological dimension sum over all integer degrees equals the
degree of the diagonal self-intersection (Stacks, Tag 0FHS).

The sum is a `finsum`: the diagonal's finite Künneth expansion and Poincaré
duality imply finite support. Axioms (A)–(C) do not imply vanishing outside
`[0, 2 * d]` (see Stacks, Tag 0FHZ). The exponent `i.natAbs` gives the
sign of an integer degree, including negative degrees. -/
theorem eulerChar_eq_diagonalDegree
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (diagonal : X ⟶ product X X)
    (diagonal_fst : diagonal ≫ fst X X = 𝟙 X)
    (diagonal_snd : diagonal ≫ snd X X = 𝟙 X)
    (diagonalCycle : CHgrade (product X X) (d : ℤ))
    (diagonalCycle_eq : (diagonalCycle : CH (product X X)) =
      cyclePushforward diagonal (1 : CHgrade X 0))
    (diagonalSelfIntersection : CHgrade (product X X) ((d + d : ℕ) : ℤ))
    (diagonalSelfIntersection_eq_square :
      (diagonalSelfIntersection : CH (product X X)) = diagonalCycle * diagonalCycle)
    (chowTopEquivProduct : CHgrade (product X X) ((d + d : ℕ) : ℤ) ≃+
      @ChowGroup (T.scheme.obj (product X X)).left
        (@LocallyOfFiniteType.isLocallyNoetherian _ _ (T.scheme.obj (product X X)).hom
          (T.projective (product X X)).isProper.toLocallyOfFiniteType inferInstance)
        ((T.scheme.obj (product X X)).hom.relativeDimensionFunction
          (fun _ : Spec (CommRingCat.of k) ↦ 0))
        (@Scheme.Hom.instIsDimensionFunctionRelativeDimensionFunction _ _
          (T.scheme.obj (product X X)).hom inferInstance
          (T.projective (product X X)).isProper.toLocallyOfFiniteType
          (fun _ : Spec (CommRingCat.of k) ↦ 0) inferInstance) 0)
    (chowTopEquivProduct_closedPointClass :
      ∀ p : closedPoints (T.scheme.obj (product X X)).left,
        Algebra.IsSeparable k ((T.scheme.obj (product X X)).left.residueField p) →
          chowTopEquivProduct
              (T.closedPointClass (T.product_isNonemptyEquidimensional hX hX) p) =
            @AlgebraicGeometry.chowClass (T.scheme.obj (product X X)).left
              (@LocallyOfFiniteType.isLocallyNoetherian _ _ (T.scheme.obj (product X X)).hom
                (T.projective (product X X)).isProper.toLocallyOfFiniteType inferInstance)
              ((T.scheme.obj (product X X)).hom.relativeDimensionFunction
                (fun _ : Spec (CommRingCat.of k) ↦ 0))
              (@Scheme.Hom.instIsDimensionFunctionRelativeDimensionFunction _ _
                (T.scheme.obj (product X X)).hom inferInstance
                (T.projective (product X X)).isProper.toLocallyOfFiniteType
                (fun _ : Spec (CommRingCat.of k) ↦ 0) inferInstance) 0
              (CycleGroup.point
                ((T.scheme.obj (product X X)).hom.relativeDimensionFunction
                  (fun _ : Spec (CommRingCat.of k) ↦ 0)) 0 p
                (@SchemeOverField.closedPoint_relativeDimensionFunction_eq_zero k _
                  (T.scheme.obj (product X X))
                  (T.projective (product X X)).isProper.toLocallyOfFiniteType p))) :
    (∑ᶠ i : ℤ, (-1 : ℤ) ^ i.natAbs *
      (Module.finrank F (Hgrade X i) : ℤ)) =
      @ChowGroup.degree k _ (T.scheme.obj (product X X))
        (T.projective (product X X)).isProper (chowTopEquivProduct diagonalSelfIntersection) := sorry

/-- The degree of the diagonal self-intersection equals the degree of the top tangent Chern cap.
Both degrees use the theory's geometric Chow comparison, which respects cap product and
proper pushforward. The supplied self-intersection identity is the intersection-theoretic
input: the normal bundle of the diagonal is the tangent bundle (Stacks, Tag `0FHS`). -/
theorem diagonalDegree_eq_topChernDegree
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (diagonal : X ⟶ product X X)
    (diagonal_fst : diagonal ≫ fst X X = 𝟙 X)
    (diagonal_snd : diagonal ≫ snd X X = 𝟙 X)
    (diagonalCycle : CHgrade (product X X) (d : ℤ))
    (diagonalCycle_eq : (diagonalCycle : CH (product X X)) = cyclePushforward diagonal (1 : CHgrade X 0))
    (diagonalSelfIntersection : CHgrade (product X X) ((d + d : ℕ) : ℤ))
    (diagonalSelfIntersection_eq_square : (diagonalSelfIntersection : CH (product X X)) = diagonalCycle * diagonalCycle)
    (tangentTopChernCap : CHgrade X (d : ℤ))
    (diagonalSelfIntersection_eq_pushforward_topChern :
      (diagonalSelfIntersection : CH (product X X)) = cyclePushforward diagonal tangentTopChernCap)
    : @ChowGroup.degree k _ (T.scheme.obj (product X X)) (T.projective (product X X)).isProper
        (T.chowTopEquiv (T.product_isNonemptyEquidimensional hX hX) diagonalSelfIntersection) =
      @ChowGroup.degree k _ (T.scheme.obj X) (T.projective X).isProper
        (T.chowTopEquiv hX tangentTopChernCap) := sorry

end WeilCohomology.SchemeClassicalTheory
