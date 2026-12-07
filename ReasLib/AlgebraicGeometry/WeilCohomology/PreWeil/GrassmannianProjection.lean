module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
public import ReasLib.AlgebraicGeometry.Grassmannian.BaseChange

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0} {H Picard : V → Type x}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]

/-- A presentation object isomorphic to the Grassmannian `G(l, n)` over `k` is
nonempty equidimensional of dimension `l * (n - l)`. -/
theorem grassmannian_isNonemptyEquidimensional
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {l n : ℕ} {hl : 0 < l} {hln : l < n}
    (P : Grassmannian.Model.{u} l n hl hln) {G : V}
    (eG : T.scheme.obj G ≅ Over.mk (Grassmannian.toBase P (Spec (.of k)))) :
    T.IsNonemptyEquidimensional G (l * (n - l)) := sorry

/-- The cycle-class map commutes with pushforward along the projection of a
product with `G(l, n)`. The Chow comparison anchors the supplied pushforward
to geometric proper pushforward, including its grading. The geometric Cartier,
blowup and diagonal conditions identify the cycle class and trace normalization
used in Stacks, Tag 0FIQ; an abstract diagonal relation alone is insufficient. -/
theorem cycleClass_pushforward_grassmannianProjection
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (C : @WeilCohomology.SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hC : @WeilCohomology.SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @WeilCohomology.SchemeChowComparison.RespectsGradedPushforward k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    {l n : ℕ} {hl : 0 < l} {hln : l < n}
    (P : Grassmannian.Model.{u} l n hl hln) {G X : V}
    (eG : T.scheme.obj G ≅ Over.mk (Grassmannian.toBase P (Spec (.of k))))
    {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (alpha : CH (product X G)) :
    T.cycleClass X (cyclePushforward (fst X G) alpha) =
      T.pushforward
        (T.product_isNonemptyEquidimensional hX
          (T.grassmannian_isNonemptyEquidimensional P eG))
        hX (fst X G) (T.cycleClass (product X G) alpha) := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  sorry

end WeilCohomology.SchemePreWeilTheory
