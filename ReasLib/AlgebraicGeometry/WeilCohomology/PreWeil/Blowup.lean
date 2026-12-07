module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.GDelta.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemeAxiomA8
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemePushforward
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

/-- In a pre-Weil theory with geometric Chow/Chern normalization and Axiom A8,
pushforward along the blowup of a nonempty equidimensional smooth projective
scheme in a smooth nowhere dense center sends `1` to `1`. -/
theorem pushforward_one_of_isBlowupOfSmoothCenter
    {k : Type u} [Field k]
    {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @SchemeChowComparison.RespectsGradedPushforward k _ V _ T.scheme CH _ CHgrade _
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hA8 : T.SatisfiesAxiomA8)
    {X' X : V} {d : ℕ}
    [Nonempty (T.scheme.obj X).left] [EquidimensionalSpace (T.scheme.obj X).left]
    [Smooth (T.scheme.obj X).hom] [Projective (T.scheme.obj X).hom]
    (h_dim : topologicalKrullDim (T.scheme.obj X).left = (d : WithBot ℕ∞))
    (hX : T.IsNonemptyEquidimensional X d)
    (hX' : T.IsNonemptyEquidimensional X' d) (b : X' ⟶ X)
    (I : (T.scheme.obj X).left.IdealSheafData) [IsBlowup (T.scheme.map b).left I]
    [Smooth (I.subschemeι ≫ (T.scheme.obj X).hom)]
    (h_center_nowhereDense : IsNowhereDense (I.support : Set (T.scheme.obj X).left))
    (h_blowup : T.IsBlowupOfSmoothCenter b) :
    T.pushforward hX' hX b 1 = 1 := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  sorry

end WeilCohomology.SchemePreWeilTheory
