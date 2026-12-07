module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.Blowup

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

universe u v w x y z

/- Lemma 45.14.15: Assume given data (D0), (D1), and (D2') satisfying axioms
(A1)–(A8). If `b : X' ⟶ X` is the blowup of a nonempty equidimensional smooth
projective scheme `X` of dimension `d` in a smooth nowhere dense center, then
cohomological pushforward along `b` sends `1` to `1`.
The diagonal-class relation is derived locally from the geometric comparison
and Cartier Chern data. -/
@[stacks 0FIS] #check
  ((by
    intro k _ F _ _ TateLine _ _ V _ dimension product fst snd point CH _ CHgrade _ cyclePullback
      cyclePushforward pointCycle H Picard _ _ _ T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal
      hpointUnit hA8
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    refine fun {X' X} {d} => ?_
    intro hne heq hs hp h_dim hX hX' b I hBlowup hSmooth h_center h_blowup
    exact WeilCohomology.SchemePreWeilTheory.pushforward_one_of_isBlowupOfSmoothCenter
      T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit hA8
      h_dim hX hX' b I h_center h_blowup) :
  ∀ {k : Type u} [Field k]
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
    (T : WeilCohomology.SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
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
    (h_blowup : T.IsBlowupOfSmoothCenter b),
    T.pushforward hX' hX b 1 = 1)
