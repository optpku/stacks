module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.CycleClassPushforward

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

/- Lemma 45.14.16: Assume given data (D0), (D1), and (D2') satisfying axioms
(A1)–(A8). Then the cycle class map γ commutes with pushforward. -/
@[stacks 0FIT] #check
  ((by
    intro k _ F _ _ TateLine _ _ V _ dimension product fst snd point CH _ CHgrade _ cyclePullback
      cyclePushforward pointCycle H Picard _ _ _ T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal
      hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    exact WeilCohomology.SchemePreWeilTheory.cycleClass_pushforward_of_axiomsA1ToA8 T C hC hCgrade hCdiagonal) :
  ∀ {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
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
      (T : WeilCohomology.SchemePreWeilTheory k F TateLine V dimension product fst snd
        point CH CHgrade cyclePullback cyclePushforward pointCycle H Picard)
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
      (hA8 : T.SatisfiesAxiomA8) {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d)
      (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X),
      T.cycleClass Y (cyclePushforward f alpha) =
        T.pushforward hX hY f (T.cycleClass X alpha))

-- The same geometric comparison supplies the required codimension shift.
#check @WeilCohomology.SchemeChowComparison.RespectsGradedPushforward.mem
