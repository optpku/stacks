module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall

open CategoryTheory

universe u v w x y z

/- Remark 45.14.6: axioms (A1)--(A7) uniquely determine the normalized
trace on H^{2d}(X)(d). The contraction uses its canonical zero extension. -/
@[stacks 0FIK] #check
  ((by
    intro k hFieldK F hFieldF hCharZero TateLine hAddTate hModuleTate V hCategory dimension product fst snd
      point CH hCommRingCH CHgrade hGradedCH cyclePullback cyclePushforward pointCycle H Picard hRingH
      hAlgebraH hAddPicard T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    intro X d hX trace htrace
    exact WeilCohomology.SchemePreWeilTheory.sourceAxiomA6_unique T hX trace htrace) :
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
      (T : WeilCohomology.SchemePreWeilTheory k F TateLine V dimension product fst snd point
        CH CHgrade cyclePullback cyclePushforward pointCycle H Picard)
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
      {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
      (trace : T.twistedGrade X (2 * (d : ℤ)) d →ₗ[F] F),
      WeilCohomology.contractTwistedRight
          (WeilCohomology.extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d trace)
          (T.twistedDiagonalTensor hX) = 1 → trace = T.twistedTopIntegral hX)
