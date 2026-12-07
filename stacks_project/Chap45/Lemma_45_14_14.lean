module

import ReasLib.AlgebraicGeometry.WeilCohomology.FieldExtension
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

/- Lemma 45.14.14 -/
@[stacks 0FVS] #check ((by
    intro k k' k'' hFieldK hFieldK' hFieldK'' hAlgKK' hAlgK'K'' hAlgKK'' hTower hFiniteKK'
      hSepKK' hFiniteK'K'' hSepK'K'' F hFieldF hCharZero TateLine hAddTate hModuleTate V hCategory
      dimension product fst snd point CH hCommRingCH CHgrade hGradedCH cyclePullback cyclePushforward
      pointCycle H Picard hRingH hAlgebraH hAddPicard T C c1 hCartier hA1 hA4 hA7 hC hCgrade
      hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    intro X' X'' e' e''
    exact WeilCohomology.SchemePreWeilTheory.degreeZeroPullback_injective_of_finiteSeparable
      T e' e'') :
  ∀ {k k' k'' : Type u} [Field k] [Field k'] [Field k'']
      [Algebra k k'] [Algebra k' k''] [Algebra k k''] [IsScalarTower k k' k'']
      [FiniteDimensional k k'] [Algebra.IsSeparable k k']
      [FiniteDimensional k' k''] [Algebra.IsSeparable k' k'']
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
      (hpointUnit : T.cycleClass point (1 : CH point) = 1) {X' X'' : V}
      (e' : T.scheme.obj X' ≅ Over.mk (FieldExtension.specMap k k'))
      (e'' : T.scheme.obj X'' ≅ Over.mk (FieldExtension.specMap k k'')),
      Function.Injective (T.pullbackGrade (T.representedSpecMap e' e'') 0))

end WeilCohomology.SchemePreWeilTheory
