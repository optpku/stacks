module

import ReasLib.AlgebraicGeometry.WeilCohomology.FieldExtension.Integral
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v w x y z

/- Lemma 45.14.10 -/
@[stacks 0FVR] #check ((by
    intro k k' hFieldK hFieldK' hAlgebra hFinite hGalois F hFieldF hCharZero TateLine hAddTate hModuleTate
      V hCategory dimension product fst snd point CH hCommRingCH CHgrade hGradedCH cyclePullback cyclePushforward
      pointCycle H Picard hRingH hAlgebraH hAddPicard T C c1 hCartier hA1 hA4 hA7 hC hCgrade
      hCdiagonal hpointUnit
    intro X eX
    exact WeilCohomology.SchemePreWeilTheory.integral_one_eq_finrank_of_galois T C c1
      hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit eX) :
  ∀ {k k' : Type u} [Field k] [Field k'] [Algebra k k']
      [FiniteDimensional k k'] [IsGalois k k']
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
      (T : WeilCohomology.SchemePreWeilTheory k F TateLine V dimension
        product fst snd point CH CHgrade cyclePullback cyclePushforward pointCycle H Picard)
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
      {X : V} (eX : T.scheme.obj X ≅ Over.mk (AlgebraicGeometry.FieldExtension.specMap k k')),
      T.integral (T.fieldSpectrum_isNonemptyEquidimensional eX) 1 =
        (Module.finrank k k' : F))
