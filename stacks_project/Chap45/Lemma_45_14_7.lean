module

public import stacks_project.Chap45.Lemma_45_14_7_Theory
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w x y z

open CategoryTheory
open scoped TensorProduct

namespace WeilCohomology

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

/- Lemma 45.14.7 (1): data (D0), (D1), and (D2') satisfying axioms
(A1)–(A7) satisfy axiom (B)(a): exterior product is a Künneth isomorphism
for smooth-projective objects. -/
@[stacks 0FIL] #check (WeilCohomology.kunnethMap_bijective_of_axiomsA1ToA7 :
  ∀ (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
    cyclePullback cyclePushforward pointCycle H Picard) (X Y : V),
    Function.Bijective (T.kunnethMap X Y))

/- Lemma 45.14.7 (2): data (D0), (D1), and (D2') satisfying axioms
(A1)–(A7) satisfy axiom (B)(b): under the Künneth isomorphism, integration on a
product is the tensor product of the two zero-extended integration maps. -/
@[stacks 0FIL] #check ((by
    intro T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    intro X Y d e hX hY
    exact WeilCohomology.integral_eq_tensorProductTrace_of_axiomsA1ToA7 T X Y hX hY) :
  ∀ (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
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
      (hpointUnit : T.cycleClass point (1 : CH point) = 1) (X Y : V) {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e),
    T.integral (T.product_isNonemptyEquidimensional hX hY) =
      tensorProductTrace (T.kunnethMap X Y)
        (kunnethMap_bijective_of_axiomsA1ToA7 T X Y)
        (T.integral hX) (T.integral hY))

/- Lemma 45.14.7 (3): evaluating axiom (B)(b) on an exterior product gives the
product of the two zero-extended integrals. -/
@[stacks 0FIL] #check ((by
    intro T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    intro X Y d e hX hY a b
    exact WeilCohomology.integral_kunnethMap_tmul_of_axiomsA1ToA7 T X Y hX hY a b) :
  ∀ (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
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
      (hpointUnit : T.cycleClass point (1 : CH point) = 1) (X Y : V) {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (a : H X) (b : H Y),
    T.integral (T.product_isNonemptyEquidimensional hX hY)
        (T.kunnethMap X Y (a ⊗ₜ[F] b)) =
      T.integral hX a * T.integral hY b)

/- The product-trace identity on the source's external dimension twists. -/
@[stacks 0FIL] #check ((by
    intro T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    intro X Y d e hX hY a b
    exact WeilCohomology.twistedIntegral_kunnethMap_tmul_of_axiomsA1ToA7 T hX hY a b) :
  ∀ (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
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
      (hpointUnit : T.cycleClass point (1 : CH point) = 1) (X Y : V) {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (a : T.twistedCohomology X d) (b : T.twistedCohomology Y e),
    T.twistedIntegral (T.product_isNonemptyEquidimensional hX hY)
        (T.twistedKunnethMap X Y d e (a ⊗ₜ[F] b)) =
      T.twistedIntegral hX a * T.twistedIntegral hY b)

end WeilCohomology
