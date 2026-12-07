module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.ConormalClass
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
import StacksCheckRecall

@[expose] public section

universe u v w x y z

open AlgebraicGeometry CategoryTheory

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

/- Lemma 45.14.13: data (D0), (D1), and (D2') satisfying axioms (A1)–(A7),
compatibility of the cycle-class map with pushforward follows from the identity
i_*(1) = γ([Z]) for closed immersions of nonempty equidimensional objects whose
conormal `K₀`-class extends from the target. -/
@[stacks 0FIR] #check
  ((by
    intro T C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal hpointUnit
    letI : T.HasDiagonalClassRelation :=
      T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
        hC hCgrade hCdiagonal hpointUnit
    exact WeilCohomology.SchemePreWeilTheory.cycleClass_pushforward_of_conormalClass
      T C hC hCgrade hCdiagonal) :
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
      (hpointUnit : T.cycleClass point (1 : CH point) = 1)
      (h_conormal : ∀ {Z X : V} {d e : ℕ}
        (hZ : T.IsNonemptyEquidimensional Z d)
        (hX : T.IsNonemptyEquidimensional X e) (i : Z ⟶ X)
        [IsClosedImmersion (T.scheme.map i).left],
        (T.scheme.map i).left.ConormalClassExtends →
          T.pushforward hZ hX i (1 : H Z) =
            T.cycleClass X (cyclePushforward i (1 : CHgrade Z 0)))
      {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
      (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X),
      T.pushforward hX hY f (T.cycleClass X alpha) =
        T.cycleClass Y (cyclePushforward f alpha))

end WeilCohomology
