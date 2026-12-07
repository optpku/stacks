module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.CycleClassPushforward
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

noncomputable section

universe u v w x y z

open AlgebraicGeometry CategoryTheory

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

/-- The cycle-class map of a scheme-valued pre-Weil theory commutes with
pushforward on all cycles once it does so for the unit of every closed
immersion of nonempty equidimensional objects. The supplied Chow groups must
be identified with geometric operational Chow groups, compatibly with products,
pullbacks and graded proper pushforward. This is the geometric generation input
used in Stacks, tag 0FIP; an arbitrary graded cycle ring is insufficient. -/
theorem cycleClass_pushforward_of_closedImmersion
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    (C : @WeilCohomology.SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (hC : @WeilCohomology.SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @WeilCohomology.SchemeChowComparison.RespectsGradedPushforward k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (h_closed : ∀ {Z X : V} {d e : ℕ}
      (hZ : T.IsNonemptyEquidimensional Z d)
      (hX : T.IsNonemptyEquidimensional X e) (i : Z ⟶ X)
      [IsClosedImmersion (T.scheme.map i).left],
      T.pushforward hZ hX i (1 : H Z) =
        T.cycleClass X (cyclePushforward i (1 : CHgrade Z 0)))
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X) :
    T.pushforward hX hY f (T.cycleClass X alpha) =
      T.cycleClass Y (cyclePushforward f alpha) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

end WeilCohomology.SchemePreWeilTheory
