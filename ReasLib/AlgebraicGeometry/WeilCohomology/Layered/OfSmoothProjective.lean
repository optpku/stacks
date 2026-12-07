module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SmoothProjective

/-!
# The live smooth-projective presentation

This is the part of the adapter independent of the finer Layered interfaces:
it forgets the geometric Chow comparison and recovers it by direct projection.
It supplies neither cohomology nor a Weil theory. Adapters to the finer data
layers will require the Geometry and Chow interfaces from RL-8518.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u w y z

namespace WeilCohomology.SmoothProjectiveContext

variable {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}

/-- Forget the five geometric Chow comparisons in the live context. The structure
morphism is lifted using the supplied fully faithful functor's preimage map;
no inverse to fundamental-class cap or existence-based choice is used. -/
noncomputable def toPresentation
    (C : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle) :
    SmoothProjectivePresentation k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward where
  scheme := C.scheme
  scheme_fullyFaithful := C.scheme_fullyFaithful
  smooth := C.smooth
  projective := C.projective
  dimension_eq := C.dimension_eq
  schemeProduct := C.schemeProduct
  scheme_fst := C.scheme_fst
  scheme_snd := C.scheme_snd
  schemePoint := C.schemePoint
  structureMorphism X := C.scheme_fullyFaithful.preimage
    (Over.homMk (C.scheme.obj X).hom ≫ C.schemePoint.inv)
  scheme_structureMorphism X := by
    rw [C.scheme_fullyFaithful.map_preimage]
    simp
  scheme_essentiallySurjective := C.scheme_essentiallySurjective
  cyclePullback_id := C.cyclePullback_id
  cyclePullback_comp := C.cyclePullback_comp
  cyclePushforward_id := C.cyclePushforward_id
  cyclePushforward_comp := C.cyclePushforward_comp

/-- Restoring the five comparisons by projection recovers the original context,
including its specified Chow equivalence and pushforward, definitionally. -/
theorem toPresentation_toSmoothProjectiveContext
    (C : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle) :
    C.toPresentation.toSmoothProjectiveContext C.chowEquiv C.chowGrade_eq
      C.chowPullback_eq C.chowPushforward_eq C.pointCycle_eq = C := rfl

end WeilCohomology.SmoothProjectiveContext
