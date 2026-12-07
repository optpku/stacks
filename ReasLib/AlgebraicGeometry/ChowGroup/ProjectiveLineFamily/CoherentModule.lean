module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFamily.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.EmbeddedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Module

/-!
# Endpoint cycles of coherent modules on projective-line families

This file defines the associated cycles of the restrictions of a coherent module to the
zero and infinity sections of `X ×ₛ ℙ¹ₛ` and states their rational equivalence under support
dimension and associated-point hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The degree-`k` associated cycle of the zero restriction of a coherent family. -/
noncomputable def zeroAssociatedCycle {S : Scheme.{u}} [UniversallyCatenary S]
    (delta : S → ℤ) [IsDimensionFunction delta] (X : Over S)
    [LocallyOfFiniteType X.hom] (F : (space X).Modules) [F.IsCoherent] (k : ℤ) :
    CycleGroup X.left (X.hom.relativeDimensionFunction delta) k :=
  let hX := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let hSpace := LocallyOfFiniteType.isLocallyNoetherian (toBase X)
  let hF := @Scheme.Modules.pullback_isCoherent X.left (space X) hX hSpace
    (zeroSection X) F inferInstance
  ⟨@Scheme.Modules.associatedCycle X.left hX (zeroRestriction X F) hF
      (X.hom.relativeDimensionFunction delta) k,
    @Scheme.Modules.associatedCycle_mem_dimensionSubgroup X.left hX (zeroRestriction X F) hF
      (X.hom.relativeDimensionFunction delta) k⟩

/-- The underlying algebraic cycle of `zeroAssociatedCycle` is the associated cycle of the
zero restriction. -/
theorem zeroAssociatedCycle_toAlgebraicCycle {S : Scheme.{u}} [UniversallyCatenary S]
    (delta : S → ℤ) [IsDimensionFunction delta] (X : Over S)
    [LocallyOfFiniteType X.hom] (F : (space X).Modules) [F.IsCoherent] (k : ℤ) :
    CycleGroup.toAlgebraicCycle (X.hom.relativeDimensionFunction delta) k
        (zeroAssociatedCycle delta X F k) =
      @Scheme.Modules.associatedCycle X.left
        (LocallyOfFiniteType.isLocallyNoetherian X.hom) (zeroRestriction X F)
        (@Scheme.Modules.pullback_isCoherent X.left (space X)
          (LocallyOfFiniteType.isLocallyNoetherian X.hom)
          (LocallyOfFiniteType.isLocallyNoetherian (toBase X))
          (zeroSection X) F inferInstance)
        (X.hom.relativeDimensionFunction delta) k := sorry

/-- The degree-`k` associated cycle of the infinity restriction of a coherent family. -/
noncomputable def infinityAssociatedCycle {S : Scheme.{u}} [UniversallyCatenary S]
    (delta : S → ℤ) [IsDimensionFunction delta] (X : Over S)
    [LocallyOfFiniteType X.hom] (F : (space X).Modules) [F.IsCoherent] (k : ℤ) :
    CycleGroup X.left (X.hom.relativeDimensionFunction delta) k :=
  let hX := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let hSpace := LocallyOfFiniteType.isLocallyNoetherian (toBase X)
  let hF := @Scheme.Modules.pullback_isCoherent X.left (space X) hX hSpace
    (infinitySection X) F inferInstance
  ⟨@Scheme.Modules.associatedCycle X.left hX (infinityRestriction X F) hF
      (X.hom.relativeDimensionFunction delta) k,
    @Scheme.Modules.associatedCycle_mem_dimensionSubgroup X.left hX
      (infinityRestriction X F) hF (X.hom.relativeDimensionFunction delta) k⟩

/-- The underlying algebraic cycle of `infinityAssociatedCycle` is the associated cycle of the
infinity restriction. -/
theorem infinityAssociatedCycle_toAlgebraicCycle
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ)
    [IsDimensionFunction delta] (X : Over S) [LocallyOfFiniteType X.hom]
    (F : (space X).Modules) [F.IsCoherent] (k : ℤ) :
    CycleGroup.toAlgebraicCycle (X.hom.relativeDimensionFunction delta) k
        (infinityAssociatedCycle delta X F k) =
      @Scheme.Modules.associatedCycle X.left
        (LocallyOfFiniteType.isLocallyNoetherian X.hom) (infinityRestriction X F)
        (@Scheme.Modules.pullback_isCoherent X.left (space X)
          (LocallyOfFiniteType.isLocallyNoetherian X.hom)
          (LocallyOfFiniteType.isLocallyNoetherian (toBase X))
          (infinitySection X) F inferInstance)
        (X.hom.relativeDimensionFunction delta) k := sorry

/-- Corrected version of Stacks, Tag 02S6 (Lemma 42.21.3): for a coherent module on
`X ×ₛ ℙ¹ₛ`, the degree-`k` associated cycles of its zero and infinity restrictions are
rationally equivalent under the support-dimension bounds and the condition on **all**
associated points at the endpoints.

The base, dimension function, coherence and three support-dimension bounds are those of
the printed statement. Its condition (3) only quantifies over embedded associated points;
`h_associated` deliberately also includes the generic points of support components.
Equivalently, we retain the printed embedded-point condition and additionally require
each nonembedded associated point lying in an endpoint to have dimension strictly less
than `k`. The endpoint bounds already exclude components of dimension greater than `k`
contained in an endpoint; the additional condition excludes those of dimension `k`.

This correction is necessary: take `S = X = Spec K`, `delta = 0`, `k = 0` and the
structure sheaf of the zero endpoint, extended by zero to `ℙ¹_K`. Its support has dimension
zero and no embedded associated points, so it satisfies the printed assumptions, but its
endpoint cycles are `[Spec K]` and `0`, which are not rationally equivalent on `Spec K`.
Its unique associated point violates `h_associated`. Thus replacing `associatedPoints`
by `embeddedAssociatedPoints` would give a false statement. In the printed proof, the
inference that the stalk support has dimension one at an endpoint point of dimension `k`
also fails in this example (tex/chow.tex, lines 3517–3519). -/
theorem fiberCycles_rationallyEquivalent
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ)
    [IsDimensionFunction delta] (X : Over S) [LocallyOfFiniteType X.hom]
    (F : (space X).Modules) [F.IsCoherent] (k : ℤ)
    (h_dimension :
      (toBase X).closedSubschemeDeltaDimension delta
        (Scheme.Modules.schemeTheoreticSupport F) ≤
        ((k + 1 : ℤ) : EInt))
    (h_zero_dimension :
      X.hom.closedSubschemeDeltaDimension delta
        (Scheme.Modules.schemeTheoreticSupport (zeroRestriction X F)) ≤ (k : EInt))
    (h_infinity_dimension :
      X.hom.closedSubschemeDeltaDimension delta
        (Scheme.Modules.schemeTheoreticSupport (infinityRestriction X F)) ≤ (k : EInt))
    (h_associated : ∀ ξ : space X, ξ ∈ F.associatedPoints →
      ξ ∉ (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
            (ProjectiveLine.Relative.zeroDivisor S).support ∪
          (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
            (ProjectiveLine.Relative.infinityDivisor S).support ∨
        (toBase X).relativeDimensionFunction delta ξ < k) :
    @RationalEquivalence.RationallyEquivalent X.left
      (LocallyOfFiniteType.isLocallyNoetherian X.hom)
      (X.hom.relativeDimensionFunction delta) inferInstance k
      (zeroAssociatedCycle delta X F k) (infinityAssociatedCycle delta X F k) := sorry

end AlgebraicGeometry.ProjectiveLineFamily
