module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal

@[expose] public section

noncomputable section

universe u v w x y z

open CategoryTheory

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

/-- The Poincare pairing on complementary bidegrees, given by cup product followed by
the trace functional from axiom (A6). -/
noncomputable def poincarePairing
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ) :
    T.Hgrade X (2 * (d : ℤ) - i) →ₗ[F]
      (T.Hgrade X (i) →ₗ[F] F) :=
  ((LinearMap.mul F (H X)).flip.compl₁₂
      (T.Hgrade X (2 * (d : ℤ) - i)).subtype
      (T.Hgrade X (i)).subtype).compr₂ (T.integral hX)

/-- The Poincare pairing evaluates as cup product followed by the axiom-(A6) trace. -/
theorem poincarePairing_apply
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ)
    (a : T.Hgrade X (2 * (d : ℤ) - i))
    (b : T.Hgrade X (i)) :
    T.poincarePairing hX i j a b = T.integral hX (b * a) := rfl

/- The two identities below are the explicit diagonal contraction calculation.
They are propositions: the construction of the inverse above contains no
choice of a map or of an isomorphism. -/
theorem poincarePairingContraction_inverse
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ) :
    Function.LeftInverse (T.poincarePairingContraction hX i)
      (T.poincarePairing hX i j) ∧
    Function.RightInverse (T.poincarePairingContraction hX i)
      (T.poincarePairing hX i j) := by
  sorry

/-- With the explicit diagonal-class mixin, (A1)--(A7) imply finite-dimensional
cohomology pieces. See `poincareDuality_of_geometricDiagonal` for geometric input. -/
theorem finiteDimensional_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (p : ℤ) : Module.Finite F (T.Hgrade X p) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

/-- With the explicit diagonal-class mixin, every complementary Poincare
pairing is bijective. The geometric interface below derives this mixin. -/
theorem poincarePairing_bijective_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ) :
    Function.Bijective (T.poincarePairing hX i j) := by
  exact Function.bijective_iff_has_inverse.mpr ⟨
    T.poincarePairingContraction hX i,
    (T.poincarePairingContraction_inverse hX i j).1,
    (T.poincarePairingContraction_inverse hX i j).2⟩

/-- With the explicit diagonal-class mixin, (A1)--(A7) give finite-dimensional
pieces, the cup-trace formula, and perfect complementary pairings. -/
theorem poincareDuality_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
     :
    (∀ {X d}, T.IsNonemptyEquidimensional X d → ∀ p : ℤ,
      Module.Finite F (T.Hgrade X p)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ)
      (a : T.Hgrade X (2 * (d : ℤ) - i))
      (b : T.Hgrade X (i)),
      T.poincarePairing hX i j a b = T.integral hX (b * a)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ),
      Function.Bijective (T.poincarePairing hX i j)) := by
  exact ⟨T.finiteDimensional_of_axiomsA1ToA7,
    T.poincarePairing_apply, T.poincarePairing_bijective_of_axiomsA1ToA7⟩


/-- Cup-trace pairing on total external twists from supplied top trace data.
The two Tate powers are multiplied canonically before applying the zero extension
of the top trace. No line coordinate or inverse pairing is used. -/
def externalPoincarePairing
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) (n : ℤ) :
    T.twistedCohomology X n →ₗ[F]
      (T.twistedCohomology X ((d : ℤ) - n) →ₗ[F] F) :=
  TensorProduct.curry
    ((extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d ell).comp
      ((T.externalTwistCongr X
        (show n + ((d : ℤ) - n) = (d : ℤ) by omega)).toLinearMap.comp
          (T.externalCup X n ((d : ℤ) - n))))

/-- The Poincare pairing on the external twists n and d-n. The underlying map
is the existing cup-trace coordinate formula; no inverse is chosen. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedPoincarePairing
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i n : ℤ) :
    T.twistedGrade X (2 * (d : ℤ) - i) ((d : ℤ) - n) →ₗ[F]
      (T.twistedGrade X i n →ₗ[F] F) :=
  (T.poincarePairing hX i n).compl₁₂
    (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * (d : ℤ) - i))
      ((d : ℤ) - n)).toLinearMap
    (Tate.trivialization T.tateLine_rank (T.Hgrade X i) n).toLinearMap

/-- Poincare duality on complementary external twists under the explicit
diagonal-class mixin. The geometric interface below derives this mixin. -/
theorem twistedPoincareDuality_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
     :
    (∀ {X d}, T.IsNonemptyEquidimensional X d → ∀ i : ℤ,
      Module.Finite F (T.Hgrade X i)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i n : ℤ),
      Function.Bijective (T.twistedPoincarePairing hX i n)) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry


/-- Poincare duality derived from the actual diagonal and geometric Chern conditions.
No independent diagonal-class relation is required. -/
theorem poincareDuality_of_geometricDiagonal
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @SchemeChowComparison.RespectsGradedPushforward k _ V _ T.scheme CH _ CHgrade _
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    :
    (∀ {X d}, T.IsNonemptyEquidimensional X d → ∀ p : ℤ,
      Module.Finite F (T.Hgrade X p)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ)
      (a : T.Hgrade X (2 * (d : ℤ) - i))
      (b : T.Hgrade X (i)),
      T.poincarePairing hX i j a b = T.integral hX (b * a)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i j : ℤ),
      Function.Bijective (T.poincarePairing hX i j)) := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  exact T.poincareDuality_of_axiomsA1ToA7

/-- Poincare duality on external twists, derived from geometric diagonal data.
No independent diagonal-class relation is required. -/
theorem twistedPoincareDuality_of_geometricDiagonal
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @SchemeChowComparison.RespectsGradedPushforward k _ V _ T.scheme CH _ CHgrade _
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    :
    (∀ {X d}, T.IsNonemptyEquidimensional X d → ∀ i : ℤ,
      Module.Finite F (T.Hgrade X i)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i n : ℤ),
      Function.Bijective (T.twistedPoincarePairing hX i n)) := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  exact T.twistedPoincareDuality_of_axiomsA1ToA7

end WeilCohomology.SchemePreWeilTheory
