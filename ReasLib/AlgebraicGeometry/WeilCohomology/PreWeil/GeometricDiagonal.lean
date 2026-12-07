module

public import ReasLib.AlgebraicGeometry.WeilCohomology.ChernTheory
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.CycleClassPushforward
public import ReasLib.AlgebraicGeometry.Scheme.K0.Conormal

/-!
# Diagonal relations from geometric Chern data

Stacks, tags 0FIH, 0FII and 0FIJ: blowing up a smooth closed subscheme whose
conormal class extends in K₀ reduces annihilation by its cycle class to the
Cartier first-Chern formula and (A4).  Injectivity of blowup pullback is (A7).
For the diagonal, the difference of the two pullbacks restricts to zero.
The point normalization uses the Chow unit, independently of these conditions.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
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

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

/-- Geometric conormal conditions on the canonical represented diagonal.  All
fields are propositions: the extension is an existence statement in the actual
perfect-complex K₀, and no extension class is selected as data. -/
structure DiagonalConormalConditions (X : V) (d : ℕ) : Prop where
  closed : IsClosedImmersion (T.scheme.map (T.diagonalMorphism X)).left
  pure_codimension : TopologicalSpace.HasPureCodimension
    (Set.range (T.scheme.map (T.diagonalMorphism X)).left.base) d
  conormal_rank : Scheme.Modules.IsFiniteLocallyFreeOfRank d
    (Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left)
  extension_class : letI := conormal_rank
    ∃ alpha : Scheme.K0 (T.scheme.obj (product X X)).left,
      Scheme.K0.pullback (T.scheme.map (T.diagonalMorphism X)).left alpha =
        Scheme.VectorBundleK0.toK0 (T.scheme.obj X).left
          (ObjectProperty.GrothendieckGroup.of
            (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (T.scheme.obj X).left.Modules)
            ⟨Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left,
              Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank d
                (Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left)⟩)

/-- The represented diagonal is closed: it is a section of a separated
projection.  This also applies to empty and nonequidimensional objects. -/
theorem diagonal_isClosedImmersion (X : V) :
    IsClosedImmersion (T.scheme.map (T.diagonalMorphism X)).left := by
  have hcomp : (T.scheme.map (T.diagonalMorphism X)).left ≫
      (T.scheme.map (fst X X)).left = 𝟙 (T.scheme.obj X).left := by
    change (T.scheme.map (T.diagonalMorphism X) ≫ T.scheme.map (fst X X)).left = _
    rw [← T.scheme.map_comp, T.diagonalMorphism_fst, T.scheme.map_id]
    rfl
  letI := T.projective (product X X)
  letI : IsSeparated ((T.scheme.map (fst X X)).left ≫ (T.scheme.obj X).hom) := by
    rw [(T.scheme.map (fst X X)).w]
    infer_instance
  letI : IsSeparated (T.scheme.map (fst X X)).left :=
    IsSeparated.of_comp _ (T.scheme.obj X).hom
  letI : IsClosedImmersion ((T.scheme.map (T.diagonalMorphism X)).left ≫
      (T.scheme.map (fst X X)).left) := by
    rw [hcomp]
    infer_instance
  exact IsClosedImmersion.of_comp _ (T.scheme.map (fst X X)).left

/-- The dimension and local-freeness assertions for the actual diagonal.
Closedness and the K₀ extension are proved using the first projection. -/
theorem diagonalConormalDimension {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) :
    TopologicalSpace.HasPureCodimension
        (Set.range (T.scheme.map (T.diagonalMorphism X)).left.base) d ∧
      Scheme.Modules.IsFiniteLocallyFreeOfRank d
        (Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left) := by
  sorry

/-- Every perfect-complex K₀ class on `X` extends across its diagonal by
pullback under the first projection.  This is the actual pullback of the
supplied class, without selecting an extension from an existence statement. -/
theorem diagonal_pullback_fst_K0 (X : V) (beta : Scheme.K0 (T.scheme.obj X).left) :
    Scheme.K0.pullback (T.scheme.map (T.diagonalMorphism X)).left
        (Scheme.K0.pullback (T.scheme.map (fst X X)).left beta) = beta := by
  have hcomp : (T.scheme.map (T.diagonalMorphism X)).left ≫
      (T.scheme.map (fst X X)).left = 𝟙 (T.scheme.obj X).left := by
    change (T.scheme.map (T.diagonalMorphism X) ≫ T.scheme.map (fst X X)).left = _
    rw [← T.scheme.map_comp, T.diagonalMorphism_fst, T.scheme.map_id]
    rfl
  change ((Scheme.K0.pullback (T.scheme.map (T.diagonalMorphism X)).left).comp
    (Scheme.K0.pullback (T.scheme.map (fst X X)).left)) beta = beta
  rw [← Scheme.K0.pullback_comp, hcomp, Scheme.K0.pullback_id]
  rfl

/-- For a diagonal of the stated codimension and conormal rank, closedness
and extension of its conormal K₀ class follow from the first projection.
Neither nonemptiness nor equidimensionality is needed for this step. -/
theorem diagonalConormalConditions_of_rank {X : V} {d : ℕ}
    (hcodim : TopologicalSpace.HasPureCodimension
      (Set.range (T.scheme.map (T.diagonalMorphism X)).left.base) d)
    (hrank : Scheme.Modules.IsFiniteLocallyFreeOfRank d
      (Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left)) :
    T.DiagonalConormalConditions X d := by
  refine ⟨T.diagonal_isClosedImmersion X, hcodim, hrank, ?_⟩
  letI := hrank
  let beta : Scheme.K0 (T.scheme.obj X).left :=
    Scheme.VectorBundleK0.toK0 (T.scheme.obj X).left
      (ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (T.scheme.obj X).left.Modules)
        ⟨Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left,
          Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank d
            (Scheme.Hom.conormalSheaf (T.scheme.map (T.diagonalMorphism X)).left)⟩)
  exact ⟨Scheme.K0.pullback (T.scheme.map (fst X X)).left beta,
    T.diagonal_pullback_fst_K0 X beta⟩

/-- The actual diagonal has the stated codimension and conormal rank, and
its conormal K₀ class extends by the explicit first-projection pullback. -/
theorem diagonalConormalConditions {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) : T.DiagonalConormalConditions X d := by
  obtain ⟨hcodim, hrank⟩ := T.diagonalConormalDimension hX
  exact T.diagonalConormalConditions_of_rank hcodim hrank

variable
  (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
    T.IsNonemptyEquidimensional
    (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))

/-- The geometric blowup/Chern argument for a class restricting to zero on the
diagonal.  The comparison laws, actual Cartier data and actual blowup
injectivity are explicit hypotheses; none assumes the balanced relation. -/
theorem geometricDiagonalClass_mul_eq_zero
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
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hConormal : T.DiagonalConormalConditions X d)
    (a : H (product X X)) (ha : T.pullback (T.diagonalMorphism X) a = 0) :
    T.cycleClass (product X X) (T.diagonalCycle hX) * a = 0 := by
  sorry

/-- The two factor pullbacks agree after multiplication by the geometric
cycle class of the diagonal.  No point normalization is needed. -/
theorem balanced_of_geometricDiagonal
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
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (a : H X) :
    T.cycleClass (product X X) (T.diagonalCycle hX) * T.pullback (fst X X) a =
      T.cycleClass (product X X) (T.diagonalCycle hX) * T.pullback (snd X X) a := by
  have hfst : T.pullback (T.diagonalMorphism X) (T.pullback (fst X X) a) = a := by
    change ((T.pullback (T.diagonalMorphism X)).comp (T.pullback (fst X X))) a = a
    rw [← T.pullback_comp, T.diagonalMorphism_fst, T.pullback_id]
    rfl
  have hsnd : T.pullback (T.diagonalMorphism X) (T.pullback (snd X X) a) = a := by
    change ((T.pullback (T.diagonalMorphism X)).comp (T.pullback (snd X X))) a = a
    rw [← T.pullback_comp, T.diagonalMorphism_snd, T.pullback_id]
    rfl
  have hz := T.geometricDiagonalClass_mul_eq_zero C c1 hCartier hA1 hA4 hA7
    hC hCgrade hCdiagonal hX (T.diagonalConormalConditions hX)
    (T.pullback (fst X X) a - T.pullback (snd X X) a)
    (by rw [map_sub, hfst, hsnd, sub_self])
  exact sub_eq_zero.mp (by simpa only [mul_sub] using hz)

/-- The point diagonal class is the Künneth unit.  The cycle map is only stored
as an additive homomorphism in a pre-Weil theory, so its value on the actual
Chow unit must be normalized explicitly. -/
theorem point_of_geometricDiagonal
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hpoint : T.IsNonemptyEquidimensional point 0) :
    T.cycleClass (product point point) (T.diagonalCycle hpoint) =
      T.kunnethMap point point ((1 : H point) ⊗ₜ[F] (1 : H point)) := by
  have hunit : T.cycleClass (product point point) (1 : CH (product point point)) = 1 := by
    have h := T.cycleClass_pullback (fst point point) (1 : CH point)
    simpa only [map_one, hpointUnit] using h
  rw [T.pointDiagonalCycle_eq_one C hC hCdiagonal hpoint, hunit,
    T.kunnethMap_tmul, map_one, map_one, one_mul]

/-- Recover the abstract diagonal-class relation from geometric Chern data.
The point normalization is independent of the balanced relation.  This theorem
is deliberately not a global instance for a noncanonical comparison. -/
theorem hasDiagonalClassRelation_of_geometricDiagonal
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
    (hpointUnit : T.cycleClass point (1 : CH point) = 1) : T.HasDiagonalClassRelation where
  balanced := T.balanced_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7 hC hCgrade hCdiagonal
  point := T.point_of_geometricDiagonal C hC hCdiagonal hpointUnit

end WeilCohomology.SchemePreWeilTheory
