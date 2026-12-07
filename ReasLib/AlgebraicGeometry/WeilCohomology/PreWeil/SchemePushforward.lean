module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical

@[expose] public section

noncomputable section

universe u v w x y z

open CategoryTheory
open AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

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

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

/-- The functional on the target obtained by pulling back, multiplying by a source
class, and integrating over the source. -/
noncomputable def pushforwardFunctional
    {X Y : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (f : X ⟶ Y) :
    H X →ₗ[F] (H Y →ₗ[F] F) :=
  (((LinearMap.mul F (H X)).flip).compl₁₂
    LinearMap.id (T.pullback f).toLinearMap).compr₂ (T.integral hX)

/-- Evaluation of the functional defining cohomological pushforward. -/
theorem pushforwardFunctional_apply
    {X Y : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (f : X ⟶ Y)
    (a : H X) (b : H Y) :
    T.pushforwardFunctional hX f a b = T.integral hX (T.pullback f b * a) := rfl

/-- Contract a functional against the second factor of the target diagonal tensor. -/
noncomputable def diagonalContraction
    {Y : V} {e : ℕ} (hY : T.IsNonemptyEquidimensional Y e) :
    (H Y →ₗ[F] F) →ₗ[F] H Y :=
  (TensorProduct.rid F (H Y)).toLinearMap.comp
    ((LinearMap.applyₗ (T.diagonalTensor hY)).comp (LinearMap.lTensorHom (H Y)))

/-- Diagonal contraction agrees with contraction of the target diagonal tensor. -/
theorem diagonalContraction_apply
    {Y : V} {e : ℕ} (hY : T.IsNonemptyEquidimensional Y e)
    (trace : H Y →ₗ[F] F) :
    T.diagonalContraction hY trace = contractRight trace (T.diagonalTensor hY) := rfl

/-- The supplied trace contracts the canonical diagonal to the unit, by (A6). -/
theorem diagonalContraction_integral
    {Y : V} {e : ℕ} (hY : T.IsNonemptyEquidimensional Y e) :
    T.diagonalContraction hY (T.integral hY) = 1 :=
  T.integral_normalized hY

/-- Canonical projection to a homogeneous cohomology piece. -/
noncomputable def poincareGradeProjection
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (X : V) (i : ℤ) : H X →ₗ[F] T.Hgrade X i :=
  gradeProjection (T.Hgrade X) (T.Hgrade_isInternal X) i

/-- Projection restricts to the identity on its homogeneous piece. -/
theorem poincareGradeProjection_coe
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (X : V) (i : ℤ) (a : T.Hgrade X i) :
    T.poincareGradeProjection X i a = a := by
  change (LinearEquiv.ofBijective (DirectSum.coeLinearMap (T.Hgrade X))
    (T.Hgrade_isInternal X)).symm (a : H X) i = a
  exact (T.Hgrade_isInternal X).ofBijective_coeLinearMap_same a

/- The explicit contraction and projection candidate for the inverse pairing. -/
noncomputable def poincarePairingContraction
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ) :
    (T.Hgrade X i →ₗ[F] F) →ₗ[F] T.Hgrade X (2 * (d : ℤ) - i) :=
  (T.poincareGradeProjection X (2 * (d : ℤ) - i)).comp
    ((T.diagonalContraction hX).comp
      (LinearMap.lcomp F F (T.poincareGradeProjection X i)))

theorem poincarePairingContraction_apply
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ)
    (ell : T.Hgrade X i →ₗ[F] F) :
    T.poincarePairingContraction hX i ell =
      T.poincareGradeProjection X (2 * (d : ℤ) - i)
        (contractRight (ell.comp (T.poincareGradeProjection X i))
          (T.diagonalTensor hX)) := rfl

/-- Cohomological pushforward defined by Poincaré duality from the diagonal tensor and
the source trace pairing. -/
noncomputable def pushforward
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) : H X →ₗ[F] H Y :=
  (T.diagonalContraction hY).comp (T.pushforwardFunctional hX f)

/-- Cohomological pushforward is diagonal contraction of its defining functional. -/
theorem pushforward_apply
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (a : H X) :
    T.pushforward hX hY f a =
      T.diagonalContraction hY (T.pushforwardFunctional hX f a) := rfl

/-- Poincaré adjunction characterizes cohomological pushforward against the target
trace pairing. -/
theorem pushforward_spec [T.HasDiagonalClassRelation]
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (a : H X) (b : H Y) :
    T.integral hY (b * T.pushforward hX hY f a) =
      T.integral hX (T.pullback f b * a) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

/- The following two comparison predicates are kept local to this foundational
layer so that the projective-bundle statement records the geometric Chow data
on which the Stacks argument depends.  They are propositions, hence introduce
no additional mathematical data. -/
def projectiveBundleRespectsGradedPushforward
    (C : @WeilCohomology.SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)) : Prop := by
  letI : ∀ X, LocallyOfFiniteType (T.scheme.obj X).hom :=
    fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType
  exact ∀ {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
    (a : CHgrade X i) [IsProper (T.scheme.map f).left],
    ∃ b : CHgrade Y (i + ((e : ℤ) - d)),
      (b : CH Y) = cyclePushforward f (a : CH X) ∧
        HEq
          (SchemeChowComparison.capFundamental (T.scheme.obj Y) e
            (i + ((e : ℤ) - d)) ((C.operational Y (i + ((e : ℤ) - d))) b))
          (ChowGroup.map (fun _ ↦ 0) (T.scheme.obj X) (T.scheme.obj Y)
            (T.scheme.map f) ((d : ℤ) - i)
            (SchemeChowComparison.capFundamental (T.scheme.obj X) d i
              ((C.operational X i) a)))

def projectiveBundleHasGeometricDiagonal
    (C : @WeilCohomology.SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)) : Prop := by
  letI : ∀ X, LocallyOfFiniteType (T.scheme.obj X).hom :=
    fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType
  letI : ∀ X, Projective (T.scheme.obj X).hom := T.projective
  exact ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
    let delta : T.scheme.obj X ⟶ T.scheme.obj (product X X) :=
      Limits.prod.lift (𝟙 _) (𝟙 _) ≫ (T.schemeProduct X X).inv
    letI : IsProper (delta.left ≫ (T.scheme.obj (product X X)).hom) := by
      simpa using (T.projective X).isProper
    letI : IsProper delta.left :=
      IsProper.of_comp delta.left (T.scheme.obj (product X X)).hom
    HEq
      (SchemeChowComparison.capFundamental (T.scheme.obj (product X X)) (d + d) d
        (C.operational (product X X) d (T.diagonalCycle hX)))
      (ChowGroup.map (fun _ ↦ 0) (T.scheme.obj X) (T.scheme.obj (product X X)) delta d
        (RelativeChow.fundamentalClass (fun _ ↦ 0) (T.scheme.obj X) d))

/-- The cycle-class map of a scheme-valued pre-Weil theory commutes with Chow and
cohomological pushforward along a positive-rank projective bundle over a nonempty
equidimensional base. -/
theorem cycleClass_pushforward_of_isProjectiveBundle [T.HasDiagonalClassRelation]
    (C : @WeilCohomology.SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (hC : @WeilCohomology.SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : T.projectiveBundleRespectsGradedPushforward C)
    (hCdiagonal : T.projectiveBundleHasGeometricDiagonal C)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    {P X : V} (p : P ⟶ X) {d r : ℕ} (hr : 0 < r)
    (hp : T.IsProjectiveBundle p r)
    (hX : T.IsNonemptyEquidimensional X d)
    (hP : T.IsNonemptyEquidimensional P (d + r - 1))
    (alpha : CH P) :
    T.cycleClass X (cyclePushforward p alpha) =
      T.pushforward hP hX p (T.cycleClass P alpha) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry


/-- External pushforward candidate from supplied source trace and target cycle data.
On `a ⊗ t`, pair `f* b * a ⊗ t` with the source trace and contract `b` in
the target diagonal. Both dimensions and their geometric witnesses are explicit.
Adjunction requires the geometric diagonal relation and normalized trace; this
construction itself requires neither a choice of inverse pairing nor coordinates. -/
def externalPushforward (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ell : T.ExternalTopTrace hX) (f : X ⟶ Y) :
    T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e := by
  let multiply : H Y ⊗[F] H X →ₗ[F] H X :=
    TensorProduct.lift ((LinearMap.mul F (H X)).compl₁₂
      (T.pullback f).toLinearMap LinearMap.id)
  let functional : T.twistedCohomology X d →ₗ[F] (H Y →ₗ[F] F) :=
    (TensorProduct.curry
      ((extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d ell).comp
        ((TensorProduct.map multiply LinearMap.id).comp
          (TensorProduct.assoc F (H Y) (H X)
            (Tate.Power F TateLine (d : ℤ))).symm.toLinearMap))).flip
  let delta : T.twistedCohomology Y e ⊗[F] H Y :=
    (TensorProduct.assoc F (H Y) (Tate.Power F TateLine (e : ℤ)) (H Y)).symm
      (TensorProduct.map LinearMap.id
        (TensorProduct.comm F (H Y) (Tate.Power F TateLine (e : ℤ))).toLinearMap
        (T.externalDiagonalTensor gamma hY))
  exact (TensorProduct.rid F (T.twistedCohomology Y e)).toLinearMap.comp
    (((LinearMap.applyₗ delta).comp
      (LinearMap.lTensorHom (T.twistedCohomology Y e))).comp functional)

/-- Legacy coordinate adapter. Use `externalPushforward` with external source data.
Cohomological pushforward between the external dimension twists. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedPushforward {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (f : X ⟶ Y) : T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e :=
  Tate.map T.tateLine_rank (T.pushforward hX hY f) d e

end WeilCohomology.SchemePreWeilTheory
