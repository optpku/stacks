module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.GeometricDiagonal
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.Point
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.PoincareDuality
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemePushforward
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.CycleClassPushforward
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemeAxiomA8
public import ReasLib.AlgebraicGeometry.WeilCohomology.GradedPullback
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.IsWeil

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0} {H Picard : V → Type w}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

/-- The homogeneous pieces of a presented pre-Weil theory are multiplicatively graded. -/
def gradedMonoidHgrade (X : V) : SetLike.GradedMonoid (T.Hgrade X) where
  one_mem := T.one_mem X
  mul_mem := fun {_i _j a b} ha hb ↦ T.mul_mem X ⟨a, ha⟩ ⟨b, hb⟩

/-- The exhaustive homogeneous decomposition of a presented pre-Weil theory gives its
canonical graded-algebra structure. -/
noncomputable def gradedAlgebraHgrade (X : V) : GradedAlgebra (T.Hgrade X) :=
  @DirectSum.IsInternal.gradedAlgebra F _ (H X) _ _ (ℤ) _ _
    (T.Hgrade X) (T.gradedMonoidHgrade X) (T.Hgrade_isInternal X)

/-- The pullback of a presented pre-Weil theory as a bundled graded algebra homomorphism. -/
def gradedPullback {X Y : V} (f : X ⟶ Y) :
    @GradedAlgHom F (H Y) (H X) (ℤ) _ _ _ _ _ _ _
      (T.Hgrade Y) (T.Hgrade X) (T.gradedAlgebraHgrade Y) (T.gradedAlgebraHgrade X) :=
  @GradedAlgHom.mk F (H Y) (H X) (ℤ) _ _ _ _ _ _ _
    (T.Hgrade Y) (T.Hgrade X) (T.gradedAlgebraHgrade Y) (T.gradedAlgebraHgrade X)
    (T.pullback f) (fun {i a} ha ↦ T.pullback_mem f i ⟨a, ha⟩)

/-- The bundled graded pullback agrees with the original pullback on total cohomology. -/
theorem gradedPullback_apply {X Y : V} (f : X ⟶ Y) (a : H Y) :
    T.gradedPullback f a = T.pullback f a := rfl

/-- The Künneth map is the product of the two bundled graded pullbacks. -/
theorem kunnethMap_tmul_gradedPullback (X Y : V) (a : H X) (b : H Y) :
    T.kunnethMap X Y (a ⊗ₜ[F] b) =
      T.gradedPullback (fst X Y) a * T.gradedPullback (snd X Y) b :=
  T.kunnethMap_tmul a b

/-- Geometric finite type is supplied by projectivity of the presentation. -/
local instance chowFiniteType (X : V) : LocallyOfFiniteType (T.scheme.obj X).hom :=
  (T.projective X).isProper.toLocallyOfFiniteType

variable (C : SchemeChowComparison k T.scheme CH CHgrade T.IsNonemptyEquidimensional)

/-- The actual point cycle transported by the supplied geometric Chow comparison.
No smooth presentation of the residue field is required. -/
def closedPointClassValue {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left) : CH X :=
  ((C.top hX).symm (SchemeChowComparison.pointCycleClass (T.scheme.obj X) p) : CH X)

/-- The geometric point class lies in top codimension. -/
theorem closedPointClassValue_mem {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left) :
    T.closedPointClassValue C hX p ∈ CHgrade X d :=
  ((C.top hX).symm (SchemeChowComparison.pointCycleClass (T.scheme.obj X) p)).property

/-- The Chow class of any closed point, including an inseparable closed point. -/
def closedPointClass {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left) : CHgrade X d :=
  (C.top hX).symm (SchemeChowComparison.pointCycleClass (T.scheme.obj X) p)

/-- The comparison sends the constructed class to the actual point cycle. -/
theorem closedPointClass_comparison {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left) :
    C.top hX (T.closedPointClass C hX p) =
      SchemeChowComparison.pointCycleClass (T.scheme.obj X) p :=
  (C.top hX).apply_symm_apply _

/-- For a separable closed point, its geometric class is also the pushforward
of the unit on a smooth projective presentation of its residue-field spectrum.
The separability hypothesis is essential over imperfect fields. -/
theorem closedPointClass_spec
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left)
    (hp : Algebra.IsSeparable k ((T.scheme.obj X).left.residueField p)) :
    ∃ (P : V)
      (e : T.scheme.obj P ≅
        Over.mk ((T.scheme.obj X).left.fromSpecResidueField p ≫ (T.scheme.obj X).hom))
      (f : P ⟶ X),
      (T.scheme.map f).left =
          e.hom.left ≫ (T.scheme.obj X).left.fromSpecResidueField p ∧
        (T.closedPointClass C hX p : CH X) =
          cyclePushforward f
            (cyclePullback (T.structureMorphism P) (1 : CHgrade point 0)) := sorry

/-- Pushing a geometric closed-point class to the point gives its residue-field degree. -/
theorem closedPointClass_pushforward
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left)
    [FiniteDimensional k ((T.scheme.obj X).left.residueField p)] :
    cyclePushforward (T.structureMorphism X) (T.closedPointClass C hX p) =
      (Module.finrank k ((T.scheme.obj X).left.residueField p) : ℤ) •
        (1 : CHgrade point 0) := sorry

/-- The specified dimension agrees with geometric Krull dimension on nonempty schemes. -/
theorem dimension_eq_of_axiomsA1ToA7 (X : V)
    (hX : Nonempty (T.scheme.obj X).left) :
    topologicalKrullDim (T.scheme.obj X).left = (dimension X : WithBot ℕ∞) :=
  T.dimension_eq X hX

/-- Pullback from the point carries its fundamental class to the unit class. -/
theorem fundamentalClass_pullback_of_axiomsA1ToA7 (X : V) :
    cyclePullback (T.structureMorphism X) (1 : CHgrade point 0) = 1 :=
  map_one (cyclePullback (T.structureMorphism X))

/-- Bundled graded pullback by an identity morphism is the identity. -/
theorem gradedPullback_id (X : V) :
    T.gradedPullback (𝟙 X) = @GradedAlgHom.id F (H X) (ℤ) _ _ _ _ _
      (T.Hgrade X) (T.gradedAlgebraHgrade X) := by
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  apply GradedAlgHom.ext
  intro a
  exact congrArg (fun f : H X →ₐ[F] H X => f a) (T.pullback_id X)

/-- Bundled graded pullback reverses composition of morphisms. -/
theorem gradedPullback_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.gradedPullback (f ≫ g) = @GradedAlgHom.comp F (H Z) (H Y) (H X) (ℤ) _ _ _ _ _ _ _ _ _
      (T.Hgrade Z) (T.Hgrade Y) (T.Hgrade X)
      (T.gradedAlgebraHgrade Z) (T.gradedAlgebraHgrade Y) (T.gradedAlgebraHgrade X)
      (T.gradedPullback f) (T.gradedPullback g) := by
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  apply GradedAlgHom.ext
  intro a
  exact congrArg (fun h : H Z →ₐ[F] H X => h a) (T.pullback_comp f g)

/-- Cohomological pushforward shifts both indices by the dimension difference. -/
theorem pushforward_mem_of_axiomsA1ToA7 {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (f : X ⟶ Y) (i j : ℤ) (a : T.Hgrade X (i)) :
    T.pushforward hX hY f a ∈
      T.Hgrade Y (i + 2 * ((e : ℤ) - d)) := sorry

/-- Cohomological pushforward is adjoint to bundled graded pullback under the trace. -/
theorem pushforward_spec_gradedPullback [T.HasDiagonalClassRelation]  {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (f : X ⟶ Y) (a : H X) (b : H Y) :
    T.integral hX (T.gradedPullback f b * a) =
      T.integral hY (b * T.pushforward hX hY f a) := by
  exact (T.pushforward_spec hX hY f a b).symm

/-- Chow pushforward shifts codimension by the dimension difference. -/
theorem cyclePushforward_mem_of_axiomsA1ToA7 {X Y : V} {d e : ℕ}
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (f : X ⟶ Y) (i : ℤ) (alpha : CHgrade X i) :
    cyclePushforward f alpha ∈ CHgrade Y (i + ((e : ℤ) - d)) := by
  letI : Projective (T.scheme.obj Y).hom := T.projective Y
  letI : IsProper ((T.scheme.map f).left ≫ (T.scheme.obj Y).hom) := by
    simpa using (T.projective X).isProper
  letI : IsProper (T.scheme.map f).left :=
    IsProper.of_comp (T.scheme.map f).left (T.scheme.obj Y).hom
  exact hCgrade.mem hX hY f i alpha

/-- Exterior product is bijective on every pair of external twists. -/
theorem kunnethMap_fixedTwists_of_axiomsA1ToA7 (X Y : V) (r s : ℤ) :
    Function.Bijective (Tate.tensorMap T.tateLine_rank (T.kunnethMap X Y) r s) := by
  rw [Tate.tensorMap_eq_trivialization]
  exact (Tate.trivialization T.tateLine_rank (H (product X Y)) (r + s)).symm.bijective.comp
    ((T.axiomA5 X Y).comp
      (TensorProduct.congr
        (Tate.trivialization T.tateLine_rank (H X) r)
        (Tate.trivialization T.tateLine_rank (H Y) s)).bijective)

/-- Reassemble the supplied degreewise external classes using the actual Chow
 decomposition and the chosen Tate coordinates. -/
def coordinateCycleClass (gamma : T.ExternalCycleClass) (X : V) : CH X →+ H X :=
  (DirectSum.toAddMonoid fun i ↦
    (T.Hgrade X (2 * i)).subtype.toAddMonoidHom.comp
      ((Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i).toLinearMap.toAddMonoidHom.comp
        (gamma X i))).comp (DirectSum.decomposeAddEquiv (CHgrade X)).toAddMonoidHom

/-- Reassembly computes on each homogeneous class, including negative degrees. -/
theorem coordinateCycleClass_homogeneous (gamma : T.ExternalCycleClass)
    (X : V) (i : ℤ) (a : CHgrade X i) :
    T.coordinateCycleClass gamma X a =
      (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i (gamma X i a) : H X) := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose (CHgrade X) a) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

/-- Reassembly followed by inclusion is the coordinate image of the supplied
external class; coordinates are used only at this classical output boundary. -/
theorem coordinateCycleClass_homogeneous_total (gamma : T.ExternalCycleClass)
    (X : V) (i : ℤ) (a : CHgrade X i) :
    T.coordinateCycleClass gamma X a =
      Tate.trivialization T.tateLine_rank (H X) i
        (twistedInclusion (T.Hgrade X) (2 * i) i (gamma X i a)) := by
  rw [T.coordinateCycleClass_homogeneous]
  exact (DFunLike.congr_fun
    (Tate.trivialization_map T.tateLine_rank (T.Hgrade X (2 * i)).subtype i)
      (gamma X i a)).symm

/-- Reassembly preserves the cohomological degree for every external class. -/
theorem coordinateCycleClass_mem (gamma : T.ExternalCycleClass)
    (X : V) (i : ℤ) (a : CHgrade X i) :
    T.coordinateCycleClass gamma X a ∈ T.Hgrade X (2 * i) := by
  rw [T.coordinateCycleClass_homogeneous]
  exact Subtype.property _

private theorem chowDecomposeAddEquiv_symm_of (X : V) (i : ℤ) (a : CHgrade X i) :
    (DirectSum.decomposeAddEquiv (CHgrade X)).symm (DirectSum.of _ i a) = (a : CH X) := by
  change (DirectSum.decompose (CHgrade X)).symm (DirectSum.of _ i a) = _
  exact DirectSum.decompose_symm_of (CHgrade X) a

/-- The independent external pullback law implies the classical pullback law.
No equality to the stored cycle map is assumed. -/
theorem coordinateCycleClass_pullback (gamma : T.ExternalCycleClass)
    (hnatural : T.ExternalCycleClassNatural gamma)
    {X Y : V} (f : X ⟶ Y) (a : CH Y) :
    T.coordinateCycleClass gamma X (cyclePullback f a) =
      T.pullback f (T.coordinateCycleClass gamma Y a) := by
  obtain ⟨s, rfl⟩ := (DirectSum.decomposeAddEquiv (CHgrade Y)).symm.surjective a
  induction s using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [chowDecomposeAddEquiv_symm_of]
    let b : CHgrade X i := ⟨cyclePullback f a, (cyclePullback f).map_mem a.property⟩
    change T.coordinateCycleClass gamma X b = _
    rw [T.coordinateCycleClass_homogeneous_total,
      T.coordinateCycleClass_homogeneous_total]
    rw [← hnatural f i a]
    exact DFunLike.congr_fun
      (Tate.trivialization_map T.tateLine_rank (T.pullback f).toLinearMap i) _
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

/-- The external intersection law implies multiplicativity of homogeneous
classes at the classical output boundary. -/
theorem coordinateCycleClass_mul_homogeneous (gamma : T.ExternalCycleClass)
    (hmul : T.ExternalCycleClassMultiplicative gamma)
    (X : V) (i j : ℤ) (a : CHgrade X i) (b : CHgrade X j) :
    T.coordinateCycleClass gamma X ((a : CH X) * b) =
      T.coordinateCycleClass gamma X a * T.coordinateCycleClass gamma X b := by
  let c : CHgrade X (i + j) := ⟨(a : CH X) * b,
    SetLike.mul_mem_graded a.property b.property⟩
  change T.coordinateCycleClass gamma X c = _
  rw [T.coordinateCycleClass_homogeneous_total,
    T.coordinateCycleClass_homogeneous_total,
    T.coordinateCycleClass_homogeneous_total, hmul X i j a b c rfl]
  simp only [externalCup, Tate.tensorMap_eq_trivialization, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul, TensorProduct.lift.tmul, LinearMap.mul_apply_apply]

/-- Independent external multiplicativity passes to the total classical map
by the genuine Chow direct-sum decomposition. -/
theorem coordinateCycleClass_mul (gamma : T.ExternalCycleClass)
    (hmul : T.ExternalCycleClassMultiplicative gamma) (X : V) (a b : CH X) :
    T.coordinateCycleClass gamma X (a * b) =
      T.coordinateCycleClass gamma X a * T.coordinateCycleClass gamma X b := by
  obtain ⟨s, rfl⟩ := (DirectSum.decomposeAddEquiv (CHgrade X)).symm.surjective a
  induction s using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [chowDecomposeAddEquiv_symm_of]
    obtain ⟨t, rfl⟩ := (DirectSum.decomposeAddEquiv (CHgrade X)).symm.surjective b
    induction t using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [chowDecomposeAddEquiv_symm_of]
      exact T.coordinateCycleClass_mul_homogeneous gamma hmul X i j a b
    | add a b ha hb => simpa only [map_add, mul_add] using congrArg₂ (· + ·) ha hb
  | add a b ha hb => simpa only [map_add, add_mul] using congrArg₂ (· + ·) ha hb

/-- The external unit law gives the classical unit without referring to the
stored cycle map. In twist zero the empty tensor power is canonical. -/
theorem coordinateCycleClass_one (gamma : T.ExternalCycleClass)
    (hunit : T.ExternalCycleClassUnital gamma) (X : V) :
    T.coordinateCycleClass gamma X (1 : CHgrade X 0) = 1 := by
  rw [T.coordinateCycleClass_homogeneous_total, hunit X]
  rw [Tate.trivialization_tmul (L := TateLine)]
  simp only [Tate.coordinate, Tate.tensorCoordinate, LinearEquiv.apply_symm_apply, one_smul]

/-- Coordinate compatibility on the homogeneous data determines the total map. -/
theorem coordinateCycleClass_eq (gamma : T.ExternalCycleClass)
    (hgamma : T.ExternalCycleClassCoordinates gamma) :
    T.coordinateCycleClass gamma = T.cycleClass := by
  funext X
  apply AddMonoidHom.ext
  intro a
  obtain ⟨s, rfl⟩ := (DirectSum.decomposeAddEquiv (CHgrade X)).symm.surjective a
  induction s using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    change T.coordinateCycleClass gamma X ((DirectSum.decompose (CHgrade X)).symm
      (DirectSum.of _ i a)) = _
    rw [DirectSum.decompose_symm_of, T.coordinateCycleClass_homogeneous, hgamma X i a]
    simp only [coordinateTwistedCycleClass, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change T.cycleClass X a = T.cycleClass X
      ((DirectSum.decompose (CHgrade X)).symm (DirectSum.of _ i a))
    rw [DirectSum.decompose_symm_of]
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

/-- The trace is constructed from the supplied external top trace by zero extension. -/
def coordinateIntegral {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) : H X →ₗ[F] F :=
  (extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d ell).comp
    (Tate.trivialization T.tateLine_rank (H X) d).symm.toLinearMap

/-- Top-trace compatibility implies equality of the zero-extended coordinate traces. -/
theorem coordinateIntegral_eq {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) :
    T.coordinateIntegral hX ell = T.integral hX := by
  unfold coordinateIntegral
  rw [extendTopTrace_eq_coordinate T.tateLine_rank (T.Hgrade X)
    (T.Hgrade_isInternal X) d (T.integral hX) (T.integral_vanishes hX) ell hell]
  ext a
  exact congrArg (T.integral hX) ((Tate.trivialization T.tateLine_rank (H X) d).apply_symm_apply a)

/-- The pre-Weil external pairing itself has the ordered cup--trace coordinate
formula. This compares the existing external datum, not an arbitrary pairing. -/
theorem externalPoincarePairing_apply_coordinate {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) (n : ℤ)
    (a : T.twistedCohomology X n) (b : T.twistedCohomology X ((d : ℤ) - n)) :
    T.externalPoincarePairing hX ell n a b =
      T.integral hX (Tate.trivialization T.tateLine_rank (H X) n a *
        Tate.trivialization T.tateLine_rank (H X) ((d : ℤ) - n) b) := by
  have hc {r s : ℤ} (h : r = s) (x : T.twistedCohomology X r) :
      T.externalTwistCongr X h x =
        TensorProduct.map LinearMap.id (Tate.powerCongr h).toLinearMap x := by
    subst s
    simp [externalTwistCongr, Tate.powerCongr]
  unfold externalPoincarePairing
  simp only [TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hc]
  exact externalCupTrace_apply T.tateLine_rank (T.Hgrade X) (T.Hgrade_isInternal X) d
    (T.integral hX) (T.integral_vanishes hX) ell hell n a b

/-- Transport the existing external cup--trace pairing to the coordinate
pieces. The degree-`i` argument remains the left cup factor. -/
def coordinatePoincarePairing {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX) (i : ℤ) :
    T.Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (T.Hgrade X i →ₗ[F] F) :=
  (T.externalPoincarePairing hX ell 0).flip.compl₁₂
    ((twistedInclusion (T.Hgrade X) (2 * (d : ℤ) - i) ((d : ℤ) - 0)).comp
      (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * (d : ℤ) - i))
        ((d : ℤ) - 0)).symm.toLinearMap)
    ((twistedInclusion (T.Hgrade X) i 0).comp
      (Tate.trivialization T.tateLine_rank (T.Hgrade X i) 0).symm.toLinearMap)

/-- The pairing comparison follows from top-trace compatibility, with the
 degree-`i` factor on the left throughout. -/
theorem coordinatePoincarePairing_eq {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) (i : ℤ) :
    T.coordinatePoincarePairing hX ell i = T.poincarePairing hX i 0 := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change T.externalPoincarePairing hX ell 0
    (twistedInclusion (T.Hgrade X) i 0
      ((Tate.trivialization T.tateLine_rank (T.Hgrade X i) 0).symm b))
    (twistedInclusion (T.Hgrade X) (2 * (d : ℤ) - i) ((d : ℤ) - 0)
      ((Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * (d : ℤ) - i))
        ((d : ℤ) - 0)).symm a)) = _
  rw [T.externalPoincarePairing_apply_coordinate hX ell hell 0]
  have hincl (p r : ℤ) (x : T.twistedGrade X p r) :
      Tate.trivialization T.tateLine_rank (H X) r (twistedInclusion (T.Hgrade X) p r x) =
        (Tate.trivialization T.tateLine_rank (T.Hgrade X p) r x : H X) :=
    DFunLike.congr_fun (Tate.trivialization_map T.tateLine_rank (T.Hgrade X p).subtype r) x
  simp only [hincl, LinearEquiv.apply_symm_apply, T.poincarePairing_apply]

/-- Classical output from a supplied external cycle map and its separate
compatibility laws. Homogeneous summation constructs the total map. Trace
coordinates are retained while the trace layer is migrated independently. -/
noncomputable def toSchemeClassicalTheoryWithCycleClass [T.HasDiagonalClassRelation]
    (gamma : T.ExternalCycleClass)
    (ell : ∀ {X : V} {d : ℕ}, (hX : T.IsNonemptyEquidimensional X d) → T.ExternalTopTrace hX)
    (hnatural : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      T.coordinateCycleClass gamma X (cyclePullback f a) =
        T.pullback f (T.coordinateCycleClass gamma Y a))
    (hmul : ∀ (X : V) (a b : CH X),
      T.coordinateCycleClass gamma X (a * b) =
        T.coordinateCycleClass gamma X a * T.coordinateCycleClass gamma X b)
    (hpush : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) (a : CH X),
      T.coordinateCycleClass gamma Y (cyclePushforward f a) =
        T.pushforward hX hY f (T.coordinateCycleClass gamma X a))
    (hpoint : T.integral T.point_isNonemptyEquidimensional
      (T.coordinateCycleClass gamma point (1 : CHgrade point 0)) = 1)
    (hell : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
      T.ExternalTopTraceCoordinates hX (ell hX))
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    :
    @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _ dimension product fst snd point
      H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
      cyclePullback cyclePushforward := by
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  have hpushforward_eq : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d)
      (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y),
      WeilCohomology.poincarePushforward T.Hgrade T.Hgrade_isInternal
          T.IsNonemptyEquidimensional T.gradedPullback T.integral
          (fun {_X _d} hX i ↦ T.poincarePairing hX i 0)
          (fun {_X _d} hX i ↦ T.poincarePairing_bijective_of_axiomsA1ToA7 hX i 0)
          hX hY f = T.pushforward hX hY f := by
    intro X Y d e hX hY f
    apply WeilCohomology.poincarePushforward_eq_of_adjoint
      T.Hgrade T.Hgrade_isInternal T.IsNonemptyEquidimensional T.gradedPullback
      T.integral
      (fun {_X _d} hX i ↦ T.poincarePairing hX i 0)
      (fun {_X _d} hX i u v ↦ T.poincarePairing_apply hX i 0 u v)
      (fun {_X _d} hX i ↦ T.poincarePairing_bijective_of_axiomsA1ToA7 hX i 0)
      (fun {_X _Y _d _e} hX hY f ↦ T.pushforward hX hY f)
      (fun {_X _Y _d _e} hX hY f i a ↦
        T.pushforward_mem_of_axiomsA1ToA7 hX hY f i 0 a)
      (fun {_X _Y _d _e} hX hY f a b ↦
        T.pushforward_spec_gradedPullback hX hY f a b)
      hX hY f
  have hi {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
      T.coordinateIntegral hX (ell hX) = T.integral hX :=
    T.coordinateIntegral_eq hX (ell hX) (hell hX)
  have hp {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ) :
      T.coordinatePoincarePairing hX (ell hX) i = T.poincarePairing hX i 0 :=
    T.coordinatePoincarePairing_eq hX (ell hX) (hell hX) i
  refine
    { toSmoothProjectivePresentation := T.toSmoothProjectivePresentation
      IsNonemptyEquidimensional := T.IsNonemptyEquidimensional
      nonemptyEquidimensional_iff := T.nonemptyEquidimensional_iff
      product_isNonemptyEquidimensional := T.product_isNonemptyEquidimensional
      point_isNonemptyEquidimensional := T.point_isNonemptyEquidimensional
      fundamentalClass_pullback := T.fundamentalClass_pullback_of_axiomsA1ToA7
      chowComparison := C
      chow_compatible := hC
      closedPointClass := T.closedPointClass C
      closedPointClass_pushforward := T.closedPointClass_pushforward C hC
      closedPointClass_comparison := T.closedPointClass_comparison C
      tateLine_rank := T.tateLine_rank
      Hgrade_isInternal := T.Hgrade_isInternal
      pullback := T.gradedPullback
      pullback_id := T.gradedPullback_id
      pullback_comp := T.gradedPullback_comp
      gradedComm := T.gradedComm
      cycleClass := T.coordinateCycleClass gamma
      cycleClass_mem := T.coordinateCycleClass_mem gamma
      integral := fun hX ↦ T.coordinateIntegral hX (ell hX)
      integral_vanishes := by
        intro X d hX p hp a
        simpa only [hi] using T.integral_vanishes hX p hp a
      finiteDimensional := T.finiteDimensional_of_axiomsA1ToA7
      poincarePairing := fun {_X _d} hX i ↦ T.coordinatePoincarePairing hX (ell hX) i
      poincarePairing_apply := by
        intro X d hX i a b
        simpa only [hi, hp] using T.poincarePairing_apply hX i 0 a b
      poincarePairing_bijective := by
        intro X d hX i
        simpa only [hp] using T.poincarePairing_bijective_of_axiomsA1ToA7 hX i 0
      pushforward_mem := fun {_X _Y _d _e} hX hY f i a ↦
        by
          simp only [hi, hp]
          rw [hpushforward_eq hX hY f]
          exact T.pushforward_mem_of_axiomsA1ToA7 hX hY f i 0 a
      pushforward_spec := by
        intro X Y d e hX hY f a b
        simp only [hi, hp]
        rw [hpushforward_eq hX hY f]
        exact T.pushforward_spec_gradedPullback hX hY f a b
      kunnethMap := T.kunnethMap
      kunnethMap_tmul := T.kunnethMap_tmul_gradedPullback
      kunnethMap_mem := fun _X _Y _p _q a b ↦ T.kunnethMap_mem a b
      kunnethMap_fixedTwists := T.kunnethMap_fixedTwists_of_axiomsA1ToA7
      integral_kunnethMap_tmul := by
        intro X Y d e hX hY a b
        simpa only [hi] using integral_kunnethMap_tmul_of_axiomsA1ToA7 T X Y hX hY a b
      cyclePushforward_mem := T.cyclePushforward_mem_of_axiomsA1ToA7 C hC hCgrade
      cycleClass_pullback := by
        intro X Y f beta
        simpa only [gradedPullback_apply] using hnatural f beta
      cycleClass_pushforward := by
        intro X Y d e hX hY f alpha
        simp only [hi, hp]
        rw [hpushforward_eq hX hY f]
        exact hpush hX hY f alpha
      cycleClass_mul := by
        intro X alpha beta
        exact hmul X alpha beta
      point_normalization := by simpa only [hi] using hpoint }

/-- Classical entry consuming independent external Chow/Cartier data. Its
cycle class is reconstructed from `data.gamma`, and its pullback, product, and
unit laws follow from the external laws. Pushforward compatibility belongs to
the separate trace/pushforward layer and is an explicit additional hypothesis;
there is no equality assumption with the old coordinate cycle class. -/
noncomputable def toSchemeClassicalTheoryOfExternalData [T.HasDiagonalClassRelation]
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    (ell : ∀ {X : V} {d : ℕ}, (hX : T.IsNonemptyEquidimensional X d) → T.ExternalTopTrace hX)
    (hpush : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) (a : CH X),
      T.coordinateCycleClass data.gamma Y (cyclePushforward f a) =
        T.pushforward hX hY f (T.coordinateCycleClass data.gamma X a))
    (hell : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
      T.ExternalTopTraceCoordinates hX (ell hX))
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward)) :
    @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _ dimension product fst snd point
      H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
      cyclePullback cyclePushforward :=
  T.toSchemeClassicalTheoryWithCycleClass C data.gamma ell
    (T.coordinateCycleClass_pullback data.gamma data.natural)
    (T.coordinateCycleClass_mul data.gamma data.multiplicative) hpush
    (by rw [T.coordinateCycleClass_one data.gamma data.unital]; exact T.pointIntegral_one)
    hell hC hCgrade

/-- The new classical entry recovers the supplied external cycle classes on
 every degree, rather than keeping a parallel coordinate cycle map. -/
theorem toSchemeClassicalTheoryOfExternalData_twistedCycleClass [T.HasDiagonalClassRelation]
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    (ell : ∀ {X : V} {d : ℕ}, (hX : T.IsNonemptyEquidimensional X d) → T.ExternalTopTrace hX)
    (hpush : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) (a : CH X),
      T.coordinateCycleClass data.gamma Y (cyclePushforward f a) =
        T.pushforward hX hY f (T.coordinateCycleClass data.gamma X a))
    (hell : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
      T.ExternalTopTraceCoordinates hX (ell hX))
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (X : V) (i : ℤ) :
    letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
    (T.toSchemeClassicalTheoryOfExternalData C c1 data ell hpush hell hC hCgrade).twistedCycleClass X i = data.gamma X i := by
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  ext a
  apply (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i).injective
  change Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i
    ((Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact T.coordinateCycleClass_homogeneous data.gamma X i a

/-- The classical output retains the actual Cartier first Chern class from
the supplied external Chow data, on the canonical Picard group. -/
theorem toSchemeClassicalTheoryOfExternalData_cartier [T.HasDiagonalClassRelation]
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    (ell : ∀ {X : V} {d : ℕ}, (hX : T.IsNonemptyEquidimensional X d) → T.ExternalTopTrace hX)
    (hpush : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) (a : CH X),
      T.coordinateCycleClass data.gamma Y (cyclePushforward f a) =
        T.pushforward hX hY f (T.coordinateCycleClass data.gamma X a))
    (hell : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
      T.ExternalTopTraceCoordinates hX (ell hX))
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    {Y X : V} (i : Y ⟶ X)
    (hi : AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left)
    (z : CHgrade X 1)
    (hz : (z : CH X) = cyclePushforward i (1 : CHgrade Y 0)) :
    letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
    (T.toSchemeClassicalTheoryOfExternalData C c1 data ell hpush hell hC hCgrade).twistedCycleClass X 1 z =
      c1 X (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi) := by
  rw [T.toSchemeClassicalTheoryOfExternalData_twistedCycleClass C c1 data ell hpush hell hC hCgrade]
  exact data.cartier i hi z hz

/-- The external trace of the new classical entry is exactly the zero extension
of the supplied top trace; this computation does not use a uniqueness choice. -/
theorem toSchemeClassicalTheoryOfExternalData_twistedIntegral [T.HasDiagonalClassRelation]
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    (ell : ∀ {X : V} {d : ℕ}, (hX : T.IsNonemptyEquidimensional X d) → T.ExternalTopTrace hX)
    (hpush : ∀ {X Y : V} {d e : ℕ}
      (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) (a : CH X),
      T.coordinateCycleClass data.gamma Y (cyclePushforward f a) =
        T.pushforward hX hY f (T.coordinateCycleClass data.gamma X a))
    (hell : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
      T.ExternalTopTraceCoordinates hX (ell hX))
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
    (T.toSchemeClassicalTheoryOfExternalData C c1 data ell hpush hell hC hCgrade).twistedIntegral hX =
        extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d (ell hX) := by
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  apply LinearMap.ext
  intro a
  change extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d (ell hX)
    ((Tate.trivialization T.tateLine_rank (H X) d).symm
      (Tate.trivialization T.tateLine_rank (H X) d a)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Compatibility entry for the legacy coordinate data, sharing the same
classical output constructor with the independent external-data entry. -/
noncomputable def toSchemeClassicalTheoryOfDiagonalClassRelation [T.HasDiagonalClassRelation]
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  :
    @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _ dimension product fst snd point
      H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
      cyclePullback cyclePushforward :=
  T.toSchemeClassicalTheoryWithCycleClass C T.coordinateTwistedCycleClass T.twistedTopIntegral
    (by
      intro X Y f a
      simpa only [T.coordinateCycleClass_eq T.coordinateTwistedCycleClass (fun _ _ _ ↦ rfl)]
        using T.cycleClass_pullback f a)
    (by simpa only [T.coordinateCycleClass_eq T.coordinateTwistedCycleClass (fun _ _ _ ↦ rfl)]
      using T.cycleClass_mul)
    (by
      intro X Y d e hX hY f a
      simpa only [T.coordinateCycleClass_eq T.coordinateTwistedCycleClass (fun _ _ _ ↦ rfl)]
        using cycleClass_pushforward_of_axiomsA1ToA8 T C hC hCgrade hCdiagonal hA8 hX hY f a)
    (by simpa only [T.coordinateCycleClass_eq T.coordinateTwistedCycleClass (fun _ _ _ ↦ rfl)]
      using T.point_normalization)
    (fun _ ↦ rfl) hC hCgrade

/-- A geometric pre-Weil theory determines a classical theory.  The balanced
relation is derived from the actual diagonal, Cartier first Chern classes and
blowup injectivity; normalization at the Chow unit is supplied separately. -/
noncomputable def toSchemeClassicalTheory
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  :
    @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _ dimension product fst snd point
      H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
      cyclePullback cyclePushforward := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  exact T.toSchemeClassicalTheoryOfDiagonalClassRelation C hC hCgrade hCdiagonal hA8

/-- The conversion retains the geometric realization functor. -/
theorem toSchemeClassicalTheory_scheme
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  :
  (@SchemeClassicalTheory.scheme k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) = T.scheme := rfl

/-- The conversion retains the cycle-class homomorphism. -/
theorem toSchemeClassicalTheory_cycleClass
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  (X : V) :
  (@SchemeClassicalTheory.cycleClass k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) X = T.cycleClass X :=
  congrFun (T.coordinateCycleClass_eq T.coordinateTwistedCycleClass (fun _ _ _ ↦ rfl)) X

/-- The conversion retains the geometric nonempty-equidimensional predicate. -/
theorem toSchemeClassicalTheory_isNonemptyEquidimensional
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  {X : V} {d : ℕ} :
  (@SchemeClassicalTheory.IsNonemptyEquidimensional k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) X d ↔
      T.IsNonemptyEquidimensional X d := Iff.rfl

/-- The conversion retains the zero-extended trace. -/
theorem toSchemeClassicalTheory_integral
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8) 
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
  (@SchemeClassicalTheory.integral k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8))
        ((T.toSchemeClassicalTheory_isNonemptyEquidimensional C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8).mpr hX) =
      T.integral hX :=
  T.coordinateIntegral_eq hX (T.twistedTopIntegral hX) rfl

/-- The conversion retains the Poincaré-duality pushforward. -/
theorem toSchemeClassicalTheory_pushforward
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8) 
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) :
  (@SchemeClassicalTheory.pushforward k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8))
        ((T.toSchemeClassicalTheory_isNonemptyEquidimensional C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8).mpr hX)
        ((T.toSchemeClassicalTheory_isNonemptyEquidimensional C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8).mpr hY) f =
      T.pushforward hX hY f := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  letI : ∀ X, GradedAlgebra (T.Hgrade X) := T.gradedAlgebraHgrade
  have hi {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
      T.coordinateIntegral hX (T.twistedTopIntegral hX) = T.integral hX :=
    T.coordinateIntegral_eq hX (T.twistedTopIntegral hX) rfl
  have hp {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ) :
      T.coordinatePoincarePairing hX (T.twistedTopIntegral hX) i = T.poincarePairing hX i 0 :=
    T.coordinatePoincarePairing_eq hX (T.twistedTopIntegral hX) rfl i
  change WeilCohomology.poincarePushforward T.Hgrade T.Hgrade_isInternal
      T.IsNonemptyEquidimensional T.gradedPullback
      (fun hX ↦ T.coordinateIntegral hX (T.twistedTopIntegral hX))
      (fun hX i ↦ T.coordinatePoincarePairing hX (T.twistedTopIntegral hX) i) _
      hX hY f = T.pushforward hX hY f
  simp only [hi, hp]
  change WeilCohomology.poincarePushforward T.Hgrade T.Hgrade_isInternal
      T.IsNonemptyEquidimensional T.gradedPullback T.integral
      (fun {_X _d} hX i ↦ T.poincarePairing hX i 0)
      (fun {_X _d} hX i ↦ T.poincarePairing_bijective_of_axiomsA1ToA7 hX i 0)
      hX hY f = T.pushforward hX hY f
  apply WeilCohomology.poincarePushforward_eq_of_adjoint
    T.Hgrade T.Hgrade_isInternal T.IsNonemptyEquidimensional T.gradedPullback
    T.integral
    (fun {_X _d} hX i ↦ T.poincarePairing hX i 0)
    (fun {_X _d} hX i u v ↦ T.poincarePairing_apply hX i 0 u v)
    (fun {_X _d} hX i ↦ T.poincarePairing_bijective_of_axiomsA1ToA7 hX i 0)
    (fun {_X _Y _d _e} hX hY f ↦ T.pushforward hX hY f)
    (fun {_X _Y _d _e} hX hY f i a ↦
      T.pushforward_mem_of_axiomsA1ToA7 hX hY f i 0 a)
    (fun {_X _Y _d _e} hX hY f a b ↦
      T.pushforward_spec_gradedPullback hX hY f a b)
    hX hY f

/-- The conversion retains the Künneth map. -/
theorem toSchemeClassicalTheory_kunnethMap
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  (X Y : V) :
  (@SchemeClassicalTheory.kunnethMap k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) X Y = T.kunnethMap X Y := rfl

/-- Degree-zero pullback in the converted theory is the original restricted pullback. -/
theorem toSchemeClassicalTheory_degreeZeroPullback
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8) 
    {X Y : V} (f : X ⟶ Y) (a : T.Hgrade Y (0)) :
  (@SchemeClassicalTheory.degreeZeroPullback k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) f a =
      T.pullbackGrade f 0 a := rfl

/-- A scheme pre-Weil theory with geometric diagonal/Chern data and (A8)
is a Weil theory. -/
theorem isWeil_of_axiomsA1ToA8 
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (hCartier : T.HasGeometricCartierFirstChern c1)
    (hA1 : T.HasGeometricClopenInjectivity)
    (hA4 : T.HasGeometricCartierVanishing c1)
    (hA7 : T.HasGeometricBlowupInjectivity)
    (hpointUnit : T.cycleClass point (1 : CH point) = 1)
    (hC : C.RespectsOperations cyclePullback cyclePushforward)
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8)  :
  (@SchemeClassicalTheory.IsWeil k _ F _ _ TateLine _ _ V _ dimension product fst snd point
    H CH _ _ _ T.Hgrade CHgrade T.gradedAlgebraHgrade inferInstance
    cyclePullback cyclePushforward (T.toSchemeClassicalTheory C c1 hCartier hA1 hA4 hA7 hpointUnit hC hCgrade hCdiagonal hA8)) := by
  letI : T.HasDiagonalClassRelation :=
    T.hasDiagonalClassRelation_of_geometricDiagonal C c1 hCartier hA1 hA4 hA7
      hC hCgrade hCdiagonal hpointUnit
  sorry

end WeilCohomology.SchemePreWeilTheory
