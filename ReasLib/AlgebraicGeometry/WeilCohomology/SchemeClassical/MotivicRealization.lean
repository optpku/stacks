module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.CategoryTheory.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.ChowMotive.Twist
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Functor
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.SchemeEvaluation
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry.Correspondence
open GradedObject.Monoidal

/-- The Chow motive of the smooth projective scheme represented by `X`. -/
public def motive
    {k : Type u} [Field k]
    {F : Type v} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {H : V → Type v} {CH : V → Type y}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
    {Hgrade : ∀ X, ℤ → Submodule F (H X)}
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) :
    Idempotents.Karoubi (GradedCategory k) :=
  @ChowMotive.h k _ (T.scheme.obj X) (T.smooth X) (T.projective X)

/-- The scheme represented by `T.motive X` is `T.scheme.obj X`. -/
public theorem motive_scheme
    {k : Type u} [Field k]
    {F : Type v} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {H : V → Type v} {CH : V → Type y}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
    {Hgrade : ∀ X, ℤ → Submodule F (H X)}
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) :
    (T.motive X).X.1.scheme = T.scheme.obj X := rfl

section CorrespondenceAction

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type v} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

local instance actionFiniteType (X : V) : LocallyOfFiniteType (T.scheme.obj X).hom :=
  (T.projective X).isProper.toLocallyOfFiniteType

local instance actionIntegralGroup (X Y : V) (r : ℤ) :
    AddCommGroup (Integral (T.scheme.obj X) (T.scheme.obj Y) r) :=
  BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) CategoryTheory.Limits.prod.snd r

local instance actionRatModule (X Y : V) : Module ℚ (H X →ₗ[F] H Y) :=
  Module.compHom (H X →ₗ[F] H Y) (algebraMap ℚ F)

/-- The specified operational comparison, evaluated on the fundamental cycle.
This is the map whose unique inverse recovers a cycle from a correspondence. -/
def operationalCapHom (X : V) (d : ℕ) (i : ℤ) :
    CHgrade X i →+ RelativeChow (fun _ ↦ 0) (T.scheme.obj X) ((d : ℤ) - i) :=
  { toFun := fun a ↦ SchemeChowComparison.capFundamental (T.scheme.obj X) d i
      (T.chowComparison.operational X i a)
    map_zero' := by simp only [SchemeChowComparison.capFundamental, map_zero]; rfl
    map_add' := by intros; simp only [SchemeChowComparison.capFundamental, map_add]; rfl }

/-- The cap map bundled in one module category, using canonical universe lifts. -/
def operationalCapModuleHom (X : V) (d : ℕ) (i : ℤ) :
    ModuleCat.of ℤ (ULift.{u} (CHgrade X i)) ⟶
      ModuleCat.of ℤ (ULift.{y}
        (RelativeChow (fun _ ↦ 0) (T.scheme.obj X) ((d : ℤ) - i))) :=
  ModuleCat.ofHom
    { toFun := fun a ↦ ⟨T.operationalCapHom X d i a.down⟩
      map_add' := by intros; apply ULift.ext; exact map_add _ _ _
      map_smul' := by intros; apply ULift.ext; exact map_zsmul _ _ _ }


/-- Smooth Chow duality in a fixed codimension. Only the displayed cap map is
inverted; no representative scheme or unspecified isomorphism is selected. -/
theorem operationalCap_isIso {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (i : ℤ) :
    IsIso (T.operationalCapModuleHom X d i) := sorry

/-- Evaluate an integral bivariant correspondence on `[Y]`, then transport the
result across the specified geometric product comparison. -/
def correspondenceCap (X Y : V) (e : ℕ) (r : ℤ) :
    Integral (T.scheme.obj X) (T.scheme.obj Y) r →+
      RelativeChow (fun _ ↦ 0) (T.scheme.obj (product X Y)) ((e : ℤ) - r) := by
  let evaluate : Integral (T.scheme.obj X) (T.scheme.obj Y) r →+
      RelativeChow (fun _ ↦ 0) (T.scheme.obj X ⨯ T.scheme.obj Y) ((e : ℤ) - r) :=
    { toFun := fun c ↦ c.cap (𝟙 (T.scheme.obj X ⨯ T.scheme.obj Y))
        CategoryTheory.Limits.prod.snd (𝟙 (T.scheme.obj Y))
        CategoryTheory.IsPullback.of_id_fst e
        (RelativeChow.fundamentalClass (fun _ ↦ 0) (T.scheme.obj Y) e)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact (ChowGroup.map (fun _ ↦ 0) _ _ (T.schemeProduct X Y).inv _).comp evaluate

/-- Codimension of the class corresponding to a degree-`r` correspondence. -/
theorem correspondenceCap_degree (d e : ℕ) (r : ℤ) :
    (e : ℤ) - r = ((d + e : ℕ) : ℤ) - ((d : ℤ) + r) := by omega

/-- The cycle of an integral correspondence, obtained using the unique inverse
of the specified cap-with-fundamental-class map (the D1 inverse convention). -/
def integralCorrespondenceClass {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r : ℤ) :
    Integral (T.scheme.obj X) (T.scheme.obj Y) r →+
      CHgrade (product X Y) ((d : ℤ) + r) := by
  letI := T.operationalCap_isIso (T.product_isNonemptyEquidimensional hX hY)
    ((d : ℤ) + r)
  let inverse : RelativeChow (fun _ ↦ 0) (T.scheme.obj (product X Y))
      (((d + e : ℕ) : ℤ) - ((d : ℤ) + r)) →+ CHgrade (product X Y) ((d : ℤ) + r) :=
    { toFun := fun b ↦ ((CategoryTheory.inv
        (T.operationalCapModuleHom (product X Y) (d + e) ((d : ℤ) + r))).hom ⟨b⟩).down
      map_zero' := by
        change ((CategoryTheory.inv (T.operationalCapModuleHom (product X Y) (d + e)
          ((d : ℤ) + r))).hom 0).down = 0
        rw [map_zero]; rfl
      map_add' := by
        intro a b
        change ((CategoryTheory.inv (T.operationalCapModuleHom (product X Y) (d + e)
          ((d : ℤ) + r))).hom (ULift.up a + ULift.up b)).down = _
        rw [map_add]; rfl }
  exact inverse.comp
    ((RelativeChow.castDegree (fun _ ↦ 0) (correspondenceCap_degree d e r)).comp
      (T.correspondenceCap X Y e r))

/-- Integral correspondences act by `pr₂,* (γ(c) ∪ pr₁* a)`.
Pushforward is the canonical Poincaré transpose supplied by the theory. -/
def integralCorrespondenceAction {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r : ℤ) :
    Integral (T.scheme.obj X) (T.scheme.obj Y) r →+
      (H X →ₗ[F] H Y) where
  toFun c := (T.pushforward (T.product_isNonemptyEquidimensional hX hY) hY (snd X Y)).comp
    (((LinearMap.mul F (H (product X Y)))
      (T.cycleClass (product X Y) (T.integralCorrespondenceClass hX hY r c))).comp
        (T.pullback (fst X Y)).toLinearMap)
  map_zero' := by
    ext a
    simp
  map_add' := by
    intro c c'
    ext a
    simp

/-- Coordinate external push-pull on an integral correspondence. The class
and pushforward here are the existing externally twisted operations of `T`.
Intermediate dimension twists are decoded and re-encoded in the same chosen
coordinates; the source and target external indices are arbitrary `m,n`. -/
def coordinateIntegralPushPull {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (m n : ℤ)
    (c : Integral (T.scheme.obj X) (T.scheme.obj Y) (n - m))
    (a : T.twistedCohomology X m) : T.twistedCohomology Y n :=
  (Tate.trivialization T.tateLine_rank (H Y) n).symm
    (Tate.trivialization T.tateLine_rank (H Y) e
      (T.twistedPushforward (T.product_isNonemptyEquidimensional hX hY) hY (snd X Y)
        ((Tate.trivialization T.tateLine_rank (H (product X Y)) (d + e)).symm
          (((Tate.trivialization T.tateLine_rank
              (Hgrade (product X Y) (2 * ((d : ℤ) + (n - m))))
              ((d : ℤ) + (n - m)))
              (T.twistedCycleClass (product X Y) ((d : ℤ) + (n - m))
                (T.integralCorrespondenceClass hX hY (n - m) c))).1 *
            T.pullback (fst X Y) (Tate.trivialization T.tateLine_rank (H X) m a)))))

/-- The external formula uses exactly the same coordinate push-pull as the
integral H action. This is a coordinate comparison, not canonical naturality. -/
theorem coordinateIntegralPushPull_eq {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (m n : ℤ)
    (c : Integral (T.scheme.obj X) (T.scheme.obj Y) (n - m))
    (a : T.twistedCohomology X m) :
    coordinateIntegralPushPull T hX hY m n c a =
      Tate.map T.tateLine_rank (T.integralCorrespondenceAction hX hY (n - m) c) m n a := by
  simp [coordinateIntegralPushPull, twistedPushforward, twistedCycleClass,
    Tate.map, integralCorrespondenceAction, LinearMap.comp_apply]
  change (Tate.trivialization T.tateLine_rank (H Y) e)
    ((Tate.trivialization T.tateLine_rank (H Y) e).symm
      ((T.pushforward (T.product_isNonemptyEquidimensional hX hY) hY (snd X Y))
        ((Tate.trivialization T.tateLine_rank (H (product X Y)) (d + e))
          ((Tate.trivialization T.tateLine_rank (H (product X Y)) (d + e)).symm _)))) = _
  simp only [LinearEquiv.apply_symm_apply]

/-- Canonical rational extension of the integral correspondence action.
Every rational correspondence is accepted, not just rationalized integral ones. -/
def rationalCorrespondenceAction {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r : ℤ) :
    Rational (T.scheme.obj X) (T.scheme.obj Y) r →ₗ[ℚ]
      (H X →ₗ[F] H Y) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℚ _
    (T.integralCorrespondenceAction hX hY r).toIntLinearMap)

open scoped TensorProduct in
/-- Pure tensors act by the prescribed scalar multiple of the push-pull formula. -/
theorem rationalCorrespondenceAction_tmul {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r : ℤ) (q : ℚ)
    (c : Integral (T.scheme.obj X) (T.scheme.obj Y) r) :
    T.rationalCorrespondenceAction hX hY r (q ⊗ₜ[ℤ] c) =
      q • T.integralCorrespondenceAction hX hY r c := by
  simp [rationalCorrespondenceAction]

/-- The integral push-pull formula has the expected cohomological degree. -/
theorem integralCorrespondenceAction_mem {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r i : ℤ)
    (c : Integral (T.scheme.obj X) (T.scheme.obj Y) r) (a : Hgrade X i) :
    T.integralCorrespondenceAction hX hY r c a ∈ Hgrade Y (i + 2 * r) := by
  have hc := T.cycleClass_mem (product X Y) ((d : ℤ) + r)
    (T.integralCorrespondenceClass hX hY r c)
  have ha := (T.pullback (fst X Y)).map_mem a.2
  have hm := SetLike.GradedMul.mul_mem hc ha
  have hp := T.pushforward_mem (T.product_isNonemptyEquidimensional hX hY) hY
    (snd X Y) (2 * ((d : ℤ) + r) + i) ⟨_, hm⟩
  have hdegree : (2 * ((d : ℤ) + r) + i) + 2 * ((e : ℤ) - (d + e : ℕ)) =
      i + 2 * r := by push_cast; ring
  rw [hdegree] at hp
  exact hp

/-- A degree-`r` correspondence shifts cohomological degree by `2r`. -/
theorem rationalCorrespondenceAction_mem {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (r i : ℤ)
    (c : Rational (T.scheme.obj X) (T.scheme.obj Y) r) (a : Hgrade X i) :
    T.rationalCorrespondenceAction hX hY r c a ∈ Hgrade Y (i + 2 * r) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul q c =>
      rw [T.rationalCorrespondenceAction_tmul]
      exact (Hgrade Y (i + 2 * r)).smul_mem (q : F)
        (T.integralCorrespondenceAction_mem hX hY r i c a)
  | add c c' hc hc' =>
      simpa only [map_add, LinearMap.add_apply] using (Hgrade Y (i + 2 * r)).add_mem hc hc'


/-- Degree arithmetic for the realization of integral Tate indices. -/
theorem rationalAction_twistDegree (i m n : ℤ) :
    (i + 2 * m) + 2 * (n - m) = i + 2 * n := by ring

/-- On Tate coordinates, a correspondence of degree `n-m` preserves the
realization grading: the degree-`i` part of `(X,m)` is `H^(i+2m)(X)`. -/
def gradedCorrespondenceAction {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (m n i : ℤ)
    (c : Rational (T.scheme.obj X) (T.scheme.obj Y) (n - m)) :
    Hgrade X (i + 2 * m) →ₗ[F] Hgrade Y (i + 2 * n) where
  toFun a := ⟨T.rationalCorrespondenceAction hX hY (n - m) c a, by
    simpa only [rationalAction_twistDegree] using
      T.rationalCorrespondenceAction_mem hX hY (n - m) (i + 2 * m) c a⟩
  map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
  map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _

/-- The degreewise action has the same underlying push-pull formula. -/
theorem gradedCorrespondenceAction_apply {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (m n i : ℤ)
    (c : Rational (T.scheme.obj X) (T.scheme.obj Y) (n - m))
    (a : Hgrade X (i + 2 * m)) :
    (T.gradedCorrespondenceAction hX hY m n i c a).1 =
      T.rationalCorrespondenceAction hX hY (n - m) c a := rfl

/-- The diagonal correspondence acts as the identity. -/
theorem rationalCorrespondenceAction_id {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) :
    letI := T.smooth X
    letI := T.projective X
    T.rationalCorrespondenceAction hX hX 0 (Correspondence.rationalGraph (𝟙 (T.scheme.obj X))) =
      LinearMap.id := sorry

/-- Composition of arbitrary rational correspondences acts by composition. -/
theorem rationalCorrespondenceAction_comp {X Y Z : V} {d e f : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e)
    (hZ : T.IsNonemptyEquidimensional Z f) (r s : ℤ)
    (c : Rational (T.scheme.obj X) (T.scheme.obj Y) r)
    (c' : Rational (T.scheme.obj Y) (T.scheme.obj Z) s) :
    letI := T.projective Y
    T.rationalCorrespondenceAction hX hZ (r + s)
        (Correspondence.composition _ _ _ r s c c') =
      (T.rationalCorrespondenceAction hY hZ s c').comp
        (T.rationalCorrespondenceAction hX hY r c) := sorry

/-- Changing the displayed correspondence degree does not change the total action. -/
theorem rationalCorrespondenceAction_castDegree {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) {r s : ℤ} (h : r = s)
    (c : Rational (T.scheme.obj X) (T.scheme.obj Y) r) :
    T.rationalCorrespondenceAction hX hY s (Correspondence.castDegree h c) =
      T.rationalCorrespondenceAction hX hY r c := by
  cases h
  congr 1
  induction c using TensorProduct.induction_on with
  | zero => exact (Correspondence.castDegree rfl).map_zero
  | tmul a c => simp [Correspondence.castDegree, BivariantClass.Nonnegative.castGrading]
  | add c c' hc hc' => simp only [map_add, hc, hc']

/-- A specified represented nonempty equidimensional scheme with a Tate index.
This is the domain of the action before descent to all smooth projective schemes;
no representative is chosen for an arbitrary scheme. -/
structure EquidimensionalTwist where
  variety : V
  dim : ℕ
  equidimensional : T.IsNonemptyEquidimensional variety dim
  twist : ℤ

/-- Forget the specified representation and dimension, retaining its graded scheme. -/
def equidimensionalTwistObject (X : T.EquidimensionalTwist) : GradedCategory k :=
  @GradedCategory.ofScheme k _ (T.scheme.obj X.variety)
    (T.smooth X.variety) (T.projective X.variety) X.twist

/-- All rational correspondences between the specified equidimensional objects,
with the usual degree difference, identity and composition. -/
abbrev EquidimensionalCorrespondences :=
  InducedCategory (GradedCategory k) T.equidimensionalTwistObject

/-! The following interface is the all-dimensional realization.  Its component
 data are indexed by the actual clopen dimension strata of an arbitrary object
 of `GradedCategory`; no representative of that object in `V` is selected. -/

/-- Component data for an H-realization on every smooth projective graded
scheme. `blockAction` is the action on the actual dimension blocks supplied by
`Strata.block`. -/
structure GradedHRealizationData (k : Type u) [Field k]
    (F : Type v) [Field F] where
  component : ∀ X : GradedCategory k, Strata.Index X.1.scheme → ℤ → ModuleCat.{v} F
  blockAction : ∀ {X Y : GradedCategory k}
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ),
    Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b)
      (Y.2 - X.2) → (component X a i ⟶ component Y b i)

namespace GradedHRealizationData

variable (D : GradedHRealizationData k F)

/-- The finite direct sum of all dimension-stratum H components. -/
def object (D : GradedHRealizationData k F) (X : GradedCategory k) (i : ℤ) : ModuleCat F :=
  ModuleCat.of F (DirectSum (Strata.Index X.1.scheme) (fun a : Strata.Index X.1.scheme ↦
    ((D.component X a i) : Type v)))

/-- Assemble the matrix of stratum maps. Each entry first restricts the
correspondence with the canonical `Strata.block`; the target direct sum then
reassembles the resulting blocks. -/
def gradedHActionMap (D : GradedHRealizationData k F)
    {X Y : GradedCategory k} (c : X ⟶ Y) (i : ℤ) :
    D.object X i ⟶ D.object Y i := by
  classical
  letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
  let f : ∀ a : Strata.Index X.1.scheme,
      ((D.component X a i) : Type v) →ₗ[F] (D.object Y i) := fun a ↦
    ∑ b : Strata.Index Y.1.scheme,
      (DirectSum.lof F (Strata.Index Y.1.scheme)
        (fun b : Strata.Index Y.1.scheme ↦
          ((D.component Y b i) : Type v)) b).comp
        (D.blockAction a b i
          (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c)).hom
  exact ModuleCat.ofHom (DirectSum.toModule F (Strata.Index X.1.scheme)
    (DirectSum (Strata.Index Y.1.scheme) (fun b : Strata.Index Y.1.scheme ↦
      ((D.component Y b i) : Type v))) f)

/-- Coherence conditions for the assembled block maps. They are propositions
about supplied maps, so no data is obtained by choice from an existence claim. -/
structure Coherent (D : GradedHRealizationData k F) where
  map_id : ∀ (X : GradedCategory k) (i : ℤ),
    D.gradedHActionMap (𝟙 X) i = 𝟙 (D.object X i)
  map_comp : ∀ {X Y Z : GradedCategory k}
    (c : X ⟶ Y) (c' : Y ⟶ Z) (i : ℤ),
    D.gradedHActionMap (c ≫ c') i =
      D.gradedHActionMap c i ≫ D.gradedHActionMap c' i

@[simp] theorem object_eq (X : GradedCategory k) (i : ℤ) :
    D.object X i = ModuleCat.of F (DirectSum (Strata.Index X.1.scheme) (fun a : Strata.Index X.1.scheme ↦
      ((D.component X a i) : Type v)) ) := rfl

theorem block_assemble {X Y : GradedCategory k} (r : ℤ)
    (c : Rational X.1.scheme Y.1.scheme r) :
    Strata.assemble X.1.scheme Y.1.scheme r
      (Strata.matrix X.1.scheme Y.1.scheme r c) = c :=
  Strata.assemble_matrix X.1.scheme Y.1.scheme r c

theorem assemble_block {X Y : GradedCategory k} (r : ℤ)
    (c : ∀ a : Strata.Index X.1.scheme, ∀ b : Strata.Index Y.1.scheme,
      Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) r) :
    Strata.matrix X.1.scheme Y.1.scheme r
      (Strata.assemble X.1.scheme Y.1.scheme r c) = c :=
  Strata.matrix_assemble X.1.scheme Y.1.scheme r c

theorem block_assemble_empty_source {X Y : GradedCategory k}
    [IsEmpty X.1.scheme.left] (r : ℤ)
    (c : Rational X.1.scheme Y.1.scheme r) : c = 0 := by
  exact Strata.eq_zero_empty_source X.1.scheme Y.1.scheme r c

theorem block_assemble_empty_target {X Y : GradedCategory k}
    [IsEmpty Y.1.scheme.left] (r : ℤ)
    (c : Rational X.1.scheme Y.1.scheme r) : c = 0 := by
  exact Strata.eq_zero_empty_target X.1.scheme Y.1.scheme r c

/-- The all-dimensional H action on the full graded correspondence category. -/
def functor (hD : Coherent D) : GradedCategory k ⥤ GradedObject ℤ (ModuleCat F) where
  obj X i := D.object X i
  map c i := D.gradedHActionMap c i
  map_id := by
    intro X
    funext i
    exact hD.map_id X i
  map_comp := by
    intro X Y Z c c'
    funext i
    exact hD.map_comp c c' i

theorem map_id (hD : Coherent D) (X : GradedCategory k) (i : ℤ) :
    (D.functor hD).map (𝟙 X) i = 𝟙 (D.functor hD).obj X i :=
  hD.map_id X i

theorem map_comp (hD : Coherent D) {X Y Z : GradedCategory k}
    (c : X ⟶ Y) (c' : Y ⟶ Z) (i : ℤ) :
    (D.functor hD).map (c ≫ c') i =
      (D.functor hD).map c i ≫ (D.functor hD).map c' i :=
  hD.map_comp c c' i

theorem object_isZero_of_empty (X : GradedCategory k) (i : ℤ)
    [IsEmpty X.1.scheme.left] : IsZero (D.object X i) := by
  letI : Subsingleton (DirectSum (Strata.Index X.1.scheme) (fun a : Strata.Index X.1.scheme ↦
      ((D.component X a i) : Type v))) := ⟨by
    intro a b
    apply DFinsupp.ext
    intro d
    exact isEmptyElim d⟩
  change IsZero (ModuleCat.of F (DirectSum (Strata.Index X.1.scheme)
    (fun a : Strata.Index X.1.scheme ↦ ((D.component X a i) : Type v))))
  exact ModuleCat.isZero_of_subsingleton _

theorem map_eq_zero_of_empty_source (hD : Coherent D)
    {X Y : GradedCategory k} [IsEmpty X.1.scheme.left] (c : X ⟶ Y) (i : ℤ) :
    (D.functor hD).map c i = 0 := by
  letI : Subsingleton (DirectSum (Strata.Index X.1.scheme) (fun a : Strata.Index X.1.scheme ↦
      ((D.component X a i) : Type v))) := ⟨by
    intro a b
    apply DFinsupp.ext
    intro d
    exact isEmptyElim d⟩
  letI : Subsingleton ((D.object X i : ModuleCat F) : Type v) :=
    inferInstanceAs (Subsingleton (DirectSum (Strata.Index X.1.scheme)
      (fun a : Strata.Index X.1.scheme ↦ ((D.component X a i) : Type v))))
  change D.gradedHActionMap c i = 0
  apply ModuleCat.hom_ext
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx]
  simp only [map_zero]

theorem map_eq_zero_of_empty_target (hD : Coherent D)
    {X Y : GradedCategory k} [IsEmpty Y.1.scheme.left] (c : X ⟶ Y) (i : ℤ) :
    (D.functor hD).map c i = 0 := by
  letI : Subsingleton (DirectSum (Strata.Index Y.1.scheme) (fun b : Strata.Index Y.1.scheme ↦
      ((D.component Y b i) : Type v))) := ⟨by
    intro a b
    apply DFinsupp.ext
    intro d
    exact isEmptyElim d⟩
  letI : Subsingleton ((D.object Y i : ModuleCat F) : Type v) :=
    inferInstanceAs (Subsingleton (DirectSum (Strata.Index Y.1.scheme)
      (fun b : Strata.Index Y.1.scheme ↦ ((D.component Y b i) : Type v))))
  change D.gradedHActionMap c i = 0
  apply ModuleCat.hom_ext
  ext x
  exact Subsingleton.elim _ _

/-! The same concrete projector-range construction is available for an
arbitrary all-dimensional `H` realization.  Keeping these declarations next
to `Coherent.functor` makes the Karoubi extension and its evaluation map part
of the common H interface, rather than requiring each presentation of H to
reimplement them. -/

/-- Extend the coherent all-dimensional H action to actual ranges of
projectors in the Karoubi envelope. -/
def projectorRealization (hD : Coherent D) :
    Idempotents.Karoubi (GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F) :=
  ChowMotive.projectorImageRealization (D.functor hD)

/-- Evaluation on the identity projector is the canonical inclusion of its
full range.  The inverse is the explicit identity-range map. -/
def projectorEvaluation (hD : Coherent D) :
    Idempotents.toKaroubi (GradedCategory k) ⋙ D.projectorRealization hD ≅
      D.functor hD :=
  ChowMotive.projectorImageRealizationToKaroubiIso (D.functor hD)

/-- The extended H action is restriction of the original block action. -/
theorem projectorRealization_map_apply (hD : Coherent D)
    {M N : Idempotents.Karoubi (GradedCategory k)} (f : M ⟶ N) (i : ℤ)
    (a : ChowMotive.projectorImage (D.functor hD) M i) :
    (((D.projectorRealization hD).map f i).hom a).1 =
      ((D.functor hD).map f.f i).hom a.1 := rfl

/-- Degreewise evaluation on an identity projector computes by forgetting the
range witness. -/
@[simp] theorem projectorEvaluation_apply (hD : Coherent D)
    (X : GradedCategory k) (i : ℤ)
    (a : ChowMotive.projectorImage (D.functor hD)
      ((Idempotents.toKaroubi (GradedCategory k)).obj X) i) :
    ((D.projectorEvaluation hD).hom.app X i).hom a = a.1 := rfl

/-- The inverse evaluation map inserts the canonical identity-range witness. -/
@[simp] theorem projectorEvaluation_inv_apply (hD : Coherent D)
    (X : GradedCategory k) (i : ℤ)
    (a : (D.functor hD).obj X i) :
    (((D.projectorEvaluation hD).inv.app X i).hom a).1 = a := rfl

/-- Evaluation intertwines every morphism of the graded correspondence
category. -/
theorem projectorEvaluation_naturality (hD : Coherent D)
    {X Y : GradedCategory k} (c : X ⟶ Y) (i : ℤ)
    (a : ChowMotive.projectorImage (D.functor hD)
      ((Idempotents.toKaroubi (GradedCategory k)).obj X) i) :
    ((D.projectorEvaluation hD).hom.app Y i).hom
        (((D.projectorRealization hD).map
          ((Idempotents.toKaroubi (GradedCategory k)).map c) i).hom a) =
      ((D.functor hD).map c i).hom
        (((D.projectorEvaluation hD).hom.app X i).hom a) :=
  congrArg (fun f ↦ (f i).hom a)
    ((D.projectorEvaluation hD).hom.naturality c)



/-- Attach the actual external Tate power indexed by the object's motivic
integer to every all-dimensional H object. -/
def externalTateObject (D : GradedHRealizationData k F)
    (TateLine : Type w) [AddCommGroup TateLine] [Module F TateLine]
    (X : GradedCategory k) (i : ℤ) : ModuleCat.{max v w} F :=
  ModuleCat.of F (Tate.Twist F TateLine (D.object X i) X.2)

/-- Map an all-dimensional H object together with its actual external Tate
power.  The first factor is assembled from `Strata.block`; the second is the
explicit comparison attached to the motivic indices. -/
def externalTateMap (D : GradedHRealizationData k F)
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {X Y : GradedCategory k}
    (transport : (X ⟶ Y) → Tate.Power F TateLine X.2 →ₗ[F] Tate.Power F TateLine Y.2)
    (c : X ⟶ Y) (i : ℤ) :
    externalTateObject D TateLine X i ⟶ externalTateObject D TateLine Y i :=
  ModuleCat.ofHom (TensorProduct.map (D.gradedHActionMap c i).hom (transport c))

/-- Explicit external Tate comparison data for the motivic indices of graded
objects.  The comparison maps are supplied as part of the structure, so no
basis, coordinate, inverse, or choice is hidden in this interface. -/
structure ExternalTateCoherent (D : GradedHRealizationData k F)
    (TateLine : Type w) [AddCommGroup TateLine] [Module F TateLine] where
  transport : ∀ {X Y : GradedCategory k}, (X ⟶ Y) →
    Tate.Power F TateLine X.2 →ₗ[F] Tate.Power F TateLine Y.2
  transport_id : ∀ (X : GradedCategory k),
    transport (𝟙 X) = LinearMap.id
  transport_comp : ∀ {X Y Z : GradedCategory k} (c : X ⟶ Y) (c' : Y ⟶ Z),
    transport (c ≫ c') = (transport c').comp (transport c)
  map_id : ∀ (X : GradedCategory k) (i : ℤ),
    externalTateMap D (transport := transport) (𝟙 X) i =
      𝟙 (externalTateObject D TateLine X i)
  map_comp : ∀ {X Y Z : GradedCategory k} (c : X ⟶ Y) (c' : Y ⟶ Z) (i : ℤ),
    externalTateMap D (transport := transport) (c ≫ c') i =
      externalTateMap D (transport := transport) c i ≫
        externalTateMap D (transport := transport) c' i

/-- The all-dimensional realization with the object's own actual Tate power. -/
def externalTateFunctor (D : GradedHRealizationData k F)
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : GradedHRealizationData.Coherent D)
    (hT : ExternalTateCoherent D TateLine) :
    GradedCategory k ⥤ GradedObject ℤ (ModuleCat.{max v w} F) where
  obj X i := externalTateObject D TateLine X i
  map c i := externalTateMap D (transport := hT.transport) c i
  map_id := by
    intro X
    funext i
    exact hT.map_id X i
  map_comp := by
    intro X Y Z c c'
    funext i
    exact hT.map_comp c c' i

@[simp] theorem externalTateMap_tmul
    (D : GradedHRealizationData k F)
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {X Y : GradedCategory k}
    (hT : ExternalTateCoherent D TateLine)
    (c : X ⟶ Y) (i : ℤ)
    (a : D.object X i) (t : Tate.Power F TateLine X.2) :
    (externalTateMap D (transport := hT.transport) c i).hom (a ⊗ₜ[F] t) =
      D.gradedHActionMap c i a ⊗ₜ[F] hT.transport c t := by
  rfl

/-- Projectors on the all-dimensional realization with actual external Tate
powers act on their concrete linear ranges as well. -/
def externalTateProjectorRealization
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : Coherent D) (hT : ExternalTateCoherent D TateLine) :
    Idempotents.Karoubi (GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat.{max v w} F) :=
  ChowMotive.projectorImageRealization (D.externalTateFunctor hD hT)

/-- Evaluation for the external Tate realization uses the same explicit full
range inclusion and inverse, with no trivialization of a Tate power. -/
def externalTateProjectorEvaluation
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : Coherent D) (hT : ExternalTateCoherent D TateLine) :
    Idempotents.toKaroubi (GradedCategory k) ⋙
      D.externalTateProjectorRealization hD hT ≅ D.externalTateFunctor hD hT :=
  ChowMotive.projectorImageRealizationToKaroubiIso (D.externalTateFunctor hD hT)

@[simp] theorem externalTateProjectorEvaluation_apply
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : Coherent D) (hT : ExternalTateCoherent D TateLine)
    (X : GradedCategory k) (i : ℤ)
    (a : ChowMotive.projectorImage (D.externalTateFunctor hD hT)
      ((Idempotents.toKaroubi (GradedCategory k)).obj X) i) :
    ((D.externalTateProjectorEvaluation hD hT).hom.app X i).hom a = a.1 := rfl

@[simp] theorem externalTateProjectorEvaluation_inv_apply
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : Coherent D) (hT : ExternalTateCoherent D TateLine)
    (X : GradedCategory k) (i : ℤ) (a : (D.externalTateFunctor hD hT).obj X i) :
    (((D.externalTateProjectorEvaluation hD hT).inv.app X i).hom a).1 = a := rfl

theorem externalTateProjectorRealization_map_apply
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    (hD : Coherent D) (hT : ExternalTateCoherent D TateLine)
    {M N : Idempotents.Karoubi (GradedCategory k)} (f : M ⟶ N) (i : ℤ)
    (a : ChowMotive.projectorImage (D.externalTateFunctor hD hT) M i) :
    (((D.externalTateProjectorRealization hD hT).map f i).hom a).1 =
      ((D.externalTateFunctor hD hT).map f.f i).hom a.1 := rfl

end GradedHRealizationData

/-- The actual push-pull action as a functor, for all rational correspondences
between specified nonempty equidimensional objects and arbitrary Tate indices.
Its degree `i` part at `(X,m)` is `H^(i+2m)(X)`. -/
def equidimensionalActionFunctor :
    T.EquidimensionalCorrespondences ⥤ GradedObject ℤ (ModuleCat.{v} F) where
  obj X i := ModuleCat.of F (Hgrade X.variety (i + 2 * X.twist))
  map {X Y} c i := ModuleCat.ofHom
    (T.gradedCorrespondenceAction X.equidimensional Y.equidimensional
      X.twist Y.twist i c.hom)
  map_id := by
    intro X
    letI := T.smooth X.variety
    letI := T.projective X.variety
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change T.rationalCorrespondenceAction X.equidimensional X.equidimensional
      (X.twist - X.twist)
      (Correspondence.castDegree (GradedCategory.degree_id X.twist)
        (Correspondence.rationalGraph (𝟙 (T.scheme.obj X.variety)))) a = a
    rw [T.rationalCorrespondenceAction_castDegree,
      T.rationalCorrespondenceAction_id]
    rfl
  map_comp := by
    intro X Y Z c c'
    letI := T.projective Y.variety
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change T.rationalCorrespondenceAction X.equidimensional Z.equidimensional
      (Z.twist - X.twist)
      (Correspondence.castDegree (GradedCategory.degree_comp X.twist Y.twist Z.twist)
        (Correspondence.composition _ _ _ (Y.twist - X.twist) (Z.twist - Y.twist)
          c.hom c'.hom)) a = _
    rw [T.rationalCorrespondenceAction_castDegree]
    exact congrArg (fun f : H X.variety →ₗ[F] H Z.variety ↦ f a.1)
      (T.rationalCorrespondenceAction_comp X.equidimensional Y.equidimensional
        Z.equidimensional (Y.twist - X.twist) (Z.twist - Y.twist) c.hom c'.hom)

namespace StratifiedAction

open SchemeEvaluation

/-- Transport a correspondence to two supplied geometric presentations. The
graphs have the contravariant orientation of `rationalGraph`. -/
def representedCorrespondence
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Smooth R.hom] [Projective R.hom]
    (A : EquidimensionalPresentation T S) (B : EquidimensionalPresentation T R)
    (m n : ℤ) (c : Rational S R (n - m)) :
    Rational (T.scheme.obj A.variety) (T.scheme.obj B.variety) (n - m) := by
  letI := T.smooth A.variety
  letI := T.projective A.variety
  letI := T.smooth B.variety
  letI := T.projective B.variety
  let X := GradedCategory.ofScheme (T.scheme.obj A.variety) m
  let Y := GradedCategory.ofScheme S m
  let Z := GradedCategory.ofScheme R n
  let W := GradedCategory.ofScheme (T.scheme.obj B.variety) n
  let l : X ⟶ Y := GradedCategory.homOfDegreeZero rfl (rationalGraph A.iso.inv)
  let r : Z ⟶ W := GradedCategory.homOfDegreeZero rfl (rationalGraph B.iso.hom)
  exact (l ≫ (show Y ⟶ Z from c)) ≫ r

/-- The push-pull map attached to one pair of presentations, conjugated by
the specified comparisons with actual evaluation. Its source degree is
`i + 2*m` and its target degree is `i + 2*n`. -/
def presentationMap
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Smooth R.hom] [Projective R.hom]
    (m n i : ℤ) (c : Rational S R (n - m))
    (A : EquidimensionalPresentation T S) (B : EquidimensionalPresentation T R) :
    evaluation T S (i + 2 * m) ⟶ evaluation T R (i + 2 * n) :=
  (representedComparison T A.variety A.iso (i + 2 * m)).inv ≫
    ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap.comp
      (T.gradedCorrespondenceAction A.equidimensional B.equidimensional m n i
        (representedCorrespondence T S R A B m n c))).comp
          ULift.moduleEquiv.toLinearMap) ≫
    (representedComparison T B.variety B.iso (i + 2 * n)).hom

/-- In the original `Hgrade` coordinates the map is exactly the given rational
push-pull formula, with shift `(i+2m)+2(n-m) = i+2n`. -/
theorem presentationMap_pushPull
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Smooth R.hom] [Projective R.hom]
    (m n i : ℤ) (c : Rational S R (n - m))
    (A : EquidimensionalPresentation T S) (B : EquidimensionalPresentation T R)
    (a : Hgrade A.variety (i + 2 * m)) :
    (((representedComparison T B.variety B.iso (i + 2 * n)).inv.hom
      ((presentationMap T S R m n i c A B).hom
        ((representedComparison T A.variety A.iso (i + 2 * m)).hom.hom
          (ULift.up a)))).down).1 =
      T.rationalCorrespondenceAction A.equidimensional B.equidimensional (n - m)
        (representedCorrespondence T S R A B m n c) a := by
  change (((representedComparison T A.variety A.iso (i + 2 * m)).hom ≫
    presentationMap T S R m n i c A B ≫
      (representedComparison T B.variety B.iso (i + 2 * n)).inv).hom
        (ULift.up a)).down.val = _
  simp only [presentationMap, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]
  rfl

/-- Independence of the pair of presentations is precisely change of
geometric coordinates in the push-pull formula, not additional input data. -/
theorem presentationMap_independent
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Smooth R.hom] [Projective R.hom]
    (m n i : ℤ) (c : Rational S R (n - m))
    (A A' : EquidimensionalPresentation T S) (B B' : EquidimensionalPresentation T R) :
    presentationMap T S R m n i c A B =
      presentationMap T S R m n i c A' B' := sorry

/-- Every presentation pair contributes its actual formula to the cocone. -/
def actionCocone
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Smooth R.hom] [Projective R.hom]
    (m n i : ℤ) (c : Rational S R (n - m)) :
    Cocone (pairDiagram T S R (i + 2 * m)) where
  pt := evaluation T R (i + 2 * n)
  ι :=
    { app := fun A ↦ presentationMap T S R m n i c A.as.1 A.as.2
      naturality := by
        intro A B f
        change 𝟙 _ ≫ presentationMap T S R m n i c B.as.1 B.as.2 =
          presentationMap T S R m n i c A.as.1 A.as.2 ≫ 𝟙 _
        simpa using presentationMap_independent T S R m n i c B.as.1 A.as.1
          B.as.2 A.as.2 }

/-- Correspondence descent through the specified augmentation, using its
unique inverse. Neither a presentation nor an arbitrary isomorphism is chosen. -/
def action
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Nonempty S.left] [TopologicalSpace.EquidimensionalSpace S.left]
    [Smooth R.hom] [Projective R.hom]
    [Nonempty R.left] [TopologicalSpace.EquidimensionalSpace R.left]
    (m n i : ℤ) (c : Rational S R (n - m)) :
    evaluation T S (i + 2 * m) ⟶ evaluation T R (i + 2 * n) := by
  letI := pairFold_isIso T S R (i + 2 * m)
  exact inv (pairFold T S R (i + 2 * m)) ≫
    colimit.desc _ (actionCocone T S R m n i c)

/-- Descent computes by the push-pull formula of every presentation pair. -/
theorem action_eq_presentationMap
    (S R : SchemeOverField k) [Smooth S.hom] [Projective S.hom]
    [Nonempty S.left] [TopologicalSpace.EquidimensionalSpace S.left]
    [Smooth R.hom] [Projective R.hom]
    [Nonempty R.left] [TopologicalSpace.EquidimensionalSpace R.left]
    (m n i : ℤ) (c : Rational S R (n - m))
    (A : EquidimensionalPresentation T S) (B : EquidimensionalPresentation T R) :
    action T S R m n i c = presentationMap T S R m n i c A B := by
  letI := pairFold_isIso T S R (i + 2 * m)
  have hι := ι_pairFold T S R (i + 2 * m) (Codiscrete.mk (A, B))
  change colimit.ι (pairDiagram T S R (i + 2 * m)) (Codiscrete.mk (A, B)) ≫
    pairFold T S R (i + 2 * m) = 𝟙 (evaluation T S (i + 2 * m)) at hι
  have hinv : colimit.ι (pairDiagram T S R (i + 2 * m)) (Codiscrete.mk (A, B)) =
      inv (pairFold T S R (i + 2 * m)) := by
    calc
      _ = (colimit.ι _ (Codiscrete.mk (A, B)) ≫ pairFold T S R (i + 2 * m)) ≫
          inv (pairFold T S R (i + 2 * m)) := by simp
      _ = _ := by rw [hι]; exact Category.id_comp _
  unfold action
  rw [← hinv]
  exact colimit.ι_desc _ _

/-- Nonemptiness of an occurring stratum is already recorded in its index. -/
theorem stratum_nonempty (X : GradedCategory k) (a : Strata.Index X.1.scheme) :
    Nonempty (Strata.object X.1.scheme a).left := by
  obtain ⟨x, hx⟩ := a.property
  exact ⟨⟨x, hx⟩⟩

/-- The clopen locus of a fixed smooth relative dimension over a field is
equidimensional; this obligation concerns the actual stratum, not a representative. -/
theorem stratum_equidimensional (X : GradedCategory k) (a : Strata.Index X.1.scheme) :
    TopologicalSpace.EquidimensionalSpace (Strata.object X.1.scheme a).left := by
  let S := Strata.object X.1.scheme a
  letI : Nonempty S.left := stratum_nonempty X a
  letI : Scheme.Hom.RelativeDimension S.hom a.val :=
    inferInstanceAs (Scheme.Hom.RelativeDimension
      (SchemeOverField.dimensionComponent X.1.scheme a.val).hom a.val)
  obtain ⟨x⟩ := (inferInstance : Nonempty S.left)
  let s := S.hom x
  have hpre : S.hom ⁻¹' ({s} : Set (Spec (CommRingCat.of k))) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  let e : S.hom.fiber s ≃ₜ S.left :=
    (S.hom.fiberHomeo s).trans
      ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ S.left))
  have hf : Nonempty (S.hom.fiber s) := Nonempty.map e.symm inferInstance
  exact e.equidimensionalSpace_iff.mp
    (Scheme.Hom.equidimensionalSpace_fiber_of_relativeDimension S.hom a.val s hf)

/-- The component on an actual nonempty stratum, in the colimit universe. -/
def component (X : GradedCategory k) (a : Strata.Index X.1.scheme) (i : ℤ) :
    ModuleCat.{max u v w z} F :=
  evaluation T (Strata.object X.1.scheme a) (i + 2 * X.2)

/-- The actual block action, with no supplied realization data. -/
def blockAction {X Y : GradedCategory k}
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ)
    (c : Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) (Y.2 - X.2)) :
    component T X a i ⟶ component T Y b i := by
  letI := stratum_nonempty X a
  letI := stratum_nonempty Y b
  letI := stratum_equidimensional X a
  letI := stratum_equidimensional Y b
  exact action T _ _ X.2 Y.2 i c

/-- Finite direct sum over all occurring dimensions, including the empty sum.
This universe-separated interface preserves the old small template signature. -/
def object (X : GradedCategory k) (i : ℤ) : ModuleCat.{max u v w z} F :=
  ModuleCat.of F (DirectSum (Strata.Index X.1.scheme) (fun a ↦ component T X a i))

/-- Assemble the actual descended blocks of the given correspondence. -/
def map {X Y : GradedCategory k} (c : X ⟶ Y) (i : ℤ) :
    object T X i ⟶ object T Y i := by
  classical
  letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
  exact ModuleCat.ofHom (DirectSum.toModule F (Strata.Index X.1.scheme)
    (DirectSum (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i))
    (fun a ↦ ∑ b : Strata.Index Y.1.scheme,
      (DirectSum.lof F (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i) b).comp
        (blockAction T a b i
          (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c)).hom))

/-- The assembled action on a single source summand is the finite sum of its
actual block formulas. This also specifies mixed-dimensional computation. -/
theorem map_lof {X Y : GradedCategory k} (c : X ⟶ Y) (i : ℤ)
    (a : Strata.Index X.1.scheme) (x : component T X a i) :
    letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
    (map T c i).hom
        (DirectSum.lof F (Strata.Index X.1.scheme) (fun a ↦ component T X a i) a x) =
      ∑ b : Strata.Index Y.1.scheme,
        DirectSum.lof F (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i) b
          ((blockAction T a b i
            (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c)).hom x) := by
  classical
  letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
  let f : ∀ a : Strata.Index X.1.scheme,
      (component T X a i) →ₗ[F]
        (DirectSum (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i)) := fun a ↦
    ∑ b : Strata.Index Y.1.scheme,
      (DirectSum.lof F (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i) b).comp
        (blockAction T a b i
          (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c)).hom
  change DirectSum.toModule F (Strata.Index X.1.scheme)
    (DirectSum (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i)) f
      (DirectSum.lof F (Strata.Index X.1.scheme) (fun a ↦ component T X a i) a x) = _
  rw [DirectSum.toModule_lof]
  simp only [f, LinearMap.sum_apply, LinearMap.comp_apply]

/-- Restricting a correspondence assembled from blocks returns exactly those
blocks before the H action is applied. -/
theorem blockAction_assemble {X Y : GradedCategory k}
    (c : ∀ a : Strata.Index X.1.scheme, ∀ b : Strata.Index Y.1.scheme,
      Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) (Y.2 - X.2))
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ) :
    blockAction T a b i
      (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b
        (Strata.assemble X.1.scheme Y.1.scheme (Y.2 - X.2) c)) =
      blockAction T a b i (c a b) := by
  have h := congrFun (congrFun
    (Strata.matrix_assemble X.1.scheme Y.1.scheme (Y.2 - X.2) c) a) b
  exact congrArg (blockAction T a b i) h

/-- Identity obligation for the specified block construction. -/
theorem map_id (X : GradedCategory k) (i : ℤ) :
    map T (𝟙 X) i = 𝟙 (object T X i) := sorry

/-- Composition obligation, combining push-pull with `Strata.block_composition`. -/
theorem map_comp {X Y Z : GradedCategory k} (c : X ⟶ Y) (c' : Y ⟶ Z) (i : ℤ) :
    map T (c ≫ c') i = map T c i ≫ map T c' i := sorry

/-- All-dimensional H action constructed solely from the given theory. The
motivic index is a cohomological shift here; external Tate tensors are separate. -/
def functor : GradedCategory k ⥤ GradedObject ℤ (ModuleCat.{max u v w z} F) where
  obj X i := object T X i
  map c i := map T c i
  map_id X := funext (map_id T X)
  map_comp c c' := funext (map_comp T c c')

/-- Additivity of the finite matrix of descended rational push-pull blocks. -/
theorem map_add_correspondence {X Y : GradedCategory k} (c c' : X ⟶ Y) (i : ℤ) :
    map T (c + c') i = map T c i + map T c' i := sorry

instance functorAdditive : (functor T).Additive where
  map_add {X Y} {c c'} := funext (map_add_correspondence T c c')

instance functorLinear : (functor T).Linear ℚ := inferInstance

/-- Rational homogeneity follows from additivity over the rational numbers. -/
theorem map_smul_correspondence {X Y : GradedCategory k} (q : ℚ) (c : X ⟶ Y) (i : ℤ) :
    map T (q • c) i = q • map T c i :=
  congrFun ((functor T).map_smul q c) i

theorem object_isZero_of_empty (X : GradedCategory k) (i : ℤ)
    [IsEmpty X.1.scheme.left] : IsZero (object T X i) := by
  letI : Subsingleton (DirectSum (Strata.Index X.1.scheme) (fun a ↦ component T X a i)) :=
    ⟨by intro a b; apply DFinsupp.ext; intro d; exact isEmptyElim d⟩
  change IsZero (ModuleCat.of F
    (DirectSum (Strata.Index X.1.scheme) (fun a ↦ component T X a i)))
  exact ModuleCat.isZero_of_subsingleton _

theorem map_eq_zero_of_empty_source {X Y : GradedCategory k}
    [IsEmpty X.1.scheme.left] (c : X ⟶ Y) (i : ℤ) : map T c i = 0 :=
  (object_isZero_of_empty T X i).eq_of_src _ _

theorem map_eq_zero_of_empty_target {X Y : GradedCategory k}
    [IsEmpty Y.1.scheme.left] (c : X ⟶ Y) (i : ℤ) : map T c i = 0 :=
  (object_isZero_of_empty T Y i).eq_of_tgt _ _

/-- On each represented stratum the component recovers the supplied `Hgrade`. -/
def componentComparison (X : GradedCategory k) (a : Strata.Index X.1.scheme)
    (A : EquidimensionalPresentation T (Strata.object X.1.scheme a)) (i : ℤ) :
    presentedModule T A.variety (i + 2 * X.2) ≅ component T X a i :=
  representedComparison T A.variety A.iso (i + 2 * X.2)

/-- The block formula in any two geometric presentations. Unfolding the
middle `gradedCorrespondenceAction` gives exactly the rational push-pull map. -/
theorem blockAction_comparison {X Y : GradedCategory k}
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ)
    (c : Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) (Y.2 - X.2))
    (A : EquidimensionalPresentation T (Strata.object X.1.scheme a))
    (B : EquidimensionalPresentation T (Strata.object Y.1.scheme b)) :
    (componentComparison T X a A i).hom ≫ blockAction T a b i c ≫
        (componentComparison T Y b B i).inv =
      ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap.comp
        (T.gradedCorrespondenceAction A.equidimensional B.equidimensional X.2 Y.2 i
          (representedCorrespondence T _ _ A B X.2 Y.2 c))).comp
            ULift.moduleEquiv.toLinearMap) := by
  letI := stratum_nonempty X a
  letI := stratum_nonempty Y b
  letI := stratum_equidimensional X a
  letI := stratum_equidimensional Y b
  let f : presentedModule T A.variety (i + 2 * X.2) ⟶
      presentedModule T B.variety (i + 2 * Y.2) :=
    ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap.comp
      (T.gradedCorrespondenceAction A.equidimensional B.equidimensional X.2 Y.2 i
        (representedCorrespondence T _ _ A B X.2 Y.2 c))).comp
          ULift.moduleEquiv.toLinearMap)
  change (representedComparison T A.variety A.iso (i + 2 * X.2)).hom ≫
    action T _ _ X.2 Y.2 i c ≫
      (representedComparison T B.variety B.iso (i + 2 * Y.2)).inv = f
  rw [action_eq_presentationMap T _ _ X.2 Y.2 i c A B]
  change (representedComparison T A.variety A.iso (i + 2 * X.2)).hom ≫
    (((representedComparison T A.variety A.iso (i + 2 * X.2)).inv ≫ f) ≫
      (representedComparison T B.variety B.iso (i + 2 * Y.2)).hom) ≫
        (representedComparison T B.variety B.iso (i + 2 * Y.2)).inv = f
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Actual restriction to all strata, followed by the finite product/direct
sum equivalence. This is the specified comparison map for mixed dimensions. -/
def restriction (X : GradedCategory k) (i : ℤ) :
    evaluation T X.1.scheme (i + 2 * X.2) ⟶ object T X i := by
  classical
  letI := Fintype.ofFinite (Strata.Index X.1.scheme)
  exact ModuleCat.ofHom
    ((DirectSum.linearEquivFunOnFintype F (Strata.Index X.1.scheme)
      (fun a ↦ component T X a i)).symm.toLinearMap.comp
        (LinearMap.pi (fun a ↦ (SchemeEvaluation.pullback T (Strata.inclusion X.1.scheme a)
          (i + 2 * X.2)).hom)))

/-- Additivity on the canonical clopen decomposition, for the specified
restriction. Its unique inverse is used only for the represented comparison. -/
theorem restriction_isIso (X : GradedCategory k) (i : ℤ) :
    IsIso (restriction T X i) := sorry

/-- All-dimensional comparison with actual evaluation; no representative of
any stratum is needed to define it. -/
def evaluationComparison (X : GradedCategory k) (i : ℤ) :
    evaluation T X.1.scheme (i + 2 * X.2) ≅ object T X i := by
  letI := restriction_isIso T X i
  exact asIso (restriction T X i)

/-- A represented object, allowing every Tate index and mixed dimensions. -/
def representedObject (A : V) (m : ℤ) : GradedCategory k :=
  ((T.motive A).X.1, m)

/-- On every represented scheme the assembled object is its supplied shifted
`Hgrade`, lifted to the common universe. The comparison uses only restriction. -/
def objectComparison (A : V) (m i : ℤ) :
    presentedModule T A (i + 2 * m) ≅ object T (representedObject T A m) i :=
  comparison T A (i + 2 * m) ≪≫ evaluationComparison T (representedObject T A m) i

/-- Extend the concrete all-dimensional H action by actual projector ranges. -/
def projectorRealization :
    Idempotents.Karoubi (GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat.{max u v w z} F) :=
  ChowMotive.projectorImageRealization (functor T)

instance projectorRealizationAdditive : (projectorRealization T).Additive := by
  dsimp [projectorRealization]
  infer_instance

instance projectorRealizationLinear : (projectorRealization T).Linear ℚ := by
  dsimp [projectorRealization]
  infer_instance

/-- Full-range inclusion for the identity projector of every graded object. -/
def projectorEvaluation :
    Idempotents.toKaroubi (GradedCategory k) ⋙ projectorRealization T ≅ functor T :=
  ChowMotive.projectorImageRealizationToKaroubiIso (functor T)

@[simp] theorem projectorEvaluation_apply (X : GradedCategory k) (i : ℤ)
    (a : ChowMotive.projectorImage (functor T)
      ((Idempotents.toKaroubi (GradedCategory k)).obj X) i) :
    ((projectorEvaluation T).hom.app X i).hom a = a.1 := rfl

@[simp] theorem projectorEvaluation_inv_apply (X : GradedCategory k) (i : ℤ)
    (a : object T X i) :
    (((projectorEvaluation T).inv.app X i).hom a).1 = a := rfl

theorem projectorRealization_map_apply
    {M N : Idempotents.Karoubi (GradedCategory k)} (f : M ⟶ N) (i : ℤ)
    (a : ChowMotive.projectorImage (functor T) M i) :
    (((projectorRealization T).map f i).hom a).1 = (map T f.f i).hom a.1 := rfl

/-- Action in each original H presentation, at arbitrary motivic indices.
Only the specified restriction comparison is used. -/
def representedMap (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    presentedModule T A (i + 2 * m) ⟶ presentedModule T B (i + 2 * n) :=
  (objectComparison T A m i).hom ≫ map T c i ≫ (objectComparison T B n i).inv

/-- Compatibility with the retained equidimensional push-pull owner.
This comparison is not used to construct any action or evaluation data. -/
theorem representedMap_eq_gradedCorrespondenceAction {A B : V} {d e : ℕ}
    (hA : T.IsNonemptyEquidimensional A d)
    (hB : T.IsNonemptyEquidimensional B e) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    representedMap T A B m n i c =
      ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap.comp
        (T.gradedCorrespondenceAction hA hB m n i c)).comp
          ULift.moduleEquiv.toLinearMap) := sorry

/-- Identity-projector evaluation back to each original H grade, including
empty and mixed-dimensional representations and every integer motivic index. -/
def representedEvaluation (A : V) (m i : ℤ) :
    (projectorRealization T).obj
        ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i ≅
      presentedModule T A (i + 2 * m) :=
  (GradedObject.eval i).mapIso ((projectorEvaluation T).app (representedObject T A m)) ≪≫
    (objectComparison T A m i).symm

/-- Remove the explicit universe lift to recover the original homogeneous
cohomology group itself. -/
def representedEvaluationEquiv (A : V) (m i : ℤ) :
    (projectorRealization T).obj
        ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i ≃ₗ[F]
      Hgrade A (i + 2 * m) :=
  (representedEvaluation T A m i).toLinearEquiv.trans ULift.moduleEquiv

@[simp] theorem representedEvaluation_apply (A : V) (m i : ℤ)
    (a : ChowMotive.projectorImage (functor T)
      ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i) :
    (representedEvaluation T A m i).hom.hom a =
      (objectComparison T A m i).inv.hom a.1 := rfl

@[simp] theorem representedEvaluation_inv_apply (A : V) (m i : ℤ)
    (a : presentedModule T A (i + 2 * m)) :
    ((representedEvaluation T A m i).inv.hom a).1 =
      (objectComparison T A m i).hom.hom a := rfl

/-- Evaluation intertwines every rational correspondence on original
representations, without equidimensionality or nonemptiness hypotheses. -/
theorem representedEvaluation_naturality (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    (projectorRealization T).map ((Idempotents.toKaroubi (GradedCategory k)).map c) i ≫
        (representedEvaluation T B n i).hom =
      (representedEvaluation T A m i).hom ≫ representedMap T A B m n i c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (objectComparison T B n i).inv.hom ((map T c i).hom a.1) =
    (objectComparison T B n i).inv.hom
      ((map T c i).hom ((objectComparison T A m i).hom.hom
        ((objectComparison T A m i).inv.hom a.1)))
  simp

/-! Object-indexed external Tate realization in the existing Tate coordinates.
This constructs all maps from `T`; it does not request `ExternalTateCoherent`
or a choice of transport. Coordinate-free normalization remains RL-2195. -/

/-- Degree `i` at `(X,m)` is the actual tensor `H^(i+2m)(X) ⊗ F(m)`. -/
def coordinateTateObject (X : GradedCategory k) (i : ℤ) :
    ModuleCat.{max u v w z} F :=
  ModuleCat.of F (Tate.Twist F TateLine (object T X i) X.2)

/-- Tensor the specified evaluation comparison with the identity on the
object's own Tate power. No new inverse or representation is chosen. -/
def coordinateTateEvaluationComparison (X : GradedCategory k) (i : ℤ) :
    ModuleCat.of F (Tate.Twist F TateLine
      (evaluation T X.1.scheme (i + 2 * X.2)) X.2) ≅ coordinateTateObject T X i :=
  (Tate.externalModuleFunctor TateLine X.2).mapIso (evaluationComparison T X i)

open scoped TensorProduct in
@[simp] theorem coordinateTateEvaluationComparison_tmul (X : GradedCategory k) (i : ℤ)
    (a : evaluation T X.1.scheme (i + 2 * X.2)) (t : Tate.Power F TateLine X.2) :
    (coordinateTateEvaluationComparison T X i).hom.hom (a ⊗ₜ[F] t) =
      (restriction T X i).hom a ⊗ₜ[F] t := rfl

/-- In every represented scheme the external object is compared to the given
shifted H grade tensored with `F(m)`, including mixed dimensions. -/
def coordinateTateObjectComparison (A : V) (m i : ℤ) :
    ModuleCat.of F (Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) ≅
      coordinateTateObject T (representedObject T A m) i :=
  (Tate.externalModuleFunctor TateLine m).mapIso (objectComparison T A m i)

/-- Across arbitrary motivic indices, use the same coordinate adapter as
`T.twistedPushforward`, on the actual assembled push-pull map. -/
def coordinateTateMap {X Y : GradedCategory k} (c : X ⟶ Y) (i : ℤ) :
    coordinateTateObject T X i ⟶ coordinateTateObject T Y i :=
  ModuleCat.ofHom (Tate.map T.tateLine_rank (map T c i).hom X.2 Y.2)

@[simp] theorem coordinateTateMap_id (X : GradedCategory k) (i : ℤ) :
    coordinateTateMap T (𝟙 X) i = 𝟙 (coordinateTateObject T X i) := by
  unfold coordinateTateMap
  rw [map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Tate.trivialization T.tateLine_rank (object T X i) X.2).symm_apply_apply x

theorem coordinateTateMap_comp {X Y Z : GradedCategory k}
    (c : X ⟶ Y) (c' : Y ⟶ Z) (i : ℤ) :
    coordinateTateMap T (c ≫ c') i =
      coordinateTateMap T c i ≫ coordinateTateMap T c' i := by
  unfold coordinateTateMap
  rw [map_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Tate.trivialization T.tateLine_rank (object T Z i) Z.2).symm
    ((map T c' i).hom ((map T c i).hom
      (Tate.trivialization T.tateLine_rank (object T X i) X.2 x))) =
    (Tate.trivialization T.tateLine_rank (object T Z i) Z.2).symm
      ((map T c' i).hom (Tate.trivialization T.tateLine_rank (object T Y i) Y.2
        ((Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
          ((map T c i).hom
            (Tate.trivialization T.tateLine_rank (object T X i) X.2 x)))))
  rw [LinearEquiv.apply_symm_apply]

/-- All-dimensional external realization, with no additional input data. -/
def coordinateTateFunctor :
    GradedCategory k ⥤ GradedObject ℤ (ModuleCat.{max u v w z} F) where
  obj X i := coordinateTateObject T X i
  map c i := coordinateTateMap T c i
  map_id X := funext (coordinateTateMap_id T X)
  map_comp c c' := funext (coordinateTateMap_comp T c c')

open scoped TensorProduct in
@[simp] theorem coordinateTateMap_tmul {X Y : GradedCategory k}
    (c : X ⟶ Y) (i : ℤ) (a : object T X i) (t : Tate.Power F TateLine X.2) :
    (coordinateTateMap T c i).hom (a ⊗ₜ[F] t) =
      (Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
        (Tate.coordinate T.tateLine_rank X.2 t • (map T c i).hom a) := by
  change (Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
    ((map T c i).hom
      (Tate.trivialization T.tateLine_rank (object T X i) X.2 (a ⊗ₜ[F] t))) = _
  rw [Tate.trivialization_tmul, map_smul]

/-- Decoding the external factor recovers exactly the previous H action. -/
@[simp] theorem coordinateTateMap_decode {X Y : GradedCategory k}
    (c : X ⟶ Y) (i : ℤ) (a : coordinateTateObject T X i) :
    Tate.trivialization T.tateLine_rank (object T Y i) Y.2
        ((coordinateTateMap T c i).hom a) =
      (map T c i).hom (Tate.trivialization T.tateLine_rank (object T X i) X.2 a) := by
  change (Tate.trivialization T.tateLine_rank (object T Y i) Y.2)
    ((Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
      ((map T c i).hom
        (Tate.trivialization T.tateLine_rank (object T X i) X.2 a))) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- The external map of an individual dimension block, using precisely
its object indices and its descended push-pull action. -/
def coordinateTateBlockAction {X Y : GradedCategory k}
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ)
    (c : Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) (Y.2 - X.2)) :
    ModuleCat.of F (Tate.Twist F TateLine (component T X a i) X.2) ⟶
      ModuleCat.of F (Tate.Twist F TateLine (component T Y b i) Y.2) :=
  ModuleCat.ofHom (Tate.map T.tateLine_rank (blockAction T a b i c).hom X.2 Y.2)

/-- In any two geometric presentations, decoding the external block map
recovers the very same `gradedCorrespondenceAction`, hence its integral
cycle-class and pushforward formula by `coordinateIntegralPushPull_eq`.
No presentation is chosen in the definition of the block map. -/
theorem coordinateTateBlockAction_comparison {X Y : GradedCategory k}
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) (i : ℤ)
    (c : Rational (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b) (Y.2 - X.2))
    (A : EquidimensionalPresentation T (Strata.object X.1.scheme a))
    (B : EquidimensionalPresentation T (Strata.object Y.1.scheme b))
    (x : presentedModule T A.variety (i + 2 * X.2)) :
    (componentComparison T Y b B i).inv.hom
      (Tate.trivialization T.tateLine_rank (component T Y b i) Y.2
        ((coordinateTateBlockAction T a b i c).hom
          ((Tate.trivialization T.tateLine_rank (component T X a i) X.2).symm
            ((componentComparison T X a A i).hom.hom x)))) =
      ULift.up (T.gradedCorrespondenceAction A.equidimensional B.equidimensional X.2 Y.2 i
        (representedCorrespondence T _ _ A B X.2 Y.2 c) x.down) := by
  have h := congrArg (fun f ↦ f.hom x) (blockAction_comparison T a b i c A B)
  simpa [coordinateTateBlockAction, Tate.map] using h

open scoped TensorProduct in
/-- Mixed-dimensional computation: one source summand contributes exactly
all the `Strata.block` push-pull formulas, with the same Tate coordinate. -/
theorem coordinateTateMap_lof_tmul {X Y : GradedCategory k}
    (c : X ⟶ Y) (i : ℤ) (a : Strata.Index X.1.scheme)
    (x : component T X a i) (t : Tate.Power F TateLine X.2) :
    letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
    (coordinateTateMap T c i).hom
        ((DirectSum.lof F (Strata.Index X.1.scheme) (fun a ↦ component T X a i) a x)
          ⊗ₜ[F] t) =
      (Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
        (Tate.coordinate T.tateLine_rank X.2 t •
          ∑ b : Strata.Index Y.1.scheme,
            DirectSum.lof F (Strata.Index Y.1.scheme) (fun b ↦ component T Y b i) b
              ((blockAction T a b i
                (Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c)).hom x)) := by
  classical
  letI := Fintype.ofFinite (Strata.Index Y.1.scheme)
  rw [coordinateTateMap_tmul, map_lof]
  rfl

theorem coordinateTateMap_eq_zero_of_empty_source {X Y : GradedCategory k}
    [IsEmpty X.1.scheme.left] (c : X ⟶ Y) (i : ℤ) :
    coordinateTateMap T c i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp [coordinateTateMap, map_eq_zero_of_empty_source, Tate.map]
  rfl

theorem coordinateTateMap_eq_zero_of_empty_target {X Y : GradedCategory k}
    [IsEmpty Y.1.scheme.left] (c : X ⟶ Y) (i : ℤ) :
    coordinateTateMap T c i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp [coordinateTateMap, map_eq_zero_of_empty_target, Tate.map]
  rfl

/-- External coordinate adaptation preserves additivity in the correspondence. -/
instance coordinateTateFunctorAdditive : (coordinateTateFunctor T).Additive where
  map_add {X Y} {c c'} := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (Tate.trivialization T.tateLine_rank (object T Y i) Y.2).symm
      ((map T (c + c') i).hom _) = _
    rw [map_add_correspondence]
    exact map_add _ _ _

instance coordinateTateFunctorLinear : (coordinateTateFunctor T).Linear ℚ := inferInstance

/-- The projector acts on the actual range of the external tensor action. -/
def coordinateTateProjectorRealization :
    Idempotents.Karoubi (GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat.{max u v w z} F) :=
  ChowMotive.projectorImageRealization (coordinateTateFunctor T)

instance coordinateTateProjectorRealizationAdditive :
    (coordinateTateProjectorRealization T).Additive := by
  dsimp [coordinateTateProjectorRealization]
  infer_instance

instance coordinateTateProjectorRealizationLinear :
    (coordinateTateProjectorRealization T).Linear ℚ := by
  dsimp [coordinateTateProjectorRealization]
  infer_instance

/-- Evaluation on the identity projector is full-range inclusion. -/
def coordinateTateProjectorEvaluation :
    Idempotents.toKaroubi (GradedCategory k) ⋙ coordinateTateProjectorRealization T ≅
      coordinateTateFunctor T :=
  ChowMotive.projectorImageRealizationToKaroubiIso (coordinateTateFunctor T)

@[simp] theorem coordinateTateProjectorEvaluation_apply
    (X : GradedCategory k) (i : ℤ)
    (a : ChowMotive.projectorImage (coordinateTateFunctor T)
      ((Idempotents.toKaroubi (GradedCategory k)).obj X) i) :
    ((coordinateTateProjectorEvaluation T).hom.app X i).hom a = a.1 := rfl

@[simp] theorem coordinateTateProjectorEvaluation_inv_apply
    (X : GradedCategory k) (i : ℤ) (a : coordinateTateObject T X i) :
    (((coordinateTateProjectorEvaluation T).inv.app X i).hom a).1 = a := rfl

theorem coordinateTateProjectorRealization_map_apply
    {M N : Idempotents.Karoubi (GradedCategory k)} (f : M ⟶ N) (i : ℤ)
    (a : ChowMotive.projectorImage (coordinateTateFunctor T) M i) :
    (((coordinateTateProjectorRealization T).map f i).hom a).1 =
      (coordinateTateMap T f.f i).hom a.1 := rfl

/-- The action on each original representation, with its own motivic index.
The comparison is the specified restriction comparison, tensored externally;
no representation, transport, or splitting is supplied by the caller. -/
def coordinateTateRepresentedMap (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    ModuleCat.of F (Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) ⟶
      ModuleCat.of F (Tate.Twist F TateLine (presentedModule T B (i + 2 * n)) n) :=
  (coordinateTateObjectComparison T A m i).hom ≫ coordinateTateMap T c i ≫
    (coordinateTateObjectComparison T B n i).inv

/-- Naturality for every original representation and every correspondence,
including mixed dimensions and unequal (positive or negative) Tate indices. -/
theorem coordinateTateObjectComparison_naturality (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    coordinateTateRepresentedMap T A B m n i c ≫
        (coordinateTateObjectComparison T B n i).hom =
      (coordinateTateObjectComparison T A m i).hom ≫ coordinateTateMap T c i := by
  simp [coordinateTateRepresentedMap, Category.assoc]

/-- Decode the represented external action using the original Tate convention.
The H action in the middle is the finite matrix of descended push-pull blocks. -/
theorem coordinateTateRepresentedMap_decode (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n)
    (x : Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) :
    Tate.trivialization T.tateLine_rank (presentedModule T B (i + 2 * n)) n
        ((coordinateTateRepresentedMap T A B m n i c).hom x) =
      (objectComparison T B n i).inv.hom
        ((map T c i).hom ((objectComparison T A m i).hom.hom
          (Tate.trivialization T.tateLine_rank
            (presentedModule T A (i + 2 * m)) m x))) := by
  have transport {M N : ModuleCat.{max u v w z} F} (f : M ⟶ N) (j : ℤ)
      (a : Tate.Twist F TateLine M j) :
      Tate.trivialization T.tateLine_rank N j (Tate.twistMap f.hom j a) =
        f.hom (Tate.trivialization T.tateLine_rank M j a) := by
    exact congrArg (fun g ↦ g a) (Tate.trivialization_map T.tateLine_rank f.hom j)
  change Tate.trivialization T.tateLine_rank _ n
    (Tate.twistMap (objectComparison T B n i).inv.hom n
      ((coordinateTateMap T c i).hom
        (Tate.twistMap (objectComparison T A m i).hom.hom m x))) = _
  rw [transport]
  change (objectComparison T B n i).inv.hom
    (Tate.trivialization T.tateLine_rank _ n
      ((Tate.coordinateModuleMap T.tateLine_rank m n (map T c i)).hom
        (Tate.twistMap (objectComparison T A m i).hom.hom m x))) = _
  rw [Tate.coordinateModuleMap_decode, transport]

/-- A supplied projector on a represented scheme, retained literally. -/
def representedProjector (A : V) (m : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p) :
    Idempotents.Karoubi (GradedCategory k) where
  X := representedObject T A m
  p := p
  idem := hp

/-- The projector range in the original external H space. It is the inverse
image of the concrete assembled range under the specified comparison. -/
def coordinateTateRepresentedRange (A : V) (m i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) :
    Submodule F (Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) :=
  (LinearMap.range (coordinateTateMap T p i).hom).comap
    (coordinateTateObjectComparison T A m i).hom.hom

/-- This inverse image is exactly the range of the transported projector,
not an abstractly chosen splitting. Idempotency is unnecessary for this fact. -/
theorem coordinateTateRepresentedRange_eq (A : V) (m i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) :
    coordinateTateRepresentedRange T A m i p =
      LinearMap.range (coordinateTateRepresentedMap T A A m m i p).hom := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(coordinateTateObjectComparison T A m i).inv.hom y, ?_⟩
    change (coordinateTateObjectComparison T A m i).inv.hom
      ((coordinateTateMap T p i).hom
        ((coordinateTateObjectComparison T A m i).hom.hom
          ((coordinateTateObjectComparison T A m i).inv.hom y))) = x
    simpa using congrArg (coordinateTateObjectComparison T A m i).inv.hom hy
  · rintro ⟨y, hy⟩
    refine ⟨(coordinateTateObjectComparison T A m i).hom.hom y, ?_⟩
    rw [← hy]
    change (coordinateTateMap T p i).hom
      ((coordinateTateObjectComparison T A m i).hom.hom y) =
      (coordinateTateObjectComparison T A m i).hom.hom
        ((coordinateTateObjectComparison T A m i).inv.hom
          ((coordinateTateMap T p i).hom
            ((coordinateTateObjectComparison T A m i).hom.hom y)))
    simp

/-- Restrict the actual representation comparison to the actual projector
ranges. Both directions come from the existing comparison, with no new inverse. -/
def coordinateTateRepresentedProjectorComparison (A : V) (m i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p) :
    ModuleCat.of F (coordinateTateRepresentedRange T A m i p) ≅
      (coordinateTateProjectorRealization T).obj (representedProjector T A m p hp) i :=
  ((coordinateTateObjectComparison T A m i).toLinearEquiv.ofSubmodule'
    (LinearMap.range (coordinateTateMap T p i).hom)).toModuleIso

@[simp] theorem coordinateTateRepresentedProjectorComparison_apply
    (A : V) (m i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p)
    (x : coordinateTateRepresentedRange T A m i p) :
    (((coordinateTateRepresentedProjectorComparison T A m i p hp).hom).hom x).1 =
      (coordinateTateObjectComparison T A m i).hom.hom x.1 := rfl

@[simp] theorem coordinateTateRepresentedProjectorComparison_inv_apply
    (A : V) (m i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p)
    (x : (coordinateTateProjectorRealization T).obj (representedProjector T A m p hp) i) :
    (((coordinateTateRepresentedProjectorComparison T A m i p hp).inv).hom x).1 =
      (coordinateTateObjectComparison T A m i).inv.hom x.1 := rfl

/-- The action restricted to the projector ranges in any two original
representations. The Karoubi morphism supplies only the original geometric
correspondence and its projector compatibility. -/
def coordinateTateRepresentedRangeMap (A B : V) (m n i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p)
    (q : representedObject T B n ⟶ representedObject T B n) (hq : q ≫ q = q)
    (f : representedProjector T A m p hp ⟶ representedProjector T B n q hq) :
    ModuleCat.of F (coordinateTateRepresentedRange T A m i p) ⟶
      ModuleCat.of F (coordinateTateRepresentedRange T B n i q) :=
  (coordinateTateRepresentedProjectorComparison T A m i p hp).hom ≫
    (coordinateTateProjectorRealization T).map f i ≫
      (coordinateTateRepresentedProjectorComparison T B n i q hq).inv

/-- On underlying vectors the range map is precisely the original action. -/
@[simp] theorem coordinateTateRepresentedRangeMap_apply (A B : V) (m n i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p)
    (q : representedObject T B n ⟶ representedObject T B n) (hq : q ≫ q = q)
    (f : representedProjector T A m p hp ⟶ representedProjector T B n q hq)
    (x : coordinateTateRepresentedRange T A m i p) :
    ((coordinateTateRepresentedRangeMap T A B m n i p hp q hq f).hom x).1 =
      (coordinateTateRepresentedMap T A B m n i f.f).hom x.1 := rfl

/-- The representation comparison remains natural after restricting both
ends to their projectors; it covers arbitrary projectors, not just identity. -/
theorem coordinateTateRepresentedProjectorComparison_naturality
    (A B : V) (m n i : ℤ)
    (p : representedObject T A m ⟶ representedObject T A m) (hp : p ≫ p = p)
    (q : representedObject T B n ⟶ representedObject T B n) (hq : q ≫ q = q)
    (f : representedProjector T A m p hp ⟶ representedProjector T B n q hq) :
    coordinateTateRepresentedRangeMap T A B m n i p hp q hq f ≫
        (coordinateTateRepresentedProjectorComparison T B n i q hq).hom =
      (coordinateTateRepresentedProjectorComparison T A m i p hp).hom ≫
        (coordinateTateProjectorRealization T).map f i := by
  simp [coordinateTateRepresentedRangeMap, Category.assoc]

/-- The existing external represented action is the same coordinate adapter
applied to the untwisted represented map. No second Tate implementation. -/
theorem coordinateTateRepresentedMap_eq (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    coordinateTateRepresentedMap T A B m n i c =
      Tate.coordinateModuleMap T.tateLine_rank m n (representedMap T A B m n i c) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (Tate.trivialization T.tateLine_rank (presentedModule T B (i + 2 * n)) n).injective
  rw [coordinateTateRepresentedMap_decode, Tate.coordinateModuleMap_decode]
  rfl

/-- External Tate evaluation on each original representation, obtained by
composing the existing full-range and representation comparisons. -/
def coordinateTateRepresentedEvaluation (A : V) (m i : ℤ) :
    (coordinateTateProjectorRealization T).obj
        ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i ≅
      ModuleCat.of F (Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) :=
  (GradedObject.eval i).mapIso
      ((coordinateTateProjectorEvaluation T).app (representedObject T A m)) ≪≫
    (coordinateTateObjectComparison T A m i).symm

/-- Evaluation in the original H grade, with the genuine external Tate
factor retained. The universe comparison is just tensoring `ULift.down`. -/
def coordinateTateRepresentedEvaluationEquiv (A : V) (m i : ℤ) :
    (coordinateTateProjectorRealization T).obj
        ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i ≃ₗ[F]
      Tate.Twist F TateLine (Hgrade A (i + 2 * m)) m :=
  (coordinateTateRepresentedEvaluation T A m i).toLinearEquiv.trans
    (TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl F (Tate.Power F TateLine m)))

@[simp] theorem coordinateTateRepresentedEvaluation_apply (A : V) (m i : ℤ)
    (a : ChowMotive.projectorImage (coordinateTateFunctor T)
      ((Idempotents.toKaroubi (GradedCategory k)).obj (representedObject T A m)) i) :
    (coordinateTateRepresentedEvaluation T A m i).hom.hom a =
      (coordinateTateObjectComparison T A m i).inv.hom a.1 := rfl

@[simp] theorem coordinateTateRepresentedEvaluation_inv_apply (A : V) (m i : ℤ)
    (a : Tate.Twist F TateLine (presentedModule T A (i + 2 * m)) m) :
    ((coordinateTateRepresentedEvaluation T A m i).inv.hom a).1 =
      (coordinateTateObjectComparison T A m i).hom.hom a := rfl

/-- External evaluation is natural for every rational correspondence,
including empty endpoints, mixed dimensions, and unequal integer Tate indices. -/
theorem coordinateTateRepresentedEvaluation_naturality (A B : V) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n) :
    (coordinateTateProjectorRealization T).map
        ((Idempotents.toKaroubi (GradedCategory k)).map c) i ≫
          (coordinateTateRepresentedEvaluation T B n i).hom =
      (coordinateTateRepresentedEvaluation T A m i).hom ≫
        coordinateTateRepresentedMap T A B m n i c := by
  apply ModuleCat.hom_ext
  ext a
  change (coordinateTateObjectComparison T B n i).inv.hom
      ((coordinateTateMap T c i).hom a.1) =
    (coordinateTateObjectComparison T B n i).inv.hom
      ((coordinateTateMap T c i).hom
        ((coordinateTateObjectComparison T A m i).hom.hom
          ((coordinateTateObjectComparison T A m i).inv.hom a.1)))
  simp

open scoped TensorProduct in
/-- On equidimensional representations, pure external tensors compute by the
retained graded rational push-pull, in exactly the existing Tate coordinates. -/
theorem coordinateTateRepresentedMap_tmul {A B : V} {d e : ℕ}
    (hA : T.IsNonemptyEquidimensional A d)
    (hB : T.IsNonemptyEquidimensional B e) (m n i : ℤ)
    (c : representedObject T A m ⟶ representedObject T B n)
    (a : Hgrade A (i + 2 * m)) (t : Tate.Power F TateLine m) :
    (coordinateTateRepresentedMap T A B m n i c).hom (ULift.up a ⊗ₜ[F] t) =
      (Tate.trivialization T.tateLine_rank (presentedModule T B (i + 2 * n)) n).symm
        (Tate.coordinate T.tateLine_rank m t •
          ULift.up (T.gradedCorrespondenceAction hA hB m n i c a)) := by
  rw [coordinateTateRepresentedMap_eq,
    representedMap_eq_gradedCorrespondenceAction T hA hB]
  exact Tate.coordinateModuleMap_tmul _ _ _ _ _ _

end StratifiedAction

/-- The represented correspondence action with an additional, fixed external
Tate twist. Its degree `i` object is `H^(i+2m)(X) ⊗ F(n)`, using actual tensor
powers of the line (or its dual). The external index `n` is independent of the
motivic index `m`; this is not yet descent to all of `GradedCategory`. -/
def externalTateActionFunctor (n : ℤ) :
    T.EquidimensionalCorrespondences ⥤
      GradedObject ℤ (ModuleCat.{max v w} F) where
  obj X i := ModuleCat.of F
    (Tate.Twist F TateLine (Hgrade X.variety (i + 2 * X.twist)) n)
  map c i := ModuleCat.ofHom
    (Tate.twistMap (T.equidimensionalActionFunctor.map c i).hom n)
  map_id := by
    intro X
    funext i
    apply ModuleCat.hom_ext
    ext a t
    change (T.equidimensionalActionFunctor.map (𝟙 X) i).hom a ⊗ₜ[F] t = a ⊗ₜ[F] t
    rw [T.equidimensionalActionFunctor.map_id]
    rfl
  map_comp := by
    intro X Y Z c c'
    funext i
    apply ModuleCat.hom_ext
    ext a t
    change (T.equidimensionalActionFunctor.map (c ≫ c') i).hom a ⊗ₜ[F] t = _
    rw [T.equidimensionalActionFunctor.map_comp]
    rfl

open scoped TensorProduct in
/-- Comparison of external and untwisted actions, on genuine pure tensors. -/
@[simp] theorem externalTateActionFunctor_map_tmul (n : ℤ)
    {X Y : T.EquidimensionalCorrespondences} (c : X ⟶ Y) (i : ℤ)
    (a : Hgrade X.variety (i + 2 * X.twist)) (t : Tate.Power F TateLine n) :
    ((T.externalTateActionFunctor n).map c i).hom (a ⊗ₜ[F] t) =
      T.gradedCorrespondenceAction X.equidimensional Y.equidimensional
        X.twist Y.twist i c.hom a ⊗ₜ[F] t := rfl

/-- The action functor uses exactly the previously specified rational action. -/
theorem equidimensionalActionFunctor_map_apply
    {X Y : T.EquidimensionalCorrespondences} (c : X ⟶ Y) (i : ℤ)
    (a : Hgrade X.variety (i + 2 * X.twist)) :
    (((T.equidimensionalActionFunctor.map c) i).hom a).1 =
      T.rationalCorrespondenceAction X.equidimensional Y.equidimensional
        (Y.twist - X.twist) c.hom a := rfl

/-- The concrete action is additive in every rational correspondence. -/
instance equidimensionalActionFunctorAdditive : T.equidimensionalActionFunctor.Additive where
  map_add := by
    intro X Y c c'
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change T.rationalCorrespondenceAction X.equidimensional Y.equidimensional _
      (c.hom + c'.hom) a.1 = _
    exact congrArg (fun f : H X.variety →ₗ[F] H Y.variety ↦ f a.1)
      ((T.rationalCorrespondenceAction X.equidimensional Y.equidimensional
        (Y.twist - X.twist)).map_add c.hom c'.hom)

/-- The concrete action is rational-linear. -/
instance equidimensionalActionFunctorLinear : T.equidimensionalActionFunctor.Linear ℚ where
  map_smul {X Y} c q := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change T.rationalCorrespondenceAction _ _ _ (q • c.hom) a.1 = _
    exact congrArg (fun f : H X.variety →ₗ[F] H Y.variety ↦ f a.1)
      ((T.rationalCorrespondenceAction X.equidimensional Y.equidimensional
        (Y.twist - X.twist)).map_smul q c.hom)

/-- Realize projectors on represented equidimensional schemes by their actual
cohomological images, and morphisms by restriction of the push-pull action. -/
def equidimensionalProjectorRealization :
    Idempotents.Karoubi T.EquidimensionalCorrespondences ⥤
      GradedObject ℤ (ModuleCat.{v} F) :=
  ChowMotive.projectorImageRealization T.equidimensionalActionFunctor

/-- Projector images retain the rational linearity of the push-pull action. -/
instance equidimensionalProjectorRealizationLinear :
    T.equidimensionalProjectorRealization.Linear ℚ := by
  dsimp [equidimensionalProjectorRealization]
  infer_instance

/-- The morphism on projector images is the restriction of the original action. -/
theorem equidimensionalProjectorRealization_map_apply
    {M N : Idempotents.Karoubi T.EquidimensionalCorrespondences}
    (c : M ⟶ N) (i : ℤ)
    (a : ChowMotive.projectorImage T.equidimensionalActionFunctor M i) :
    (((T.equidimensionalProjectorRealization.map c) i).hom a).1 =
      (T.equidimensionalActionFunctor.map c.f i).hom a.1 := rfl

/-- Identity projectors recover the specified, Tate-shifted cohomology by explicit
inclusion and the identity map into its full range. -/
def equidimensionalProjectorEvaluation :
    Idempotents.toKaroubi T.EquidimensionalCorrespondences ⋙
      T.equidimensionalProjectorRealization ≅ T.equidimensionalActionFunctor :=
  ChowMotive.projectorImageRealizationToKaroubiIso T.equidimensionalActionFunctor

/-- The component of canonical projector evaluation. The inverse sends `a` to
`a` in the full image of the identity; it is not extracted from a bijectivity
or an existence assertion. This works in every integral Tate index. -/
def equidimensionalEvaluationEquiv (X : T.EquidimensionalCorrespondences) (i : ℤ) :
    ChowMotive.projectorImage T.equidimensionalActionFunctor
        ((Idempotents.toKaroubi T.EquidimensionalCorrespondences).obj X) i ≃ₗ[F]
      Hgrade X.variety (i + 2 * X.twist) where
  toFun a := (T.equidimensionalProjectorEvaluation.hom.app X i).hom a
  invFun a := (T.equidimensionalProjectorEvaluation.inv.app X i).hom a
  left_inv a := congrArg (fun f ↦ (f i).hom a)
    (T.equidimensionalProjectorEvaluation.app X).hom_inv_id
  right_inv a := congrArg (fun f ↦ (f i).hom a)
    (T.equidimensionalProjectorEvaluation.app X).inv_hom_id
  map_add' a b := map_add (T.equidimensionalProjectorEvaluation.hom.app X i).hom a b
  map_smul' r a := map_smul (T.equidimensionalProjectorEvaluation.hom.app X i).hom r a

/-- Forward evaluation is the existing natural comparison on identity projectors. -/
@[simp] theorem equidimensionalEvaluationEquiv_apply
    (X : T.EquidimensionalCorrespondences) (i : ℤ)
    (a : ChowMotive.projectorImage T.equidimensionalActionFunctor
      ((Idempotents.toKaroubi T.EquidimensionalCorrespondences).obj X) i) :
    T.equidimensionalEvaluationEquiv X i a =
      (T.equidimensionalProjectorEvaluation.hom.app X i).hom a := rfl

/-- The explicit inverse is the inverse of the same natural comparison. -/
@[simp] theorem equidimensionalEvaluationEquiv_symm_apply
    (X : T.EquidimensionalCorrespondences) (i : ℤ)
    (a : Hgrade X.variety (i + 2 * X.twist)) :
    (T.equidimensionalEvaluationEquiv X i).symm a =
      (T.equidimensionalProjectorEvaluation.inv.app X i).hom a := rfl

/-- Evaluation intertwines every rational correspondence, not just scheme graphs. -/
theorem equidimensionalEvaluationEquiv_naturality
    {X Y : T.EquidimensionalCorrespondences} (c : X ⟶ Y) (i : ℤ)
    (a : ChowMotive.projectorImage T.equidimensionalActionFunctor
      ((Idempotents.toKaroubi T.EquidimensionalCorrespondences).obj X) i) :
    T.equidimensionalEvaluationEquiv Y i
        ((T.equidimensionalProjectorRealization.map
          ((Idempotents.toKaroubi T.EquidimensionalCorrespondences).map c) i).hom a) =
      (T.equidimensionalActionFunctor.map c i).hom
        (T.equidimensionalEvaluationEquiv X i a) :=
  congrArg (fun f ↦ (f i).hom a)
    (T.equidimensionalProjectorEvaluation.hom.naturality c)

namespace RepresentedTensor

open scoped TensorProduct DirectSum

include T

/-- Cohomology of a represented scheme with motivic index `m`.
No realization or monoidal structure is assumed. -/
def cohomology
    (_T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    (X : V) (m : ℤ) : GradedObject ℤ (ModuleCat F) :=
  fun i ↦ ModuleCat.of F (Hgrade X (i + 2 * m))

/-- The prescribed exterior product on one homogeneous pair. The equality `h`
only transports the degree; the underlying map is exactly `T.kunnethMap`. -/
def component (X Y : V) (m n i j r : ℤ) (h : i + j = r) :
    cohomology T X m i ⊗ cohomology T Y n j ⟶
      cohomology T (product X Y) (m + n) r := by
  let f := (T.kunnethMap X Y).comp
    (TensorProduct.map (Hgrade X (i + 2 * m)).subtype
      (Hgrade Y (j + 2 * n)).subtype)
  let g : Hgrade X (i + 2 * m) ⊗[F] Hgrade Y (j + 2 * n) →ₗ[F]
      Hgrade (product X Y) (r + 2 * (m + n)) :=
    f.codRestrict _ (by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simpa using (Hgrade (product X Y) (r + 2 * (m + n))).zero_mem
      | tmul a b =>
          change T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y)) ∈ _
          have hd : (i + 2 * m) + (j + 2 * n) = r + 2 * (m + n) := by omega
          exact hd ▸ T.kunnethMap_mem X Y (i + 2 * m) (j + 2 * n) a b
      | add a b ha hb =>
          simpa only [map_add] using
            (Hgrade (product X Y) (r + 2 * (m + n))).add_mem ha hb)
  exact ModuleCat.ofHom g

/-- Formula on pure tensors, including the geometric pullback/cup description. -/
@[simp] theorem component_tmul (X Y : V) (m n i j r : ℤ) (h : i + j = r)
    (a : Hgrade X (i + 2 * m)) (b : Hgrade Y (j + 2 * n)) :
    ((component T X Y m n i j r h).hom
      (a ⊗ₜ[F] b)).val =
        T.pullback (fst X Y) a * T.pullback (snd X Y) b := by
  change T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y)) = _
  exact T.kunnethMap_tmul X Y a b

/-- Fixed-total-degree Künneth comparison: the source is the coproduct over
exactly the pairs `i + j = r`, rather than a coproduct over all total degrees.
It applies to every represented scheme, including empty and mixed-dimensional
ones, and to arbitrary integer motivic indices. -/
def comparison (X Y : V) (m n r : ℤ) :
    GradedObject.Monoidal.tensorObj (cohomology T X m) (cohomology T Y n) r ⟶
      cohomology T (product X Y) (m + n) r :=
  tensorObjDesc fun i j h ↦ component T X Y m n i j r h

/-- Each homogeneous summand is the specified exterior product. -/
@[reassoc (attr := simp)] theorem ι_comparison
    (X Y : V) (m n i j r : ℤ) (h : i + j = r) :
    ιTensorObj (cohomology T X m) (cohomology T Y n) i j r h ≫
        comparison T X Y m n r = component T X Y m n i j r h :=
  ι_tensorObjDesc _ i j h

/-- The summand formula uniquely characterizes the assembled comparison. -/
theorem comparison_unique (X Y : V) (m n r : ℤ)
    (f : GradedObject.Monoidal.tensorObj (cohomology T X m) (cohomology T Y n) r ⟶
      cohomology T (product X Y) (m + n) r)
    (hf : ∀ i j (h : i + j = r),
      ιTensorObj (cohomology T X m) (cohomology T Y n) i j r h ≫ f =
        component T X Y m n i j r h) :
    f = comparison T X Y m n r := by
  apply tensorObj_ext
  intro i j h
  exact (hf i j h).trans (ι_comparison T X Y m n i j r h).symm

/-- The assembled comparison has the prescribed formula on every pure tensor. -/
theorem comparison_tmul (X Y : V) (m n i j r : ℤ) (h : i + j = r)
    (a : Hgrade X (i + 2 * m)) (b : Hgrade Y (j + 2 * n)) :
    ((comparison T X Y m n r).hom
      ((ιTensorObj (cohomology T X m) (cohomology T Y n) i j r h).hom
        (a ⊗ₜ[F] b))).val =
      T.pullback (fst X Y) a * T.pullback (snd X Y) b := by
  change (((ιTensorObj (cohomology T X m) (cohomology T Y n) i j r h ≫
    comparison T X Y m n r).hom) (a ⊗ₜ[F] b)).val = _
  rw [ι_comparison]
  exact component_tmul T X Y m n i j r h a b

/-- Untwisting the supplied Künneth axiom proves bijectivity of the actual
exterior product; no inverse is selected here. -/
theorem totalComparison_bijective (X Y : V) :
    Function.Bijective (T.kunnethMap X Y) := by
  let eX := Tate.trivialization T.tateLine_rank (H X) 0
  let eY := Tate.trivialization T.tateLine_rank (H Y) 0
  let eP := Tate.trivialization T.tateLine_rank (H (product X Y)) (0 + 0)
  let eXY := TensorProduct.congr eX eY
  have h : Function.Bijective
      (eP.symm ∘ (T.kunnethMap X Y) ∘ eXY) := by
    have h := T.kunnethMap_fixedTwists X Y 0 0
    rw [Tate.tensorMap_eq_trivialization] at h
    exact h
  have h' : Function.Bijective ((T.kunnethMap X Y) ∘ eXY) :=
    (Function.Bijective.of_comp_iff' eP.symm.bijective _).mp h
  exact (Function.Bijective.of_comp_iff _ eXY.bijective).mp h'

/-- Decompose total cohomology in the shifted motivic coordinates. -/
def shiftedDecomposition
    (_T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) (m : ℤ) :
    H X ≃ₗ[F] ⨁ i : ℤ, Hgrade X (i + 2 * m) :=
  (DirectSum.decomposeLinearEquiv (Hgrade X)).trans
    (DirectSum.lequivCongrLeft F (Equiv.addRight (2 * m)).symm)

@[simp] theorem shiftedDecomposition_coe (X : V) (m i : ℤ)
    (a : Hgrade X (i + 2 * m)) :
    shiftedDecomposition T X m a = DirectSum.lof F _ _ i a := by
  change DirectSum.lequivCongrLeft F (Equiv.addRight (2 * m)).symm
    (DirectSum.decomposeLinearEquiv (Hgrade X) a) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  exact DirectSum.lequivCongrLeft_lof F
    (M := fun p : ℤ ↦ ↥(Hgrade X p))
    (e := (Equiv.addRight (2 * m)).symm) (i := i + 2 * m) (k := i)
    rfl a a (by rfl)

/-- Distribute the tensor product over the two shifted decompositions. -/
def tensorDecomposition (X Y : V) (m n : ℤ) :
    H X ⊗[F] H Y ≃ₗ[F]
      ⨁ ij : ℤ × ℤ, Hgrade X (ij.1 + 2 * m) ⊗[F] Hgrade Y (ij.2 + 2 * n) :=
  (TensorProduct.congr (shiftedDecomposition T X m)
    (shiftedDecomposition T Y n)).trans
      (TensorProduct.directSum F F _ _)

@[simp] theorem tensorDecomposition_tmul (X Y : V) (m n i j : ℤ)
    (a : Hgrade X (i + 2 * m)) (b : Hgrade Y (j + 2 * n)) :
    tensorDecomposition T X Y m n ((a : H X) ⊗ₜ[F] (b : H Y)) =
      DirectSum.lof F _ _ (i, j) (a ⊗ₜ[F] b) := by
  simp [tensorDecomposition]

/-- Künneth in bidegree coordinates. Its inverse comes from the proved
bijectivity of the specified total exterior product. -/
def totalBidegreesEquiv (X Y : V) (m n : ℤ) :
    (⨁ ij : ℤ × ℤ, Hgrade X (ij.1 + 2 * m) ⊗[F] Hgrade Y (ij.2 + 2 * n)) ≃ₗ[F]
      H (product X Y) :=
  (tensorDecomposition T X Y m n).symm.trans
    (LinearEquiv.ofBijective (T.kunnethMap X Y) (totalComparison_bijective T X Y))

@[simp] theorem totalBidegreesEquiv_lof_tmul (X Y : V) (m n i j : ℤ)
    (a : Hgrade X (i + 2 * m)) (b : Hgrade Y (j + 2 * n)) :
    totalBidegreesEquiv T X Y m n (DirectSum.lof F _ _ (i, j) (a ⊗ₜ[F] b)) =
      T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y)) := by
  change T.kunnethMap X Y ((tensorDecomposition T X Y m n).symm _) = _
  rw [← tensorDecomposition_tmul T X Y m n i j a b, LinearEquiv.symm_apply_apply]

/-- Retain exactly the bidegrees of total degree `r`, using their coproduct
injections. All other summands map to zero. -/
def selectTotalDegree (X Y : V) (m n r : ℤ) :
    (⨁ ij : ℤ × ℤ, Hgrade X (ij.1 + 2 * m) ⊗[F] Hgrade Y (ij.2 + 2 * n)) →ₗ[F]
      ↥(GradedObject.Monoidal.tensorObj (cohomology T X m)
        (cohomology T Y n) r : ModuleCat F) :=
  DirectSum.toModule F _ _ fun ij ↦
    if h : ij.1 + ij.2 = r then
      (ιTensorObj (cohomology T X m) (cohomology T Y n) ij.1 ij.2 r h).hom
    else 0

/-- Exterior product after selecting a total degree is the homogeneous
projection of the total Künneth map. -/
theorem comparison_selectTotalDegree (X Y : V) (m n r : ℤ) :
    ((Hgrade (product X Y) (r + 2 * (m + n))).subtype.comp
      (comparison T X Y m n r).hom).comp (selectTotalDegree T X Y m n r) =
    (GradedAlgebra.proj (Hgrade (product X Y)) (r + 2 * (m + n))).comp
      (totalBidegreesEquiv T X Y m n).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro ij
  rcases ij with ⟨i, j⟩
  apply TensorProduct.ext
  ext a b
  have hk := T.kunnethMap_mem X Y (i + 2 * m) (j + 2 * n) a b
  by_cases h : i + j = r
  · have hd : (i + 2 * m) + (j + 2 * n) = r + 2 * (m + n) := by omega
    have hp := DirectSum.decompose_of_mem_same (Hgrade (product X Y)) (hd ▸ hk)
    change (((comparison T X Y m n r).hom
      (selectTotalDegree T X Y m n r
        (DirectSum.lof F _ _ (i, j) (a ⊗ₜ[F] b)))).val) =
      GradedAlgebra.proj (Hgrade (product X Y)) (r + 2 * (m + n))
        (totalBidegreesEquiv T X Y m n
          (DirectSum.lof F _ _ (i, j) (a ⊗ₜ[F] b)))
    simp only [selectTotalDegree, DirectSum.toModule_lof, dif_pos h,
      totalBidegreesEquiv_lof_tmul]
    erw [comparison_tmul]
    exact (T.kunnethMap_tmul X Y a b).symm.trans hp.symm
  · have hd : (i + 2 * m) + (j + 2 * n) ≠ r + 2 * (m + n) := by omega
    have hp := DirectSum.decompose_of_mem_ne (Hgrade (product X Y)) hk hd
    simpa [selectTotalDegree, h, LinearMap.comp_apply,
      GradedAlgebra.proj_apply] using hp.symm

/-- The actual inverse: undo total Künneth, decompose both factors, and retain
only summands whose motivic degrees add to `r`. -/
def comparisonInv (X Y : V) (m n r : ℤ) :
    cohomology T (product X Y) (m + n) r ⟶
      GradedObject.Monoidal.tensorObj (cohomology T X m) (cohomology T Y n) r :=
  ModuleCat.ofHom (((selectTotalDegree T X Y m n r).comp
    (totalBidegreesEquiv T X Y m n).symm.toLinearMap).comp
      (Hgrade (product X Y) (r + 2 * (m + n))).subtype)

/-- The inverse recovers every tensor summand. -/
theorem comparison_hom_inv_id (X Y : V) (m n r : ℤ) :
    comparison T X Y m n r ≫ comparisonInv T X Y m n r = 𝟙 _ := by
  apply tensorObj_ext
  intro i j h
  rw [← Category.assoc, ι_comparison]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext a b
  change Hgrade X (i + 2 * m) at a
  change Hgrade Y (j + 2 * n) at b
  change selectTotalDegree T X Y m n r
    ((totalBidegreesEquiv T X Y m n).symm
      (((component T X Y m n i j r h).hom (a ⊗ₜ[F] b)).val)) = _
  have hc : (((component T X Y m n i j r h).hom (a ⊗ₜ[F] b)).val) =
      T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y)) := rfl
  rw [hc, ← totalBidegreesEquiv_lof_tmul T X Y m n i j a b,
    LinearEquiv.symm_apply_apply]
  simp only [selectTotalDegree, DirectSum.toModule_lof, dif_pos h,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
  rfl

/-- The inverse reconstructs every homogeneous product class. -/
theorem comparison_inv_hom_id (X Y : V) (m n r : ℤ) :
    comparisonInv T X Y m n r ≫ comparison T X Y m n r = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Hgrade (product X Y) (r + 2 * (m + n)) at a
  apply Subtype.ext
  change (((Hgrade (product X Y) (r + 2 * (m + n))).subtype.comp
    (comparison T X Y m n r).hom).comp (selectTotalDegree T X Y m n r))
      ((totalBidegreesEquiv T X Y m n).symm a) = a.val
  erw [comparison_selectTotalDegree T X Y m n r]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ a.property]

/-- The fixed-total-degree comparison with its constructed inverse. -/
def comparisonIso (X Y : V) (m n r : ℤ) :
    GradedObject.Monoidal.tensorObj (cohomology T X m) (cohomology T Y n) r ≅
      cohomology T (product X Y) (m + n) r where
  hom := comparison T X Y m n r
  inv := comparisonInv T X Y m n r
  hom_inv_id := comparison_hom_inv_id T X Y m n r
  inv_hom_id := comparison_inv_hom_id T X Y m n r

/-- Künneth invertibility belongs to the assembled comparison; no claim of
invertibility is made for a single bidegree component. -/
theorem comparison_isIso (X Y : V) (m n r : ℤ) :
    IsIso (comparison T X Y m n r) := (comparisonIso T X Y m n r).isIso_hom

/-- Assemble the proved comparisons as an isomorphism of graded objects. -/
def tensorComparisonIso (X Y : V) (m n : ℤ) :
    GradedObject.Monoidal.tensorObj (cohomology T X m) (cohomology T Y n) ≅
      cohomology T (product X Y) (m + n) :=
  GradedObject.isoMk _ _ fun r ↦ comparisonIso T X Y m n r

@[simp] theorem tensorComparisonIso_hom (X Y : V) (m n r : ℤ) :
    (tensorComparisonIso T X Y m n).hom r = comparison T X Y m n r := rfl

/-- The two projections to the represented point coincide by its terminality. -/
theorem point_projections_eq : fst point point = snd point point := by
  letI := T.scheme_fullyFaithful.faithful
  apply T.scheme.map_injective
  apply (cancel_mono T.schemePoint.hom).mp
  exact Over.mkIdTerminal.hom_ext _ _

/-- Applying the point trace to the first tensor factor identifies every class
with a scalar multiple of the unit, up to the nonzero trace of the unit. -/
theorem point_trace_smul (a : H point) :
    T.integral T.point_isNonemptyEquidimensional 1 • a =
      T.integral T.point_isNonemptyEquidimensional a • (1 : H point) := by
  have h : a ⊗ₜ[F] (1 : H point) = (1 : H point) ⊗ₜ[F] a := by
    apply (totalComparison_bijective T point point).injective
    simp only [T.kunnethMap_tmul, map_one, mul_one, one_mul, point_projections_eq T]
  have h' := congrArg
    (fun t ↦ TensorProduct.lid F (H point)
      (TensorProduct.map (T.integral T.point_isNonemptyEquidimensional)
        (LinearMap.id : H point →ₗ[F] H point) t)) h
  simpa using h'.symm

/-- Normalization of the point class makes the trace of the unit nonzero. -/
theorem point_trace_one_ne_zero :
    T.integral T.point_isNonemptyEquidimensional 1 ≠ 0 := by
  intro h
  have h' := point_trace_smul T (T.cycleClass point (1 : CHgrade point 0))
  rw [h, zero_smul, T.point_normalization, one_smul] at h'
  have hn : (1 : F) = 0 := by
    rw [← T.point_normalization]
    have : Subsingleton (H point) := subsingleton_of_zero_eq_one h'
    rw [Subsingleton.elim (T.cycleClass point (1 : CHgrade point 0)) 0, map_zero]
  exact one_ne_zero hn

/-- The normalized trace is an explicit scalar coordinate on point cohomology. -/
def pointCoordinate : H point →ₗ[F] F :=
  (T.integral T.point_isNonemptyEquidimensional 1)⁻¹ •
    T.integral T.point_isNonemptyEquidimensional

/-- The scalar coordinate reconstructs every point class. -/
theorem pointCoordinate_smul_one (a : H point) :
    pointCoordinate T a • (1 : H point) = a := by
  have h := congrArg
    (fun b : H point ↦ (T.integral T.point_isNonemptyEquidimensional 1)⁻¹ • b)
    (point_trace_smul T a)
  simpa [pointCoordinate, smul_smul, point_trace_one_ne_zero T] using h.symm

/-- The scalar coordinate sends the unit to one. -/
@[simp] theorem pointCoordinate_one : pointCoordinate T 1 = 1 := by
  simp [pointCoordinate, point_trace_one_ne_zero T]

/-- Point cohomology in nonzero degree is zero, by trace vanishing and the
explicit scalar coordinate. -/
theorem point_grade_eq_zero (r : ℤ) (hr : r ≠ 0) (a : Hgrade point r) : a = 0 := by
  apply Subtype.ext
  have ht : T.integral T.point_isNonemptyEquidimensional a = 0 :=
    T.integral_vanishes T.point_isNonemptyEquidimensional r (by simpa using hr) a
  have h := pointCoordinate_smul_one T (a : H point)
  simpa [pointCoordinate, ht] using h.symm

/-- The degree-zero point map sends a scalar to that scalar times `1`. -/
def pointUnitHom : 𝟙_ (ModuleCat F) ⟶
    cohomology T point 0 0 :=
  ModuleCat.ofHom
    { toFun := fun a ↦ a • (1 : Hgrade point 0)
      map_add' := by intros; exact add_smul _ _ _
      map_smul' := by intros; exact mul_smul _ _ _ }

@[simp] theorem pointUnitHom_apply (a : F) :
    ((pointUnitHom T).hom a).val = a • (1 : H point) := rfl

/-- The point unit in every degree. Away from zero its source is initial, so
there is a unique map; the zero component is the actual algebra unit. -/
def unitComparison :
    (tensorUnit : GradedObject ℤ (ModuleCat F)) ⟶
      cohomology T point 0 := fun r ↦
  if h : r = 0 then
    eqToHom (congrArg (fun i ↦
      (tensorUnit : GradedObject ℤ (ModuleCat F)) i) h) ≫
      tensorUnit₀.hom ≫ pointUnitHom T ≫
        eqToHom (congrArg (cohomology T point 0) h.symm)
  else (isInitialTensorUnitApply r h).to _

/-- At degree zero the graded unit comparison is scalar multiplication by `1`. -/
@[simp] theorem unitComparison_zero :
    unitComparison T 0 = tensorUnit₀.hom ≫ pointUnitHom T := by
  simp [unitComparison]

/-- Every other unit component is the unique map from the initial object. -/
theorem unitComparison_of_ne (r : ℤ) (h : r ≠ 0) :
    unitComparison T r = (isInitialTensorUnitApply r h).to _ := by
  simp [unitComparison, h]

/-- The inverse at degree zero is the explicit normalized trace. -/
def pointUnitInv : cohomology T point 0 0 ⟶ 𝟙_ (ModuleCat F) :=
  ModuleCat.ofHom ((pointCoordinate T).comp (Hgrade point 0).subtype)

/-- The scalar unit and normalized trace are mutually inverse. -/
def pointUnitIso : 𝟙_ (ModuleCat F) ≅ cohomology T point 0 0 where
  hom := pointUnitHom T
  inv := pointUnitInv T
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change pointCoordinate T (a • (1 : H point)) = a
    simp
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact pointCoordinate_smul_one T (a : Hgrade point 0).val

/-- The point comparison is invertible in each degree. The statement concerns
only the canonical unit map defined above, using the explicit degree-zero
inverse and vanishing in all other degrees. -/
theorem unitComparison_isIso (r : ℤ) : IsIso (unitComparison T r) := by
  by_cases hr : r = 0
  · subst r
    rw [unitComparison_zero]
    letI : IsIso (pointUnitHom T) := (pointUnitIso T).isIso_hom
    infer_instance
  · rw [unitComparison_of_ne T r hr]
    have hzero : IsZero (cohomology T point 0 r) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      change Subsingleton (Hgrade point (r + 2 * 0))
      simp only [mul_zero, add_zero]
      exact ⟨fun a b ↦ (point_grade_eq_zero T r hr a).trans
        (point_grade_eq_zero T r hr b).symm⟩
    exact isIso_of_isInitial (isInitialTensorUnitApply r hr) hzero.isInitial _

/-- The graded point unit, inverting only its specified and proved canonical
comparison. No monoidal structure on a realization is assumed. -/
def unitComparisonIso :
    (tensorUnit : GradedObject ℤ (ModuleCat F)) ≅ cohomology T point 0 :=
  GradedObject.isoMk _ _ fun r ↦ by
    letI := unitComparison_isIso T r
    exact asIso (unitComparison T r)

@[simp] theorem unitComparisonIso_hom (r : ℤ) :
    (unitComparisonIso T).hom r = unitComparison T r := rfl

end RepresentedTensor

end CorrespondenceAction

section MotivicComparison

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)


local instance compatibilityIdentityBivariant (X : SchemeOverField k)
    [LocallyOfFiniteType X.hom] (i : ℤ) :
    AddCommGroup (BivariantClass (fun _ ↦ 0) (𝟙 X) i) :=
  BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) i

local instance compatibilitySmooth (X : V) : Smooth (T.scheme.obj X).hom :=
  T.smooth X

local instance compatibilityProjective (X : V) : Projective (T.scheme.obj X).hom :=
  T.projective X

/-- Bundle the represented scheme, using its stored smoothness and projectivity. -/
def motivicGeometricObject (X : V) : Correspondence.Category k :=
  ⟨T.scheme.obj X, T.smooth X, T.projective X⟩

open scoped TensorProduct in
/-- The specified geometric Chow comparison followed by rationalization and
its canonical correspondence map. Only the forward map is used. -/
def motivicGeometricCycle (X : V) (i : ℤ) (a : CHgrade X i) :
    Correspondence.Rational (SchemeOverField.point k) (T.scheme.obj X) i :=
  Correspondence.cohomologyEquiv (T.scheme.obj X) i
    (1 ⊗ₜ[ℤ] T.chowComparison.operational X i a)

local instance compatibilityPointSmooth :
    Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := by
  change Smooth (𝟙 (Spec (CommRingCat.of k)))
  infer_instance

local instance compatibilityPointProjective :
    Projective (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := by
  change Projective (𝟙 (Spec (CommRingCat.of k)))
  infer_instance

local instance compatibilityProductSmooth (X Y : V) :
    Smooth (T.scheme.obj X ⨯ T.scheme.obj Y).hom :=
  (Correspondence.Category.product (T.motivicGeometricObject X)
    (T.motivicGeometricObject Y)).property.1

local instance compatibilityProductProjective (X Y : V) :
    Projective (T.scheme.obj X ⨯ T.scheme.obj Y).hom :=
  (Correspondence.Category.product (T.motivicGeometricObject X)
    (T.motivicGeometricObject Y)).property.2

open scoped TensorProduct

/-- Compatibility with the canonical motivic operations on the schemes stored by
`T`. The normalization and homogeneous comparison are explicit witness data;
this record does not construct a realization from an existence theorem. Every
law uses the specified geometric maps, rather than an arbitrary product or
Chow isomorphism. This owner is independent of bundled theory presentations
and of `SchemeClassical.Correspondence`. -/
structure MotivicCompatibility
    (G : Idempotents.Karoubi (GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (linear : G.Linear ℚ) (monoidal : G.Monoidal) where
  /-- Coherent Tate coordinates for the supplied realization. -/
  normalization : MotivicRealization.TateNormalization G
  normalization_coherent :
    letI := monoidal
    normalization.Coherent
  /-- Homogeneous comparison data, subject to the compatibility laws below. -/
  comparison : ∀ X i, Hgrade X i ≃ₗ[F]
    (G.obj (ChowMotive.h (T.scheme.obj X))) i
  /-- Pullback is exactly the realization of the graph of the stored scheme map. -/
  pullback : ∀ {X Y : V} (f : X ⟶ Y) i (a : Hgrade Y i),
    comparison X i
        ⟨T.pullback f a, (T.pullback f).map_mem a.property⟩ =
      (MotivicRealization.pullback G (T.scheme.map f) i)
        (comparison Y i a)
  /-- The multiplicative unit is the realized structure morphism. -/
  unit :
    letI := monoidal
    ∀ X, comparison X 0 (1 : Hgrade X 0) =
      (MotivicRealization.cohomologyUnit G (T.scheme.obj X) 0)
        ((tensorUnit₀ (C := ModuleCat F) (I := ℤ)).inv 1)
  /-- Multiplication is the monoidal image of the geometric diagonal. -/
  mul :
    letI := monoidal
    ∀ X i j (a : Hgrade X i) (b : Hgrade X j),
      comparison X (i + j)
          ⟨(a : H X) * b, SetLike.mul_mem_graded a.property b.property⟩ =
        (MotivicRealization.cupProductComponent G
          (T.scheme.obj X) i j).hom
          (comparison X i a ⊗ₜ[F] comparison X j b)
  /-- The point comparison uses the stored geometric isomorphism to Spec(k). -/
  point :
    letI := monoidal
    comparison point 0 (1 : Hgrade point 0) =
      (MotivicRealization.pullback G T.schemePoint.hom 0)
        ((MotivicRealization.cohomologyUnit G
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))) 0)
          ((tensorUnit₀ (C := ModuleCat F) (I := ℤ)).inv 1))
  /-- Künneth is the canonical monoidal product comparison, transported by the
  stored geometric product isomorphism. Hence both projections are fixed. -/
  products :
    letI := monoidal
    ∀ X Y i j (a : Hgrade X i) (b : Hgrade Y j),
      comparison (product X Y) (i + j)
          ⟨T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y)),
            T.kunnethMap_mem X Y i j a b⟩ =
        (MotivicRealization.pullback G (T.schemeProduct X Y).hom (i + j))
          ((MotivicRealization.geometricKunnethIso G
              (T.motivicGeometricObject X) (T.motivicGeometricObject Y)).hom (i + j)
            ((ιTensorObj
                (G.obj (ChowMotive.h (T.scheme.obj X)))
                (G.obj (ChowMotive.h (T.scheme.obj Y)))
                i j (i + j) rfl).hom
              (comparison X i a ⊗ₜ[F] comparison Y j b)))
  /-- Cycle classes use the stored geometric Chow comparison, rationalization,
  and `G` applied to the resulting canonical `cycleMorphism`. -/
  cycleClass :
    letI := linear
    ∀ X i (a : CHgrade X i),
      comparison X (2 * i)
          ⟨T.cycleClass X a, T.cycleClass_mem X i a⟩ =
        (MotivicRealization.cycleClass G normalization
          (T.scheme.obj X) i (T.motivicGeometricCycle X i a)) 1
  /-- Trace is the normalized image of the actual fundamental Chow cycle.
  Nonemptiness and equidimensionality enter through `hX`, not through a choice. -/
  trace : ∀ X d (hX : T.IsNonemptyEquidimensional X d),
    letI : TopologicalSpace.EquidimensionalSpace (T.scheme.obj X).left :=
      (T.nonemptyEquidimensional_iff.mp hX).2.1
    ∀ a : Hgrade X (2 * (d : ℤ)),
      T.integral hX a =
        (MotivicRealization.integral G normalization (T.scheme.obj X) d
          ((T.dimension_eq X (T.nonemptyEquidimensional_iff.mp hX).1).trans
            (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞))
              (T.nonemptyEquidimensional_iff.mp hX).2.2)))
          (comparison X (2 * (d : ℤ)) a)

end MotivicComparison

/-- A scheme-valued classical Weil cohomology theory over an arbitrary field with
characteristic-zero coefficients determines a ℚ-linear strong monoidal realization of
Chow motives in graded `F`-modules, compatible with the Koszul symmetry and recovering
untwisted cohomology on every represented smooth projective scheme. -/
public theorem existsMotivicRealization
    {k : Type u} [Field k]
    {F : Type v} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {H : V → Type v} {CH : V → Type y}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
    {Hgrade : ∀ X, ℤ → Submodule F (H X)}
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) :
    ∃ (G : Idempotents.Karoubi (GradedCategory k) ⥤
        GradedObject ℤ (ModuleCat F))
      (monoidal : G.Monoidal)
      (comparison : ∀ X : V,
        ((fun i : ℤ ↦ ModuleCat.of F (Hgrade X (i))) :
            GradedObject ℤ (ModuleCat F)) ≅ G.obj (T.motive X)),
      G.Linear ℚ ∧
        ∀ X Y,
          (@Functor.Monoidal.μIso _ _ _ _ _ _ G monoidal X Y).hom ≫
              G.map (β_ X Y).hom =
            koszulBraidingHom (G.obj X) (G.obj Y) ≫
              (@Functor.Monoidal.μIso _ _ _ _ _ _ G monoidal Y X).hom := sorry

end WeilCohomology.SchemeClassicalTheory
