module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.WeilCohomology
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Invertible

/-!
# Explicit geometric calibration of a de Rham realization

The comparison is supplied as data. Its cohomological laws and its geometric
calibration are separate propositions about that very comparison. In particular,
`existsWeilTheory` does not supply an inhabitant of this API.

A de Rham cycle-class map on actual operational Chow groups is an explicit input;
this module neither constructs one from an existence theorem nor calls an arbitrary
such input canonical. The first-Chern square fixes its normalization against dlog.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham
namespace GeometricRealization

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] WeilCohomology.SchemeClassicalTheory.Object.hHgrade
  WeilCohomology.SchemeClassicalTheory.Object.hCHgrade

/-- Finite type is supplied by the represented schemes' projectivity. -/
local instance representedFiniteType (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (X : T.V) : LocallyOfFiniteType (T.theory.scheme.obj X).hom :=
  (T.theory.projective X).isProper.toLocallyOfFiniteType

/-- Named comparison data, without any existence or compatibility assertion. -/
structure Comparison (T : WeilCohomology.SchemeClassicalTheory.Object k k) where
  comparison : ∀ (X : T.V) (i n : ℤ),
    T.theory.twistedGrade X i n ≃ₗ[k]
      cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom i
  tate : T.TateLine ≃ₗ[k] k

/-- The four weak realization laws, attached to the specified comparison. -/
def RespectsCohomology (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) : Prop :=
  let S := T.theory.scheme
  (∀ (X Y : T.V) (f : X ⟶ Y) (i n : ℤ)
        (a : T.theory.twistedGrade Y i n),
       ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank (T.Hgrade X i) n)
          ((C.comparison X i n).symm
            ((Cohomology.pullbackOverField (k := k) (X := S.obj X) (Y := S.obj Y)
              (S.map f) i).hom (C.comparison Y i n a))) : T.H X) =
         T.theory.pullback f
           ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank (T.Hgrade Y i) n) a)) ∧
     (∀ X,
       ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank (T.Hgrade X 0) 0)
         ((C.comparison X 0 0).symm
           (ClassAction.cohomologyOneCanonical (S.obj X).hom)) : T.H X) = 1) ∧
     (∀ X i i' n n' (a : T.theory.twistedGrade X i n)
        (b : T.theory.twistedGrade X i' n'),
       ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank
           (T.Hgrade X (i + i')) (n + n'))
         ((C.comparison X (i + i') (n + n')).symm
           ((CanonicalAction.cupMorphism (S.obj X).hom i i').hom
             (TensorProduct.tmul (coefficientRing (S.obj X).hom)
               (C.comparison X i n a) (C.comparison X i' n' b)))) : T.H X) =
       ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank (T.Hgrade X i) n) a : T.H X) *
         ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank (T.Hgrade X i') n') b : T.H X)) ∧
     (∀ X i n (a : T.theory.twistedGrade X i n) (t : T.TateLine),
       C.comparison X i (n + 1) (T.theory.tateTwist X i n (TensorProduct.tmul k a t)) =
         C.tate t • C.comparison X i n a)

/-- Forgetting named comparison data recovers the existing weak realization predicate. -/
theorem realizesCohomology (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (h : RespectsCohomology T C) : RealizesCohomology T :=
  ⟨C.comparison, C.tate, h⟩

/-- Cycle-class data on genuine integral operational Chow cohomology.
Compatibility with a realization, and dlog normalization, are not data fields. -/
structure CycleClassData (T : WeilCohomology.SchemeClassicalTheory.Object k k) where
  cycleClass : ∀ (X : T.V) (i : ℤ),
    ChowCohomology.degree (fun _ ↦ 0) (T.theory.scheme.obj X).hom i →+
      cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom (2 * i)

/-- Geometric calibration uses the theory's genuine Chow certificate, its public
Tate-twisted cycle class, and the canonical de Rham dlog first Chern class.
Both squares use `C.comparison`; no independent cohomological comparison is hidden
in either field. The supplied cycle-class data remain explicit in the proposition. -/
structure RespectsGeometry (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) : Prop where
  /-- Comparison of actual Chow classes with the public twisted cycle class. -/
  cycle : ∀ (X : T.V) (i : ℤ) (a : T.CHgrade X i),
    C.comparison X (2 * i) i (T.theory.twistedCycleClass X i a) =
      D.cycleClass X i (T.theory.chowComparison.operational X i a)
  /-- The same comparison sends the geometric first Chern cycle to dlog c1. -/
  firstChern : ∀ (X : T.V) (L : (T.theory.scheme.obj X).left.Modules)
      [Scheme.Modules.Invertible L],
    C.comparison X 2 1
      (T.theory.twistedCycleClass X 1
        ((T.theory.chowComparison.operational X 1).symm
          (ChowCohomology.firstChernClass (fun _ ↦ 0)
            (T.theory.scheme.obj X).hom L))) =
      firstChernClass (T.theory.scheme.obj X).hom L

/-- In a calibrated realization the supplied geometric cycle map is normalized
on all invertible modules by the canonical dlog class. -/
theorem cycleClass_firstChern
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (X : T.V) (L : (T.theory.scheme.obj X).left.Modules)
    [Scheme.Modules.Invertible L] :
    D.cycleClass X 1 (ChowCohomology.firstChernClass (fun _ ↦ 0)
      (T.theory.scheme.obj X).hom L) =
        firstChernClass (T.theory.scheme.obj X).hom L := by
  have hc := h.cycle X 1 ((T.theory.chowComparison.operational X 1).symm
    (ChowCohomology.firstChernClass (fun _ ↦ 0) (T.theory.scheme.obj X).hom L))
  rw [AddEquiv.apply_symm_apply] at hc
  exact hc.symm.trans (h.firstChern X L)

/-- Transport the supplied cycle map along an equality identifying its represented
scheme. This is equality transport, with no choice of a new cycle map. -/
def CycleClassData.onRepresentative
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (D : CycleClassData T)
    (X : T.V) (Y : Over (Spec (CommRingCat.of k)))
    (hY : T.theory.scheme.obj X = Y) [LocallyOfFiniteType Y.hom] (i : ℤ) :
    ChowCohomology.degree (fun _ ↦ 0) Y.hom i →+
      cohomologyOverAffineBase (A := CommRingCat.of k) Y.hom (2 * i) := by
  subst Y
  exact D.cycleClass X i

/-- Equality transport retains the canonical dlog first-Chern square. -/
theorem cycleClass_onRepresentative_firstChern
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (X : T.V) (Y : Over (Spec (CommRingCat.of k)))
    (hY : T.theory.scheme.obj X = Y) [LocallyOfFiniteType Y.hom]
    (L : Y.left.Modules) [Scheme.Modules.Invertible L] :
    D.onRepresentative T X Y hY 1
      (ChowCohomology.firstChernClass (fun _ ↦ 0) Y.hom L) =
        firstChernClassOfPicard Y.hom (Scheme.Modules.picardClass L) := by
  subst Y
  exact cycleClass_firstChern T C D h X L

/-- Finite type is transported from projectivity of the represented scheme. -/
theorem representedFiniteType_of_eq
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (X : T.V)
    (Y : Over (Spec (CommRingCat.of k))) (hY : T.theory.scheme.obj X = Y) :
    LocallyOfFiniteType Y.hom := by
  subst Y
  exact representedFiniteType T X

/-- Normalization on the actual standard projective line and its canonical `𝒪(1)`.
The equality certificate identifies the represented scheme over `k`, including
its structure morphism; the line bundle is not an arbitrary invertible module. -/
theorem projectiveLine_O1_normalization
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (X : T.V)
    (hP1 : T.theory.scheme.obj X = Over.mk (ProjectiveSpace.toSpec k 1)) :
    letI : LocallyOfFiniteType (ProjectiveSpace.toSpec k 1) :=
      representedFiniteType_of_eq T X _ hP1
    D.onRepresentative T X (Over.mk (ProjectiveSpace.toSpec k 1)) hP1 1
      (ChowCohomology.firstChernClass (fun _ ↦ 0) (ProjectiveSpace.toSpec k 1)
        (ProjectiveSpace.twistingSheaf k 1 1)) =
      firstChernClassOfPicard (ProjectiveSpace.toSpec k 1)
        (Scheme.Modules.picardClass (ProjectiveSpace.twistingSheaf k 1 1)) := by
  letI : LocallyOfFiniteType (ProjectiveSpace.toSpec k 1) :=
    representedFiniteType_of_eq T X _ hP1
  let hO1 : Scheme.Modules.Invertible (ProjectiveSpace.twistingSheaf k 1 1) := inferInstance
  exact @cycleClass_onRepresentative_firstChern k _ _ T C D h X
    (Over.mk (ProjectiveSpace.toSpec k 1)) hP1
    (representedFiniteType_of_eq T X _ hP1) (ProjectiveSpace.twistingSheaf k 1 1) hO1

/-- The scalar action on a de Rham class is the one already bundled by the
canonical restriction of scalars from the affine base. -/
local instance cohomologyFieldModule {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (q : ℤ) : Module k (cohomology f q) :=
  ModuleCat.isModule (cohomologyOverAffineBase (A := CommRingCat.of k) f q)

/-- Actual rescaling in cohomological degree `q` by `scale ^ q`, for every Tate twist.
Using a unit supplies an explicit scalar inverse, so these remain linear equivalences.
The Tate-line comparison is unchanged. Thus Chow degree `i` is scaled by `scale ^ (2*i)`;
in particular the first-Chern square is scaled by `scale ^ 2`. -/
def Comparison.degreeScale
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (scale : kˣ) : Comparison T where
  comparison X q n := (C.comparison X q n).trans (LinearEquiv.smulOfUnit (scale ^ q))
  tate := C.tate

/-- The pointwise formula for the actual scaled comparison. -/
@[simp] theorem Comparison.degreeScale_apply
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (scale : kˣ) (X : T.V) (q n : ℤ)
    (a : T.theory.twistedGrade X q n) :
    (C.degreeScale T scale).comparison X q n a =
      ((scale ^ q : kˣ) : k) • C.comparison X q n a := rfl

/-- Rescale the supplied cycle map in the matching cohomological degree `2*i`. -/
def CycleClassData.degreeScale
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (D : CycleClassData T) (scale : kˣ) : CycleClassData T where
  cycleClass X i :=
    (LinearEquiv.smulOfUnit (R := k) (scale ^ (2 * i))).toLinearMap.toAddMonoidHom.comp
      (D.cycleClass X i)

/-- The pointwise formula for the matching scaled cycle map. -/
@[simp] theorem CycleClassData.degreeScale_apply
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (D : CycleClassData T) (scale : kˣ) (X : T.V) (i : ℤ)
    (a : ChowCohomology.degree (fun _ ↦ 0) (T.theory.scheme.obj X).hom i) :
    (D.degreeScale T scale).cycleClass X i a =
      ((scale ^ (2 * i) : kˣ) : k) • D.cycleClass X i a := rfl

/-- The cycle-comparison square survives simultaneous scaling of its two maps. -/
theorem degreeScale_cycle
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (scale : kˣ) (X : T.V) (i : ℤ) (a : T.CHgrade X i) :
    (C.degreeScale T scale).comparison X (2 * i) i (T.theory.twistedCycleClass X i a) =
      (D.degreeScale T scale).cycleClass X i (T.theory.chowComparison.operational X i a) := by
  simp only [Comparison.degreeScale_apply, CycleClassData.degreeScale_apply, h.cycle]

/-- A scaled comparison can satisfy geometric calibration only if it fixes the
actual dlog first Chern classes. The other cycle map may even be arbitrary:
it cannot repair a failure of this square for the specified scaled comparison. -/
theorem degreeScale_requires_firstChernSquare
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (scale : kˣ) (D' : CycleClassData T)
    (hScaled : RespectsGeometry T (C.degreeScale T scale) D')
    (X : T.V) (L : (T.theory.scheme.obj X).left.Modules)
    [Scheme.Modules.Invertible L] :
    ((scale ^ (2 : ℤ) : kˣ) : k) • (firstChernClassOfPicard
        (T.theory.scheme.obj X).hom (Scheme.Modules.picardClass L) :
          cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom 2) =
      firstChernClassOfPicard (T.theory.scheme.obj X).hom
        (Scheme.Modules.picardClass L) := by
  have hs := hScaled.firstChern X L
  rw [Comparison.degreeScale_apply, h.firstChern X L] at hs
  exact hs

/-- Failing the canonical first-Chern square excludes geometric calibration of
this actual degree scaling, for every possible accompanying cycle map. -/
theorem not_respectsGeometry_degreeScale
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (D : CycleClassData T) (h : RespectsGeometry T C D)
    (scale : kˣ) (X : T.V) (L : (T.theory.scheme.obj X).left.Modules)
    [Scheme.Modules.Invertible L]
    (hNot : ((scale ^ (2 : ℤ) : kˣ) : k) • (firstChernClassOfPicard
        (T.theory.scheme.obj X).hom (Scheme.Modules.picardClass L) :
          cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom 2) ≠
      firstChernClassOfPicard (T.theory.scheme.obj X).hom
        (Scheme.Modules.picardClass L)) (D' : CycleClassData T) :
    ¬ RespectsGeometry T (C.degreeScale T scale) D' := by
  intro hScaled
  exact hNot (degreeScale_requires_firstChernSquare T C D h scale D' hScaled X L)

/-! ## Proper trace and Gysin boundary

Top traces are supplied linear maps, not choices from `existsDeRhamPoincareTrace`.
Perfectness and comparison are separate propositions. This boundary concerns
nonempty equidimensional smooth projective representatives only. It does not
assert a trace on the de Rham complex for an arbitrary proper morphism, nor
identify the construction with the supported/Hodge closed-immersion Gysin map.
-/

/-- Explicit top-degree trace data on the represented schemes. No normalization
or existence assertion is part of this data. -/
structure ProperTraceData (T : WeilCohomology.SchemeClassicalTheory.Object k k) where
  trace : ∀ (X : T.V) (d : ℕ) (_hX : T.theory.IsNonemptyEquidimensional X d),
    cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom
      (2 * (d : ℤ)) ⟶ ModuleCat.of k k

/-- Canonical complementary-degree cup product, restricted to base-field scalars.
No monoidal structure on a derived category is supplied by the caller. -/
def properCup {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ) (i : ℤ) :
    cohomologyOverAffineBase p i →ₗ[k]
      cohomologyOverAffineBase p (2 * (d : ℤ) - i) →ₗ[k]
        cohomologyOverAffineBase p (2 * (d : ℤ)) := by
  let cup := (CanonicalAction.cupMorphism p i (2 * (d : ℤ) - i) ≫
    eqToHom (congrArg (cohomology p) (add_sub_cancel i (2 * (d : ℤ))))).hom
  refine LinearMap.mk₂ k (fun a b ↦ cup (TensorProduct.tmul (coefficientRing p) a b))
    ?_ ?_ ?_ ?_
  · intro a b c
    change cohomology p i at a b
    change cohomology p (2 * (d : ℤ) - i) at c
    exact (congrArg cup (TensorProduct.add_tmul (R := coefficientRing p) a b c)).trans
      (map_add cup _ _)
  · intro r a b
    change cohomology p i at a
    change cohomology p (2 * (d : ℤ) - i) at b
    change cup (TensorProduct.tmul (coefficientRing p)
      ((baseRingMapOfAffineTarget p).hom r • a) b) =
        (baseRingMapOfAffineTarget p).hom r • cup (TensorProduct.tmul (coefficientRing p) a b)
    exact (congrArg cup (TensorProduct.smul_tmul' (R := coefficientRing p)
      ((baseRingMapOfAffineTarget p).hom r) a b).symm).trans (map_smul cup _ _)
  · intro a b c
    change cohomology p i at a
    change cohomology p (2 * (d : ℤ) - i) at b c
    exact (congrArg cup (TensorProduct.tmul_add (R := coefficientRing p) a b c)).trans
      (map_add cup _ _)
  · intro r a b
    change cohomology p i at a
    change cohomology p (2 * (d : ℤ) - i) at b
    change cup (TensorProduct.tmul (coefficientRing p) a
      ((baseRingMapOfAffineTarget p).hom r • b)) =
        (baseRingMapOfAffineTarget p).hom r • cup (TensorProduct.tmul (coefficientRing p) a b)
    exact (congrArg cup (TensorProduct.tmul_smul (R := coefficientRing p)
      ((baseRingMapOfAffineTarget p).hom r) a b)).trans (map_smul cup _ _)

/-- The pairing is cup followed by the specified top trace. -/
def ProperTraceData.pairing
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (R : ProperTraceData T)
    (X : T.V) (d : ℕ) (hX : T.theory.IsNonemptyEquidimensional X d) (i : ℤ) :=
  (properCup (T.theory.scheme.obj X).hom d i).compr₂ (R.trace X d hX).hom

/-- Perfectness uses the canonical de Rham cup product and the supplied traces. -/
def ProperTraceData.IsPerfect
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (R : ProperTraceData T) : Prop :=
  ∀ X d (hX : T.theory.IsNonemptyEquidimensional X d),
    ∀ i : ℤ, (R.pairing T X d hX i).IsPerfPair

/-- The trace square uses precisely `C.comparison` in top degree and dimension
Tate twist. The inclusion is the public inclusion of the twisted graded piece. -/
def RespectsProperTrace
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (R : ProperTraceData T) : Prop :=
  ∀ X d (hX : T.theory.IsNonemptyEquidimensional X d)
    (a : T.theory.twistedGrade X (2 * (d : ℤ)) d),
    (R.trace X d hX).hom (C.comparison X (2 * (d : ℤ)) d a) =
      T.theory.twistedIntegral hX
        (WeilCohomology.twistedInclusion (T.Hgrade X) (2 * (d : ℤ)) d a)

/-- Right-hand Poincaré duality for the *specified* cup-trace map. Its inverse
is uniquely determined by the supplied perfectness proof, not an arbitrary iso. -/
def ProperTraceData.rightDuality
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (R : ProperTraceData T)
    (hR : R.IsPerfect T) (X : T.V) (d : ℕ)
    (hX : T.theory.IsNonemptyEquidimensional X d) (i : ℤ) :
    cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom
        (2 * (d : ℤ) - i) ≃ₗ[k]
      Module.Dual k (cohomologyOverAffineBase (A := CommRingCat.of k)
        (T.theory.scheme.obj X).hom i) :=
  LinearEquiv.ofBijective
    (R.pairing T X d hX i).flip
    (@LinearMap.IsPerfPair.bijective_right _ _ _ _ _ _ _ _ (R.pairing T X d hX i) (hR X d hX i))

/-- Proper Gysin as the contragredient of canonical pullback for the supplied
perfect traces. The geometric certificates and properness are explicit binders.
The degree shift is `2 * (e - d)`; the complementary degree `i` stays fixed. -/
def ProperTraceData.gysin
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (R : ProperTraceData T)
    (hR : R.IsPerfect T) {X Y : T.V} {d e : ℕ}
    (hX : T.theory.IsNonemptyEquidimensional X d)
    (hY : T.theory.IsNonemptyEquidimensional Y e) (f : X ⟶ Y)
    [IsProper (T.theory.scheme.map f).left] (i : ℤ) :
    cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj X).hom
        (2 * (d : ℤ) - i) →ₗ[k]
      cohomologyOverAffineBase (A := CommRingCat.of k) (T.theory.scheme.obj Y).hom
        (2 * (e : ℤ) - i) :=
  (R.rightDuality T hR Y e hY i).symm.toLinearMap.comp
    ((Module.Dual.transpose (Cohomology.pullbackOverField (T.theory.scheme.map f) i).hom).comp
      (R.rightDuality T hR X d hX i).toLinearMap)

/-- The Gysin adjunction square is an actual equality of functionals. -/
theorem ProperTraceData.gysin_pairing
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) (R : ProperTraceData T)
    (hR : R.IsPerfect T) {X Y : T.V} {d e : ℕ}
    (hX : T.theory.IsNonemptyEquidimensional X d)
    (hY : T.theory.IsNonemptyEquidimensional Y e) (f : X ⟶ Y)
    [IsProper (T.theory.scheme.map f).left] (i : ℤ)
    (a : cohomologyOverAffineBase (A := CommRingCat.of k)
      (T.theory.scheme.obj X).hom (2 * (d : ℤ) - i)) :
    R.rightDuality T hR Y e hY i (R.gysin T hR hX hY f i a) =
      Module.Dual.transpose (Cohomology.pullbackOverField (T.theory.scheme.map f) i).hom
        (R.rightDuality T hR X d hX i a) := by
  exact (R.rightDuality T hR Y e hY i).apply_symm_apply _

/-- Homogeneous restriction of the theory's existing Poincaré pushforward. -/
def theoryGysin
    (T : WeilCohomology.SchemeClassicalTheory.Object k k) {X Y : T.V} {d e : ℕ}
    (hX : T.theory.IsNonemptyEquidimensional X d)
    (hY : T.theory.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ) :
    T.Hgrade X (2 * (d : ℤ) - i) →ₗ[k] T.Hgrade Y (2 * (e : ℤ) - i) where
  toFun a := ⟨T.theory.pushforward hX hY f a, by
    have hd : 2 * (d : ℤ) - i + 2 * ((e : ℤ) - d) = 2 * (e : ℤ) - i := by ring
    rw [← hd]
    exact T.theory.pushforward_mem hX hY f _ a⟩
  map_add' a b := Subtype.ext (map_add (T.theory.pushforward hX hY f) (a : T.H X) (b : T.H X))
  map_smul' r a := Subtype.ext (map_smul (T.theory.pushforward hX hY f) r (a : T.H X))

/-- The Gysin square compares actual maps, with dimension twists at both ends,
using the *same* comparison as the trace/cycle/first-Chern squares. It is an
additional calibration condition; weak realization alone does not assert it. -/
def RespectsProperGysin
    (T : WeilCohomology.SchemeClassicalTheory.Object k k)
    (C : Comparison T) (R : ProperTraceData T) (hR : R.IsPerfect T) : Prop :=
  ∀ (X Y : T.V) (d e : ℕ)
    (hX : T.theory.IsNonemptyEquidimensional X d)
    (hY : T.theory.IsNonemptyEquidimensional Y e) (f : X ⟶ Y)
    [IsProper (T.theory.scheme.map f).left] (i : ℤ)
    (a : T.theory.twistedGrade X (2 * (d : ℤ) - i) d),
    C.comparison Y (2 * (e : ℤ) - i) e
      ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank
        (T.Hgrade Y (2 * (e : ℤ) - i)) e).symm
          (theoryGysin T hX hY f i
            ((WeilCohomology.Tate.trivialization T.theory.tateLine_rank
              (T.Hgrade X (2 * (d : ℤ) - i)) d) a))) =
      R.gysin T hR hX hY f i (C.comparison X (2 * (d : ℤ) - i) d a)

end GeometricRealization
end AlgebraicGeometry.Scheme.DeRham
