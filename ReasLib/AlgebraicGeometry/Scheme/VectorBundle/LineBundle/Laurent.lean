module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Laurent coordinates from a specified invertible multiplication map

The inverse coordinate is the inverse of multiplication by the specified function,
applied to `1`. No existence assertion is used to choose a coordinate or a chart.
The punctured-line-bundle application supplies the geometric invertibility theorem.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedVectorBundle.Laurent

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The specified multiplication endomorphism of the section ring. -/
def multiplication (t : B) : ModuleCat.of B B ⟶ ModuleCat.of B B :=
  ModuleCat.ofHom
    { toFun := fun b => t * b
      map_add' := mul_add t
      map_smul' := fun a b => by simp [mul_left_comm] }

/-- The inverse coordinate is fixed by the inverse of multiplication by `t`. -/
def inverseCoordinate (t : B) [IsIso (multiplication t)] : B :=
  (inv (multiplication t)).hom 1

theorem coordinate_mul_inverse (t : B) [IsIso (multiplication t)] :
    t * inverseCoordinate t = 1 := by
  exact congrArg (fun g : ModuleCat.of B B ⟶ ModuleCat.of B B => g.hom 1)
    (IsIso.inv_hom_id (multiplication t))

/-- A unit with the prescribed value and the uniquely determined inverse. -/
def coordinateUnit (t : B) [IsIso (multiplication t)] : Bˣ where
  val := t
  inv := inverseCoordinate t
  val_inv := coordinate_mul_inverse t
  inv_val := by rw [mul_comm]; exact coordinate_mul_inverse t

/-- A Laurent ring map is determined by ordinary coefficients and the positive
coordinate. Its value on inverse powers is forced by multiplicativity. -/
theorem ringHom_ext (f g : LaurentPolynomial A →+* B)
    (hC : ∀ a, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
  apply Polynomial.ringHom_ext
  · intro a
    simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] using hC a
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X] using hT

/-- Evaluation at the actual coefficient map and the specified coordinate. -/
def evaluation (c : A →+* B) (t : B) [IsIso (multiplication t)] :
    LaurentPolynomial A →+* B :=
  LaurentPolynomial.eval₂ c (coordinateUnit t)

/-- Evaluation using a unit already present in the target ring.  This is the form
used on a punctured open, where the tautological section is an actual unit. -/
def evaluationOfUnit (c : A →+* B) (v : Bˣ) :
    LaurentPolynomial A →+* B :=
  LaurentPolynomial.eval₂ c v

@[simp] theorem evaluationOfUnit_C (c : A →+* B) (v : Bˣ) (a : A) :
    evaluationOfUnit c v (LaurentPolynomial.C a) = c a :=
  LaurentPolynomial.eval₂_C c v a

@[simp] theorem evaluationOfUnit_T (c : A →+* B) (v : Bˣ) :
    evaluationOfUnit c v (LaurentPolynomial.T 1) = v := by
  simp [evaluationOfUnit, LaurentPolynomial.eval₂_T]

@[simp] theorem evaluationOfUnit_T_inv (c : A →+* B) (v : Bˣ) :
    evaluationOfUnit c v (LaurentPolynomial.T (-1)) = v⁻¹ := by
  simp [evaluationOfUnit, LaurentPolynomial.eval₂_T]

@[simp] theorem evaluation_C (c : A →+* B) (t : B)
    [IsIso (multiplication t)] (a : A) :
    evaluation c t (LaurentPolynomial.C a) = c a :=
  LaurentPolynomial.eval₂_C c (coordinateUnit t) a

@[simp] theorem evaluation_T (c : A →+* B) (t : B)
    [IsIso (multiplication t)] :
    evaluation c t (LaurentPolynomial.T 1) = t := by
  simp [evaluation, LaurentPolynomial.eval₂_T, coordinateUnit]

@[simp] theorem evaluation_T_inv (c : A →+* B) (t : B)
    [IsIso (multiplication t)] :
    evaluation c t (LaurentPolynomial.T (-1)) = inverseCoordinate t := by
  simp [evaluation, LaurentPolynomial.eval₂_T, coordinateUnit]

/-- The canonical morphism from an actual open subscheme to the Laurent spectrum.
Its direction is contravariant to evaluation, so coefficients and `T` pull back
to their specified geometric sections. -/
def comparison {Y : Scheme.{u}} (W : Y.Opens)
    (c : A →+* Y.presheaf.obj (.op W))
    (t : Y.presheaf.obj (.op W)) [IsIso (multiplication t)] :
    W.toScheme ⟶ Spec (CommRingCat.of (LaurentPolynomial A)) :=
  W.toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (evaluation c t) ≫ W.topIso.inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback on global sections of the specified geometric comparison is
exactly Laurent evaluation, after the canonical identifications of sections. -/
theorem comparison_appTop {Y : Scheme.{u}} (W : Y.Opens)
    (c : A →+* Y.presheaf.obj (.op W))
    (t : Y.presheaf.obj (.op W)) [IsIso (multiplication t)] :
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial A))).inv ≫
        (comparison W c t).appTop ≫ W.topIso.hom =
      CommRingCat.ofHom (evaluation c t) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial A))).inv ≫
      (comparison W c t).appTop =
      CommRingCat.ofHom (evaluation c t) ≫ W.topIso.inv := by
    simpa only [comparison, Adjunction.homEquiv_apply, ΓSpec.adjunction_unit_app,
      Scheme.Spec_map, Quiver.Hom.unop_op] using
      (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        (CommRingCat.ofHom (evaluation c t) ≫ W.topIso.inv))
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AlgebraicGeometry.Scheme.AssociatedVectorBundle.Laurent
