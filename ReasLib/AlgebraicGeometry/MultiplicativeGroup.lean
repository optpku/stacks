module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line

/-!
# The multiplicative group scheme

This module constructs the integral multiplicative group scheme from the Laurent-polynomial
Hopf algebra, its canonical base changes, and its units-valued functor of points.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.MultiplicativeGroup

/-- The multiplicative group scheme over `Spec (ULift ℤ)`, with coordinate ring
`LaurentPolynomial (ULift ℤ)`. -/
def overInt : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
  Over.mk (Spec.map (CommRingCat.ofHom LaurentPolynomial.C))

/-- The underlying scheme of `overInt` is the spectrum of the Laurent-polynomial ring. -/
theorem overInt_left :
    overInt.left = Spec (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ))) := by
  rfl

/-- The structure morphism of `overInt` is induced by the constant-polynomial map. -/
theorem overInt_hom : overInt.hom = Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
  rfl

/-- The underlying scheme map of the unit of the integral multiplicative group. -/
def oneLeft :
    (𝟙_ (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))).left ⟶ overInt.left :=
  Spec.map (CommRingCat.ofHom
    (Bialgebra.counitAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))).toRingHom)

/-- The unit map is compatible with the structure maps to `Spec (ULift ℤ)`. -/
theorem oneLeft_w : oneLeft ≫ overInt.hom =
    (𝟙_ (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))).hom := by
  exact specULiftZIsTerminal.hom_ext _ _

/-- The unit morphism of the integral multiplicative group scheme. -/
def one : 𝟙_ (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) ⟶ overInt :=
  Over.homMk oneLeft oneLeft_w

/-- The underlying scheme map of multiplication, induced by Laurent comultiplication. -/
def mulLeft : (overInt ⊗ overInt).left ⟶ overInt.left :=
  (pullbackSpecIso (ULift.{u} ℤ)
      (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial (ULift.{u} ℤ))).hom ≫
    Spec.map (CommRingCat.ofHom
      (Bialgebra.comulAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))).toRingHom)

/-- The multiplication map is compatible with the structure maps to `Spec (ULift ℤ)`. -/
theorem mulLeft_w : mulLeft ≫ overInt.hom = (overInt ⊗ overInt).hom := by
  exact specULiftZIsTerminal.hom_ext _ _

/-- Multiplication on the integral multiplicative group scheme. -/
def mul : overInt ⊗ overInt ⟶ overInt := Over.homMk mulLeft mulLeft_w

/-- The underlying scheme map of inversion, induced by `T n ↦ T (-n)`. -/
def invLeft : overInt.left ⟶ overInt.left :=
  Spec.map (CommRingCat.ofHom
    ((LaurentPolynomial.invert :
        LaurentPolynomial (ULift.{u} ℤ) ≃ₐ[ULift.{u} ℤ]
          LaurentPolynomial (ULift.{u} ℤ)).toAlgHom.toRingHom))

/-- The inversion map is compatible with the structure map to `Spec (ULift ℤ)`. -/
theorem invLeft_w : invLeft ≫ overInt.hom = overInt.hom := by
  exact specULiftZIsTerminal.hom_ext _ _

/-- Inversion on the integral multiplicative group scheme. -/
def inv : overInt ⟶ overInt := Over.homMk invLeft invLeft_w

/-- On coordinate rings, multiplication sends `T 1` to `T 1 ⊗ₜ T 1`. -/
theorem mul_coordinate :
    Bialgebra.comulAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))
        (LaurentPolynomial.T 1) =
      LaurentPolynomial.T 1 ⊗ₜ[ULift.{u} ℤ] LaurentPolynomial.T 1 := by
  exact LaurentPolynomial.comul_T 1

/-- The universal Laurent coordinate multiplied by its inverse is one. -/
theorem coordinateUnit_val_inv :
    (LaurentPolynomial.T 1 : LaurentPolynomial (ULift.{u} ℤ)) *
      LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- The inverse of the universal Laurent coordinate multiplied by it is one. -/
theorem coordinateUnit_inv_val :
    (LaurentPolynomial.T (-1) : LaurentPolynomial (ULift.{u} ℤ)) *
      LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- The canonical Laurent generator over any commutative ring, using mathlib's explicit
inverse `T (-1)` from `LaurentPolynomial.invertibleT`. -/
def laurentTUnit (R : Type u) [CommRing R] : (LaurentPolynomial R)ˣ :=
  unitOfInvertible (LaurentPolynomial.T 1)

@[simp] theorem laurentTUnit_val (R : Type u) [CommRing R] :
    (laurentTUnit R).val = LaurentPolynomial.T 1 := rfl

@[simp] theorem laurentTUnit_inv (R : Type u) [CommRing R] :
    (laurentTUnit R).inv = LaurentPolynomial.T (-1) := rfl

/-- The universal Laurent coordinate and its explicit inverse. -/
abbrev coordinateUnit : (LaurentPolynomial (ULift.{u} ℤ))ˣ :=
  laurentTUnit (ULift.{u} ℤ)

/-- The value of the universal Laurent coordinate is `T 1`. -/
theorem coordinateUnit_val : (coordinateUnit : LaurentPolynomial (ULift.{u} ℤ)) =
    LaurentPolynomial.T 1 := by
  rfl

/-- A Laurent-polynomial ring map determines the image of the universal unit. -/
def ringHomToUnit (A : CommRingCat.{u})
    (f : CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A) : Aˣ :=
  Units.map f.hom coordinateUnit

/-- The underlying value of `ringHomToUnit A f` is `f (T 1)`. -/
theorem ringHomToUnit_val (A : CommRingCat.{u})
    (f : CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A) :
    (ringHomToUnit A f : A) = f (LaurentPolynomial.T 1) := by
  rfl

/-- A unit determines the Laurent-polynomial evaluation homomorphism over `ULift ℤ`. -/
def ringHomOfUnit (A : CommRingCat.{u}) (x : Aˣ) :
    CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A :=
  CommRingCat.ofHom (LaurentPolynomial.eval₂
    ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x)

/-- The map `ringHomOfUnit A x` sends `T 1` to the value of `x`. -/
theorem ringHomOfUnit_T (A : CommRingCat.{u}) (x : Aˣ) :
    ringHomOfUnit A x (LaurentPolynomial.T 1) = x := by
  change LaurentPolynomial.eval₂ _ x (LaurentPolynomial.T 1) = _
  simp [LaurentPolynomial.eval₂_T]

/-- Laurent evaluation is left inverse to extracting the universal unit. -/
theorem ringHomOfUnit_ringHomToUnit (A : CommRingCat.{u})
    (f : CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A) :
    ringHomOfUnit A (ringHomToUnit A f) = f := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial (ULift.{u} ℤ)))
  apply Polynomial.ringHom_ext
  · intro a
    change LaurentPolynomial.eval₂ _ _ (Polynomial.toLaurent (Polynomial.C a)) =
      f (Polynomial.toLaurent (Polynomial.C a))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C]
    rcases a with ⟨a⟩
    change (a : A) = f (LaurentPolynomial.C (a : ULift.{u} ℤ))
    simp only [map_intCast]
  · change LaurentPolynomial.eval₂ _ _ (Polynomial.toLaurent Polynomial.X) =
      f (Polynomial.toLaurent Polynomial.X)
    rw [Polynomial.toLaurent_X]
    exact ringHomOfUnit_T A (ringHomToUnit A f)

/-- Extracting `T 1` is left inverse to Laurent evaluation at a unit. -/
theorem ringHomToUnit_ringHomOfUnit (A : CommRingCat.{u}) (x : Aˣ) :
    ringHomToUnit A (ringHomOfUnit A x) = x := by
  apply Units.ext
  exact ringHomOfUnit_T A x

/-- Ring maps from the integral Laurent-polynomial ring are equivalent to units. -/
def ringHomEquivUnits (A : CommRingCat.{u}) :
    (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A) ≃ Aˣ where
  toFun := ringHomToUnit A
  invFun := ringHomOfUnit A
  left_inv := ringHomOfUnit_ringHomToUnit A
  right_inv := ringHomToUnit_ringHomOfUnit A

/-- The forward map of `ringHomEquivUnits` extracts the universal Laurent coordinate. -/
theorem ringHomEquivUnits_apply (A : CommRingCat.{u})
    (f : CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A) :
    ringHomEquivUnits A f = ringHomToUnit A f := by
  rfl

/-- The contravariant functor of units in global sections. -/
def unitsFunctor : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

/-- The value of `unitsFunctor` at a scheme is the group of units in its global sections. -/
theorem unitsFunctor_obj (T : Scheme.{u}ᵒᵖ) :
    unitsFunctor.obj T = CommGrpCat.of Γ(unop T, ⊤)ˣ := by
  rfl

/-- Morphisms to the multiplicative group scheme are equivalent to global units. -/
def homEquiv (T : Scheme.{u}) :
    (T ⟶ overInt.left) ≃ Γ(T, ⊤)ˣ :=
  (Scheme.homToSpecGlobalSectionsEquiv T
    (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)))).trans
      (ringHomEquivUnits (Scheme.Γ.obj (op T)))

/-- The representing equivalence evaluates the pulled-back Laurent coordinate `T 1`. -/
theorem homEquiv_apply (T : Scheme.{u}) (f : T ⟶ overInt.left) :
    homEquiv T f = ringHomToUnit (Scheme.Γ.obj (op T))
      (Scheme.homToSpecGlobalSectionsEquiv T
        (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ))) f) := by
  rfl

/-- The relative functor of units over `S`. -/
def relativeUnitsFunctor (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ CommGrpCat.{u} :=
  (Over.forget S).op ⋙ unitsFunctor

/-- The group-valued functor of points of the multiplicative group scheme over `S`. -/
def points (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  relativeUnitsFunctor S ⋙ forget₂ CommGrpCat GrpCat

/-- The relative units functor evaluates to units in the global sections of the source scheme. -/
theorem relativeUnitsFunctor_obj (S : Scheme.{u}) (U : (Over S)ᵒᵖ) :
    (relativeUnitsFunctor S).obj U =
      CommGrpCat.of Γ((unop U).left, ⊤)ˣ := by
  rfl

/-- The group-valued points functor evaluates to units in the global sections of the source
scheme. -/
theorem points_obj (S : Scheme.{u}) (U : (Over S)ᵒᵖ) :
    (points S).obj U = GrpCat.of Γ((unop U).left, ⊤)ˣ := by
  rfl

/-- Morphisms over `Spec (ULift ℤ)` into `overInt` are equivalent to morphisms of their
underlying schemes. -/
def homOverEquivLeftOverInt (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ overInt) ≃ (T.left ⟶ overInt.left) where
  toFun f := f.left
  invFun f :=
    Over.homMk f (by
      exact specULiftZIsTerminal.hom_ext (f ≫ overInt.hom) T.hom)
  left_inv := by
    intro f
    cases f
    rfl
  right_inv := by
    intro f
    rfl

/-- Morphisms over `Spec (ULift ℤ)` into `overInt` are equivalent to units in the global
sections of the source scheme. -/
def homOverEquivOverInt (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ overInt) ≃ Γ(T.left, ⊤)ˣ :=
  (homOverEquivLeftOverInt T).trans (homEquiv T.left)

/-- The forward map of `homOverEquivLeftOverInt` forgets the morphism compatibility proof. -/
theorem homOverEquivLeftOverInt_apply
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) (f : T ⟶ overInt) :
    homOverEquivLeftOverInt T f = f.left := by
  rfl

/-- The absolute points equivalence is natural under precomposition over `Spec (ULift ℤ)`. -/
theorem homOverEquivOverInt_comp
    {T T' : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))} (f : T ⟶ T')
    (g : T' ⟶ overInt) :
    homOverEquivOverInt T (f ≫ g) =
      (points (Spec (CommRingCat.of (ULift.{u} ℤ))) ⋙ forget GrpCat).map f.op
        (homOverEquivOverInt T' g) := by
  apply Units.ext
  exact congrArg (fun k => k.unop.hom (LaurentPolynomial.T 1))
    (ΓSpec.adjunction.homEquiv_naturality_left_symm f.left g.left)

/-- The multiplicative group scheme over `Spec (ULift ℤ)` represents the underlying set-valued
functor of global units. -/
def representedBy :
    (points (Spec (CommRingCat.of (ULift.{u} ℤ))) ⋙ forget GrpCat).RepresentableBy overInt where
  homEquiv := homOverEquivOverInt _
  homEquiv_comp := homOverEquivOverInt_comp

/-- The integral units functor is representable by `overInt` already at the commutative-group
level. -/
def representedByComm :
    (relativeUnitsFunctor (Spec (CommRingCat.of (ULift.{u} ℤ))) ⋙
      forget CommGrpCat).RepresentableBy overInt where
  homEquiv := homOverEquivOverInt _
  homEquiv_comp := homOverEquivOverInt_comp

/-- The representing equivalence supplied by `representedBy` is the canonical equivalence with
morphisms into `overInt`. -/
theorem representedBy_homEquiv (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    representedBy.homEquiv = homOverEquivOverInt T := by
  rfl

/-- The canonical commutative-group structure on the integral multiplicative group scheme. -/
noncomputable instance instCommGrpObjOverInt : CategoryTheory.CommGrpObj overInt :=
  CategoryTheory.CommGrpObj.ofRepresentableBy overInt
    (relativeUnitsFunctor (Spec (CommRingCat.of (ULift.{u} ℤ)))) representedByComm

/-- The multiplicative group scheme over `Spec (ULift ℤ)`. -/
def groupScheme : CommGrp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
  { X := overInt }

/-- The underlying group object of the multiplicative group scheme over `Spec (ULift ℤ)`. -/
def group : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
  groupScheme.toGrp

notation3:max "𝔾ₘ" =>
  AlgebraicGeometry.MultiplicativeGroup.groupScheme

/-- The underlying object of `𝔾ₘ` is `overInt`. -/
theorem groupScheme_X : (𝔾ₘ).X = overInt := by
  rfl

/-- The underlying object of `group` is `overInt`. -/
theorem group_X : group.X = overInt := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit Hopf-algebra unit map is the canonical unit of `overInt`. -/
theorem one_eq_eta : one.{u} = η[overInt] := by
  change one = (homOverEquivOverInt _).symm 1
  apply (homOverEquivOverInt _).injective
  rw [Equiv.apply_symm_apply]
  apply Units.ext
  change (((Scheme.ΓSpecIso _).inv ≫ oneLeft.appTop).hom
    (LaurentPolynomial.T 1)) = 1
  unfold oneLeft
  rw [← Scheme.ΓSpecIso_inv_naturality]
  have h : Bialgebra.counitAlgHom (ULift.{u} ℤ)
      (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial.T 1) = 1 := by
    simpa using (LaurentPolynomial.counit_C_mul_T
      (R := ULift.{u} ℤ) (1 : ULift.{u} ℤ) 1)
  change (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).inv.hom
    (Bialgebra.counitAlgHom (ULift.{u} ℤ)
      (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial.T 1)) = 1
  rw [h, map_one]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit Hopf-algebra multiplication is the canonical multiplication of `overInt`. -/
theorem mul_eq_mu : mul.{u} = μ[overInt] := by
  change mul = (homOverEquivOverInt _).symm
    (homOverEquivOverInt _ (fst overInt overInt) *
      homOverEquivOverInt _ (snd overInt overInt))
  apply (homOverEquivOverInt _).injective
  rw [Equiv.apply_symm_apply]
  apply Units.ext
  let P := pullbackSpecIso (ULift.{u} ℤ)
    (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial (ULift.{u} ℤ))
  have hfst :
      (Scheme.ΓSpecIso _).inv ≫ (pullback.fst overInt.hom overInt.hom).appTop =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
        (Scheme.ΓSpecIso _).inv ≫ P.hom.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun f => (Scheme.ΓSpecIso _).inv ≫ f.appTop)
      (pullbackSpecIso_hom_fst (ULift.{u} ℤ)
        (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial (ULift.{u} ℤ))).symm
  have hsnd :
      (Scheme.ΓSpecIso _).inv ≫ (pullback.snd overInt.hom overInt.hom).appTop =
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
        (Scheme.ΓSpecIso _).inv ≫ P.hom.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun f => (Scheme.ΓSpecIso _).inv ≫ f.appTop)
      (pullbackSpecIso_hom_snd (ULift.{u} ℤ)
        (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial (ULift.{u} ℤ))).symm
  change (((Scheme.ΓSpecIso _).inv ≫ mulLeft.appTop).hom
      (LaurentPolynomial.T 1)) =
    (((Scheme.ΓSpecIso _).inv ≫ (pullback.fst overInt.hom overInt.hom).appTop).hom
      (LaurentPolynomial.T 1)) *
    (((Scheme.ΓSpecIso _).inv ≫ (pullback.snd overInt.hom overInt.hom).appTop).hom
      (LaurentPolynomial.T 1))
  rw [hfst, hsnd]
  unfold mulLeft
  rw [Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  change ((Scheme.ΓSpecIso _).inv ≫ P.hom.appTop).hom
      (Bialgebra.comulAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))
        (LaurentPolynomial.T 1)) =
    ((Scheme.ΓSpecIso _).inv ≫ P.hom.appTop).hom
      (LaurentPolynomial.T 1 ⊗ₜ[ULift.{u} ℤ] 1) *
    ((Scheme.ΓSpecIso _).inv ≫ P.hom.appTop).hom
      (1 ⊗ₜ[ULift.{u} ℤ] LaurentPolynomial.T 1)
  rw [mul_coordinate, ← map_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit Hopf-algebra inversion is the canonical inversion of `overInt`. -/
theorem inv_eq_iota : inv.{u} = ι[overInt] := by
  change inv = (homOverEquivOverInt _).symm
    (homOverEquivOverInt _ (𝟙 overInt))⁻¹
  apply (homOverEquivOverInt _).injective
  rw [Equiv.apply_symm_apply]
  apply Units.ext
  change (((Scheme.ΓSpecIso _).inv ≫ invLeft.appTop).hom
    (LaurentPolynomial.T 1)) = _
  unfold invLeft
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)))).inv.hom
    (LaurentPolynomial.invert (LaurentPolynomial.T 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)))).inv.hom
        (LaurentPolynomial.T (-1))
  rw [LaurentPolynomial.invert_T]

/-- The left unit law for the integral multiplicative group scheme. -/
theorem one_mul : one ▷ overInt ≫ mul = (λ_ overInt).hom := by
  rw [one_eq_eta, mul_eq_mu]
  exact MonObj.one_mul overInt

/-- The right unit law for the integral multiplicative group scheme. -/
theorem mul_one : overInt ◁ one ≫ mul = (ρ_ overInt).hom := by
  rw [one_eq_eta, mul_eq_mu]
  exact MonObj.mul_one overInt

/-- Associativity of multiplication on the integral multiplicative group scheme. -/
theorem mul_assoc :
    (mul ▷ overInt) ≫ mul = (α_ overInt overInt overInt).hom ≫ (overInt ◁ mul) ≫ mul := by
  rw [mul_eq_mu]
  exact MonObj.mul_assoc overInt

/-- The left inverse law for the integral multiplicative group scheme. -/
theorem left_inv : lift inv (𝟙 overInt) ≫ mul = toUnit _ ≫ one := by
  rw [inv_eq_iota, mul_eq_mu, one_eq_eta]
  exact GrpObj.left_inv overInt

/-- The right inverse law for the integral multiplicative group scheme. -/
theorem right_inv : lift (𝟙 overInt) inv ≫ mul = toUnit _ ≫ one := by
  rw [inv_eq_iota, mul_eq_mu, one_eq_eta]
  exact GrpObj.right_inv overInt

/-- Multiplication on the integral multiplicative group scheme is commutative. -/
theorem mul_comm : (β_ overInt overInt).hom ≫ mul = mul := by
  rw [mul_eq_mu]
  exact IsCommMonObj.mul_comm overInt

/-- Morphisms over `Spec (ULift ℤ)` to `𝔾ₘ` are equivalent to scheme maps to its underlying
integral model. -/
def homOverEquivLeft (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ (𝔾ₘ).X) ≃ (T.left ⟶ overInt.left) := by
  simpa [groupScheme] using homOverEquivLeftOverInt T

/-- Absolute points of the multiplicative group scheme are global units. -/
def homOverEquiv (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ (𝔾ₘ).X) ≃ Γ(T.left, ⊤)ˣ := by
  simpa [groupScheme] using homOverEquivOverInt T

/-- The forward map of `homOverEquivLeft` forgets the over-structure. -/
theorem homOverEquivLeft_apply (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (f : T ⟶ (𝔾ₘ).X) :
    homOverEquivLeft T f = f.left := by
  rfl

/-- The absolute points equivalence is natural under precomposition over `Spec (ULift ℤ)`. -/
theorem homOverEquiv_comp
    {T T' : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))} (f : T ⟶ T')
    (g : T' ⟶ (𝔾ₘ).X) :
    homOverEquiv T (f ≫ g) =
      (points (Spec (CommRingCat.of (ULift.{u} ℤ))) ⋙ forget GrpCat).map f.op
        (homOverEquiv T' g) := by
  exact homOverEquivOverInt_comp f g

/-- The integral multiplicative group scheme represents global units as a group-valued functor of
points. -/
noncomputable def representingIso :
    CategoryTheory.yonedaGrp.obj (𝔾ₘ).toGrp ≅
      points (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
  CategoryTheory.yonedaGrpObjIsoOfRepresentableBy overInt
    (points (Spec (CommRingCat.of (ULift.{u} ℤ)))) representedBy

/-- The forward component of `representingIso` is the absolute points equivalence. -/
theorem representingIso_hom_app (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (f : T ⟶ (𝔾ₘ).X) :
    representingIso.hom.app (op T) f = homOverEquiv T f := by
  rfl

/-- Absolute points of `𝔾ₘ` carry the multiplicative equivalence induced by `representingIso`. -/
def homOverMulEquiv (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ (𝔾ₘ).X) ≃* Γ(T.left, ⊤)ˣ :=
  Iso.groupIsoToMulEquiv (representingIso.app (op T))

/-- The forward map of `homOverMulEquiv` is the units-valued absolute points equivalence. -/
theorem homOverMulEquiv_apply (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (f : T ⟶ (𝔾ₘ).X) :
    homOverMulEquiv T f = homOverEquiv T f := by
  rfl

/-- The multiplicative group scheme over `S`, obtained by base change from `Spec (ULift ℤ)`. -/
def baseChange (S : Scheme.{u}) : CommGrp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapCommGrp.obj 𝔾ₘ

notation3:max "𝔾ₘ[" S "]" =>
  AlgebraicGeometry.MultiplicativeGroup.baseChange S

/-- The underlying object of `baseChange S` is the canonical pullback of `overInt`. -/
theorem baseChange_X (S : Scheme.{u}) :
    (𝔾ₘ[S]).X = (Over.pullback (specULiftZIsTerminal.from S)).obj overInt := by
  rfl

/-- The underlying scheme of `(𝔾ₘ[S]).X` is the defining fiber product. -/
theorem baseChange_left (S : Scheme.{u}) :
    (𝔾ₘ[S]).X.left = pullback overInt.hom (specULiftZIsTerminal.from S) := by
  rfl

/-- The structure map of `(𝔾ₘ[S]).X` is the second pullback projection. -/
theorem baseChange_hom (S : Scheme.{u}) :
    (𝔾ₘ[S]).X.hom = pullback.snd overInt.hom (specULiftZIsTerminal.from S) := by
  rfl

/-- The pullback adjunction identifies relative points with absolute points of `𝔾ₘ`. -/
def baseChangeHomEquivAbsolute (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (𝔾ₘ[S]).X) ≃
      ((Over.map (specULiftZIsTerminal.from S)).obj T ⟶ (𝔾ₘ).X) := by
  simpa [baseChange, groupScheme] using
    ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).homEquiv T overInt).symm

/-- The forward map of `baseChangeHomEquivAbsolute` is the pullback-adjunction comparison. -/
theorem baseChangeHomEquivAbsolute_apply (S : Scheme.{u}) (T : Over S)
    (f : T ⟶ (𝔾ₘ[S]).X) :
    baseChangeHomEquivAbsolute S T f =
      ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).homEquiv T (𝔾ₘ).X).symm f := by
  rfl

/-- Relative points of the base-changed multiplicative group are global units. -/
def baseChangeHomEquiv (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (𝔾ₘ[S]).X) ≃ Γ(T.left, ⊤)ˣ :=
  (baseChangeHomEquivAbsolute S T).trans
    (homOverEquiv ((Over.map (specULiftZIsTerminal.from S)).obj T))

/-- The relative points equivalence is natural under precomposition over `S`. -/
theorem baseChangeHomEquiv_comp (S : Scheme.{u}) {T T' : Over S} (f : T ⟶ T')
    (g : T' ⟶ (baseChange S).X) :
    baseChangeHomEquiv S T (f ≫ g) =
      (points S ⋙ forget GrpCat).map f.op (baseChangeHomEquiv S T' g) := by
  unfold baseChangeHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change homOverEquiv _
      (((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).homEquiv _ _).symm
        (f ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_left_symm]
  exact homOverEquiv_comp ((Over.map (specULiftZIsTerminal.from S)).map f)
    (baseChangeHomEquivAbsolute S T' g)

/-- The base-changed multiplicative group scheme represents the underlying set-valued functor of
relative global units. -/
def baseChangeRepresentedBy (S : Scheme.{u}) :
    (points S ⋙ forget GrpCat).RepresentableBy (𝔾ₘ[S]).X where
  homEquiv := baseChangeHomEquiv S _
  homEquiv_comp := baseChangeHomEquiv_comp S

/-- The relative units functor over `S` is representable by the pullback of `overInt`. -/
def baseChangeRepresentedByComm (S : Scheme.{u}) :
    (relativeUnitsFunctor S ⋙ forget CommGrpCat).RepresentableBy (𝔾ₘ[S]).X where
  homEquiv := baseChangeHomEquiv S _
  homEquiv_comp := baseChangeHomEquiv_comp S

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Relative points of `𝔾ₘ` carry the multiplicative equivalence induced by
`baseChangeHomEquiv`. -/
noncomputable def baseChangeHomMulEquiv (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (𝔾ₘ[S]).X) ≃* Γ(T.left, ⊤)ˣ where
  toEquiv := baseChangeHomEquiv S T
  map_mul' := by
    intro f g
    change homOverMulEquiv _ (baseChangeHomEquivAbsolute S T (f * g)) =
      homOverMulEquiv _ (baseChangeHomEquivAbsolute S T f) *
        homOverMulEquiv _ (baseChangeHomEquivAbsolute S T g)
    rw [← map_mul]
    apply congrArg (homOverMulEquiv _)
    apply Over.OverMorphism.ext
    have h :
        (lift f g).left ≫
          (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S))
            overInt overInt).left ≫
          pullback.fst (overInt ⊗ overInt).hom (specULiftZIsTerminal.from S) =
        (lift (baseChangeHomEquivAbsolute S T f)
          (baseChangeHomEquivAbsolute S T g)).left := by
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.μ_pullback_left_fst_fst]
        change (lift f g).left ≫ (fst (𝔾ₘ[S]).X (𝔾ₘ[S]).X).left ≫
            pullback.fst overInt.hom (specULiftZIsTerminal.from S) =
          (lift (baseChangeHomEquivAbsolute S T f)
            (baseChangeHomEquivAbsolute S T g)).left ≫ (fst overInt overInt).left
        rw [← Over.comp_left_assoc, lift_fst, ← Over.comp_left]
        exact congrArg (fun h => h.left)
          (lift_fst (baseChangeHomEquivAbsolute S T f)
            (baseChangeHomEquivAbsolute S T g)).symm
      · simp only [Category.assoc, Over.μ_pullback_left_fst_snd]
        change (lift f g).left ≫ (snd (𝔾ₘ[S]).X (𝔾ₘ[S]).X).left ≫
            pullback.fst overInt.hom (specULiftZIsTerminal.from S) =
          (lift (baseChangeHomEquivAbsolute S T f)
            (baseChangeHomEquivAbsolute S T g)).left ≫ (snd overInt overInt).left
        rw [← Over.comp_left_assoc, lift_snd, ← Over.comp_left]
        exact congrArg (fun h => h.left)
          (lift_snd (baseChangeHomEquivAbsolute S T f)
            (baseChangeHomEquivAbsolute S T g)).symm
    change (lift f g).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S))
          overInt overInt).left ≫
        ((Over.pullback (specULiftZIsTerminal.from S)).map μ[overInt]).left ≫
        pullback.fst _ _ =
      (lift (baseChangeHomEquivAbsolute S T f)
        (baseChangeHomEquivAbsolute S T g)).left ≫ μ[overInt].left
    simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
    simpa only [Category.assoc] using congrArg (fun k => k ≫ μ[overInt].left) h

/-- The forward map of `baseChangeHomMulEquiv` is `baseChangeHomEquiv`. -/
theorem baseChangeHomMulEquiv_apply (S : Scheme.{u}) (T : Over S)
    (f : T ⟶ (𝔾ₘ[S]).X) :
    baseChangeHomMulEquiv S T f = baseChangeHomEquiv S T f := by
  rfl

/-- The objectwise group isomorphism between relative points and relative global units. -/
noncomputable def baseChangeComponentIso (S : Scheme.{u}) (T : (Over S)ᵒᵖ) :
    (CategoryTheory.yonedaGrp.obj (𝔾ₘ[S]).toGrp).obj T ≅ (points S).obj T :=
  MulEquiv.toGrpIso (baseChangeHomMulEquiv S T.unop)

/-- Naturality of the relative point description of the base-changed multiplicative group. -/
theorem baseChangeComponentIso_naturality (S : Scheme.{u}) {T T' : (Over S)ᵒᵖ}
    (f : T ⟶ T') :
    (CategoryTheory.yonedaGrp.obj (baseChange S).toGrp).map f ≫
        (baseChangeComponentIso S T').hom =
      (baseChangeComponentIso S T).hom ≫ (points S).map f := by
  ext g
  exact baseChangeHomEquiv_comp S f.unop g

/-- The base-changed multiplicative group scheme represents relative global units as a
group-valued functor of points. -/
noncomputable def baseChangeRepresentingIso (S : Scheme.{u}) :
    CategoryTheory.yonedaGrp.obj (𝔾ₘ[S]).toGrp ≅ points S :=
  NatIso.ofComponents (baseChangeComponentIso S)
    (fun f ↦ baseChangeComponentIso_naturality S f)

/-- The forward component of the relative representing isomorphism is `baseChangeHomEquiv`. -/
theorem baseChangeRepresentingIso_hom_app (S : Scheme.{u}) (T : Over S)
    (f : T ⟶ (𝔾ₘ[S]).X) :
    (baseChangeRepresentingIso S).hom.app (op T) f = baseChangeHomEquiv S T f := by
  rfl

/- The shared projective-line model of `G_m`. The étale and tame interfaces use these
explicit chart/evaluation maps. This namespace has no dependence on either interface. -/
namespace PuncturedLine

variable (k : Type u) [Field k]

/-- The complement of zero and infinity, as the intersection of the two standard charts. -/
abbrev puncture : (ProjectiveLine.scheme k).Opens :=
  ProjectiveLine.chartX k ⊓ ProjectiveLine.chartY k

abbrev space : Scheme.{u} := (puncture k).toScheme

def structureMap : space k ⟶ Spec (.of k) :=
  (puncture k).ι ≫ ProjectiveLine.toSpec k

/-- The map with homogeneous coordinates `[1:t]`, before restriction to the open. -/
def laurentToProjective : Spec (.of (LaurentPolynomial k)) ⟶ ProjectiveLine.scheme k :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
    (fun _ ↦ (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (LaurentPolynomial.T 1)) ≫
      (ProjectiveLine.chartXIso k).inv ≫ (ProjectiveLine.chartX k).ι

/-- In affine coordinates the Laurent chart map evaluates the variable at `T`. -/
private theorem laurentChart_spec :
    AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
        (fun _ : ULift.{u} (Fin 1) ↦
          (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (LaurentPolynomial.T 1)) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom =
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun _ : ULift.{u} (Fin 1) ↦ LaurentPolynomial.T 1))) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [AffineSpace.homOfVector_over, Category.assoc,
      AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    congr 1
    ext r : 2
    simp
  · intro j
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    change _ = (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom
      ((MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun _ : ULift.{u} (Fin 1) ↦ LaurentPolynomial.T 1)) (MvPolynomial.X j))
    simp

/-- The Laurent coordinate is a unit, so `[1:T]` belongs to both standard charts. -/
theorem laurentToProjective_range : Set.range (laurentToProjective k).base ≤
    Set.range (puncture k).ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p, rfl⟩
  let q : (ProjectiveLine.chartX k).toScheme :=
    (AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
      (fun _ : ULift.{u} (Fin 1) ↦
        (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (LaurentPolynomial.T 1)) ≫
      (ProjectiveLine.chartXIso k).inv).base p
  change q.1 ∈ ProjectiveLine.chartX k ⊓ ProjectiveLine.chartY k
  refine ⟨q.2, ?_⟩
  let t : HomogeneousLocalization.NumDenSameDeg (ProjectiveLine.grading k)
      (Submonoid.powers (ProjectiveLine.x k)) :=
    ⟨1, ⟨ProjectiveLine.y k, MvPolynomial.isHomogeneous_X k (1 : Fin 2)⟩,
      ⟨ProjectiveLine.x k, MvPolynomial.isHomogeneous_X k (0 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have hmap : AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
        (fun _ : ULift.{u} (Fin 1) ↦
          (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (LaurentPolynomial.T 1)) ≫
      (ProjectiveLine.chartXIso k).inv ≫
      (Proj.basicOpenIsoSpec (ProjectiveLine.grading k) (ProjectiveLine.x k)
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) Nat.zero_lt_one).hom =
    Spec.map (CommRingCat.ofHom
      ((MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun _ : ULift.{u} (Fin 1) ↦ LaurentPolynomial.T 1)).comp
        (ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 0 Equiv.ulift.symm))) := by
    simp only [ProjectiveLine.chartXIso, ProjectiveSpace.CoordinateChart.iso,
      ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_inv, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [← Category.assoc, laurentChart_spec k]
    simp only [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op]
    erw [← Spec.map_comp]
    rfl
  change ProjectiveLine.y k ∉ q.1.asHomogeneousIdeal
  intro hy
  have ht := (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply
    (ProjectiveLine.grading k) q t).mpr hy
  change HomogeneousLocalization.mk t ∈
    ((AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)))
        (fun _ : ULift.{u} (Fin 1) ↦
          (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (LaurentPolynomial.T 1)) ≫
      (ProjectiveLine.chartXIso k).inv ≫
      (Proj.basicOpenIsoSpec (ProjectiveLine.grading k) (ProjectiveLine.x k)
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) Nat.zero_lt_one).hom).base p).asIdeal at ht
  rw [hmap] at ht
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := k) 1 0 Equiv.ulift.symm
        (MvPolynomial.X (ULift.up 0)) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (ProjectiveLine.x k))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  change ((MvPolynomial.eval₂Hom LaurentPolynomial.C
    (fun _ : ULift.{u} (Fin 1) ↦ LaurentPolynomial.T 1))
    (ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 0 Equiv.ulift.symm
      (HomogeneousLocalization.mk t))) ∈ p.asIdeal at ht
  rw [hratio] at ht
  have hd := RingHom.congr_fun
    (ProjectiveSpace.CoordinateChart.dehomogenization_comp_affineChartHom
      (R := k) 1 0 Equiv.ulift.symm) (MvPolynomial.X (ULift.up 0))
  change ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 0 Equiv.ulift.symm
    (ProjectiveSpace.affineChartHom (R := k) 1 0 Equiv.ulift.symm
      (MvPolynomial.X (ULift.up 0))) = MvPolynomial.X (ULift.up 0) at hd
  rw [hd] at ht
  simp only [MvPolynomial.eval₂Hom_X'] at ht
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal ht
    (LaurentPolynomial.isUnit_T 1))

/-- The specified Laurent-to-open map; invertibility of t gives the open factorization. -/
def laurentToOpen : Spec (.of (LaurentPolynomial k)) ⟶ space k :=
  IsOpenImmersion.lift (puncture k).ι (laurentToProjective k) (laurentToProjective_range k)

/-- The two projective coordinates restricted from the actual affine charts. -/
def coordinateUnit : Γ(space k, ⊤)ˣ where
  val := ((ProjectiveLine.scheme k).homOfLE (U := puncture k) inf_le_left ≫
    (ProjectiveLine.chartXIso k).hom).appTop.hom
      (AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 1)))
  inv := ((ProjectiveLine.scheme k).homOfLE (U := puncture k) inf_le_right ≫
    (ProjectiveLine.chartYIso k).hom).appTop.hom
      (AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 1)))
  val_inv := by sorry
  inv_val := by sorry

def openToLaurent : space k ⟶ Spec (.of (LaurentPolynomial k)) :=
  (space k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (Scheme.Hom.globalSectionsMap (structureMap k)) (coordinateUnit k)))

/-- The explicit chart/evaluation maps are inverse, preserving the original Laurent model. -/
def laurentIso : Spec (.of (LaurentPolynomial k)) ≅ space k where
  hom := laurentToOpen k
  inv := openToLaurent k
  hom_inv_id := by sorry
  inv_hom_id := by sorry

theorem laurentIso_over : (laurentIso k).hom ≫ structureMap k =
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)) := by
  sorry

/-- The forward comparison is the specified open factorization of `[1:T]`. -/
theorem laurentIso_hom : (laurentIso k).hom = laurentToOpen k := rfl

/-- The shared forward map has the specified homogeneous coordinates after inclusion. -/
theorem laurentIso_hom_ι : (laurentIso k).hom ≫ (puncture k).ι =
    laurentToProjective k :=
  IsOpenImmersion.lift_fac (puncture k).ι (laurentToProjective k)
    (laurentToProjective_range k)

/-- The inverse comparison evaluates Laurent polynomials at the restricted chart unit. -/
theorem laurentIso_inv : (laurentIso k).inv = openToLaurent k := rfl

/-- The shared coordinate is the `Y/X` coordinate of the first affine chart. -/
theorem coordinateUnit_val : (coordinateUnit k).val =
    ((ProjectiveLine.scheme k).homOfLE (U := puncture k) inf_le_left ≫
      (ProjectiveLine.chartXIso k).hom).appTop.hom
        (AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 1))) := rfl

/-- Its inverse is the `X/Y` coordinate of the second affine chart. -/
theorem coordinateUnit_inv : (coordinateUnit k).inv =
    ((ProjectiveLine.scheme k).homOfLE (U := puncture k) inf_le_right ≫
      (ProjectiveLine.chartYIso k).hom).appTop.hom
        (AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 1))) := rfl

end PuncturedLine

end AlgebraicGeometry.MultiplicativeGroup
