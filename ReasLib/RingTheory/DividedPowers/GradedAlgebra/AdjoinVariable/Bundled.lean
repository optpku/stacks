module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled.Implementation
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled.Odd
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled.EvenAlgebra

/-!
# Divided-monomial families and the even-variable universal property

Bundled divided monomials and their explicit evaluation lifts.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- A divided-monomial family in degree `d`: its `i`th term has degree `i * d`, starts at the
unit, and multiplies with the binomial coefficient. -/
@[stacks 09PI "target divided monomials"]
structure DividedMonomials (B : NonnegGradedAlgebra.{u, v} R) (d : ℕ) where
  /-- The target value of the divided monomial `T ^ (i)`. -/
  coefficient (i : ℕ) : B.piece (i * d)
  /-- The zeroth divided monomial is the graded unit. -/
  coefficient_zero :
    coefficient 0 = cast (congrArg B.piece (Nat.zero_mul d).symm) GradedMonoid.GOne.one
  /-- Divided monomials multiply with the canonical binomial coefficient. -/
  coefficient_mul (i j : ℕ) :
    cast (congrArg B.piece (Nat.add_mul i j d).symm)
        (GradedMonoid.GMul.mul (coefficient i) (coefficient j)) =
      Nat.choose (i + j) i • coefficient (i + j)

namespace DividedMonomials

variable {B C : NonnegGradedAlgebra.{u, v} R} {d : ℕ}

/-- The defining unit and multiplication laws of a divided-monomial family. -/
theorem spec (t : DividedMonomials B d) :
    t.coefficient 0 =
        cast (congrArg B.piece (Nat.zero_mul d).symm) GradedMonoid.GOne.one ∧
      ∀ i j, cast (congrArg B.piece (Nat.add_mul i j d).symm)
          (GradedMonoid.GMul.mul (t.coefficient i) (t.coefficient j)) =
        Nat.choose (i + j) i • t.coefficient (i + j) := by
  exact ⟨t.coefficient_zero, t.coefficient_mul⟩

/-- Divided-monomial families are determined by their homogeneous coefficients. -/
@[ext]
theorem ext {s t : DividedMonomials B d}
    (h : ∀ i, s.coefficient i = t.coefficient i) : s = t := by
  cases s with
  | mk sc sz sm =>
    cases t with
    | mk tc tz tm =>
      have hc : sc = tc := funext h
      cases hc
      rfl

/-- The homogeneous coefficients obtained by applying a graded-algebra morphism to a
divided-monomial family. -/
def mapCoefficient (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C) (i : ℕ) :
    C.piece (i * d) :=
  f.map (i * d) (t.coefficient i)

/-- Mapping a divided-monomial family preserves its zeroth coefficient. -/
theorem mapCoefficient_zero (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C) :
    mapCoefficient t f 0 =
      cast (congrArg C.piece (Nat.zero_mul d).symm) GradedMonoid.GOne.one := by
  unfold mapCoefficient
  rw [t.coefficient_zero, Implementation.hom_map_cast f (Nat.zero_mul d).symm, f.map_one]

/-- Mapping a divided-monomial family preserves its binomial multiplication law. -/
theorem mapCoefficient_mul (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C)
    (i j : ℕ) :
    cast (congrArg C.piece (Nat.add_mul i j d).symm)
        (GradedMonoid.GMul.mul (mapCoefficient t f i) (mapCoefficient t f j)) =
      Nat.choose (i + j) i • mapCoefficient t f (i + j) := by
  unfold mapCoefficient
  rw [← f.map_mul, ← Implementation.hom_map_cast f (Nat.add_mul i j d).symm,
    t.coefficient_mul, map_nsmul]

/-- A graded-algebra morphism transports a divided-monomial family coefficientwise. -/
def map (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C) :
    DividedMonomials C d where
  coefficient := mapCoefficient t f
  coefficient_zero := mapCoefficient_zero t f
  coefficient_mul := mapCoefficient_mul t f

/-- Transporting divided monomials applies the morphism degreewise to their coefficients. -/
@[simp]
theorem map_coefficient (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C) (i : ℕ) :
    (t.map f).coefficient i = f.map (i * d) (t.coefficient i) := by
  rfl

/-- Transport by the identity graded-algebra morphism fixes a divided-monomial family. -/
@[simp]
theorem map_id (t : DividedMonomials B d) :
    t.map (NonnegGradedAlgebra.Hom.id B) = t := by
  apply ext
  intro i
  rfl

/-- Transport of divided-monomial families respects composition. -/
@[simp]
theorem map_comp (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C)
    {D : NonnegGradedAlgebra.{u, v} R} (g : NonnegGradedAlgebra.Hom C D) :
    t.map (NonnegGradedAlgebra.Hom.comp g f) = (t.map f).map g := by
  apply ext
  intro i
  rfl

/-- The divided monomials carried by the canonical even-variable algebra. -/
@[stacks 09PI "canonical source divided monomials"]
def source (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ) (hd : Even d) :
    DividedMonomials (algebra A d hd) d where
  coefficient := dividedMonomial A d
  coefficient_zero := dividedMonomial_zero A d
  coefficient_mul := dividedMonomial_mul A d

/-- The coefficients of the canonical source family are the explicit divided monomials. -/
@[simp]
theorem source_coefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ) (hd : Even d)
    (i : ℕ) : (source A d hd).coefficient i = dividedMonomial A d i := by
  rfl

/-- A morphism out of the even-variable algebra records the images of all source divided
monomials as a target family. -/
def ofHom (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ) (hd : Even d)
    (f : NonnegGradedAlgebra.Hom (algebra A d hd) B) : DividedMonomials B d :=
  (source A d hd).map f

/-- The family extracted from a morphism evaluates to that morphism on each source divided
monomial. -/
@[simp]
theorem ofHom_coefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ) (hd : Even d)
    (f : NonnegGradedAlgebra.Hom (algebra A d hd) B) (i : ℕ) :
    (ofHom A d hd f).coefficient i = f.map (i * d) (dividedMonomial A d i) := by
  rfl

/-- Extracting divided monomials from a composite morphism is coefficientwise transport of the
family extracted from the first morphism. -/
@[simp]
theorem ofHom_comp (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ) (hd : Even d)
    (f : NonnegGradedAlgebra.Hom (algebra A d hd) B)
    (g : NonnegGradedAlgebra.Hom B C) :
    ofHom A d hd (NonnegGradedAlgebra.Hom.comp g f) = (ofHom A d hd f).map g := by
  apply ext
  intro i
  rfl

/-- The degree-`d` element represented by the first divided monomial. -/
def generator (t : DividedMonomials B d) : B.piece d :=
  cast (congrArg B.piece (Nat.one_mul d)) (t.coefficient 1)

/-- Transporting a divided-monomial family transports its degree-`d` generator. -/
@[simp]
theorem map_generator (t : DividedMonomials B d) (f : NonnegGradedAlgebra.Hom B C) :
    (t.map f).generator = f.map d t.generator := by
  change cast (congrArg C.piece (Nat.one_mul d))
    (f.map (1 * d) (t.coefficient 1)) =
    f.map d (cast (congrArg B.piece (Nat.one_mul d)) (t.coefficient 1))
  exact (Implementation.hom_map_cast f (Nat.one_mul d) (t.coefficient 1)).symm

/-- Divided powers on a target algebra provide the canonical divided-monomial coefficients of a
positive even homogeneous element. -/
def ofDividedPowers (gamma : NonnegGradedAlgebra.DividedPowers B) (q : ℕ)
    (x : B.piece (2 * (q + 1))) (i : ℕ) : B.piece (i * (2 * (q + 1))) :=
  cast (congrArg B.piece (Nat.mul_left_comm i 2 (q + 1)).symm) (gamma.gammaPiece i q x)

/-- The canonical divided-monomial coefficients start with the graded unit. -/
theorem ofDividedPowers_zero (gamma : NonnegGradedAlgebra.DividedPowers B) (q : ℕ)
    (x : B.piece (2 * (q + 1))) :
    ofDividedPowers gamma q x 0 =
      cast (congrArg B.piece (Nat.zero_mul (2 * (q + 1))).symm) GradedMonoid.GOne.one := by
  unfold ofDividedPowers NonnegGradedAlgebra.DividedPowers.gammaPiece
  rw [gamma.gamma_zero]
  unfold NonnegGradedAlgebra.oneEven NonnegGradedAlgebra.evenHom
  rw [DirectSum.component.of, dif_pos (Nat.zero_mul (q + 1)).symm]
  rw [Implementation.recOn_eq_cast (β := fun e : ℕ ↦ B.piece (2 * e))
    (Nat.zero_mul (q + 1)).symm]
  exact Implementation.cast_comp _ _ _ _

/-- Canonical divided-monomial coefficients multiply with the binomial coefficient. -/
theorem ofDividedPowers_mul (gamma : NonnegGradedAlgebra.DividedPowers B) (q i j : ℕ)
    (x : B.piece (2 * (q + 1))) :
    cast (congrArg B.piece (Nat.add_mul i j (2 * (q + 1))).symm)
        (GradedMonoid.GMul.mul
          (ofDividedPowers gamma q x i) (ofDividedPowers gamma q x j)) =
      Nat.choose (i + j) i • ofDividedPowers gamma q x (i + j) := sorry

/-- The divided-monomial family canonically induced by a target divided-power structure. -/
def ofGamma (gamma : NonnegGradedAlgebra.DividedPowers B) (q : ℕ)
    (x : B.piece (2 * (q + 1))) : DividedMonomials B (2 * (q + 1)) where
  coefficient := ofDividedPowers gamma q x
  coefficient_zero := ofDividedPowers_zero gamma q x
  coefficient_mul := fun i j ↦ ofDividedPowers_mul gamma q i j x

/-- The coefficients of the canonical family induced by divided powers are homogeneous divided
powers of the chosen element. -/
@[simp]
theorem ofGamma_coefficient (gamma : NonnegGradedAlgebra.DividedPowers B) (q i : ℕ)
    (x : B.piece (2 * (q + 1))) :
    (ofGamma gamma q x).coefficient i = ofDividedPowers gamma q x i := by
  rfl

/-- The generator of the canonical family induced by divided powers is the chosen homogeneous
element. -/
@[simp]
theorem ofGamma_generator (gamma : NonnegGradedAlgebra.DividedPowers B) (q : ℕ)
    (x : B.piece (2 * (q + 1))) : (ofGamma gamma q x).generator = x := by
  change cast (congrArg B.piece (Nat.one_mul (2 * (q + 1))))
    (ofDividedPowers gamma q x 1) = x
  unfold ofDividedPowers NonnegGradedAlgebra.DividedPowers.gammaPiece
  rw [gamma.gamma_one]
  have hpos : B.evenPositiveToEven (B.evenPositiveHom q x) = B.evenHom (q + 1) x := by
    exact DirectSum.toModule_lof R (M := fun e : ℕ ↦ B.piece (2 * (e + 1)))
      (φ := fun e ↦ B.evenHom (e + 1)) q x
  rw [hpos]
  change cast _ (cast _ ((DirectSum.component R ℕ (fun e ↦ B.piece (2 * e))
    (1 * (q + 1))) (B.evenHom (q + 1) x))) = x
  unfold NonnegGradedAlgebra.evenHom
  rw [DirectSum.component.of, dif_pos (Nat.one_mul (q + 1)).symm]
  rw [Implementation.recOn_eq_cast (β := fun e : ℕ ↦ B.piece (2 * e))
    (Nat.one_mul (q + 1)).symm]
  rw [cast_cast]
  exact Implementation.cast_roundtrip _ _ _

end DividedMonomials

/-- The degreewise evaluation map determined by a base map and divided monomials in the target. -/
def liftMap {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B)
    (t : DividedMonomials B d) (m : ℕ) : Piece A d m →ₗ[R] B.piece m :=
  Implementation.evalMap id A B d m g t.coefficient

/-- Even-variable evaluation preserves the graded unit. -/
theorem liftMap_one {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B)
    (t : DividedMonomials B d) :
    liftMap A d g t 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one := sorry

/-- Even-variable evaluation preserves homogeneous multiplication when the adjoined degree is
even, so its target divided monomials commute with the base image without a Koszul sign. -/
theorem liftMap_mul (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B)
    (t : DividedMonomials B d) (m n : ℕ) (a : Piece A d m) (b : Piece A d n) :
    liftMap A d g t (m + n) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (liftMap A d g t m a) (liftMap A d g t n b) := sorry

/-- The explicit graded-algebra lift determined by a base map and target divided monomials. -/
def lift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B)
    (t : DividedMonomials B d) : algebra A d hd ⟶ B where
  map := liftMap A d g t
  map_one := liftMap_one A d g t
  map_mul := liftMap_mul A d hd g t

/-- The explicit even-variable lift restricts to the prescribed base map. -/
@[simp]
theorem lift_base (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) : inclusion A d hd ≫ lift A d hd g t = g := sorry

/-- The explicit even-variable lift sends the generator to the first divided monomial. -/
@[simp]
theorem lift_generator (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) :
    (lift A d hd g t).map d (generator A d) = t.generator := sorry

/-- The explicit even-variable lift sends every divided monomial to its prescribed target
coefficient. -/
@[simp]
theorem lift_dividedMonomial (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) (i : ℕ) :
    (lift A d hd g t).map (i * d) (dividedMonomial A d i) = t.coefficient i := sorry

/-- Extracting the divided-monomial family of an even-variable lift recovers the prescribed
family. -/
@[simp]
theorem DividedMonomials.ofHom_lift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) :
    DividedMonomials.ofHom A d hd (lift A d hd g t) = t := by
  apply DividedMonomials.ext
  intro i
  exact lift_dividedMonomial A d hd g t i

/-- Every morphism out of an even-variable extension is the lift of its base restriction and its
extracted divided-monomial family. -/
theorem hom_eq_lift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (f : algebra A d hd ⟶ B) :
    f = lift A d hd (inclusion A d hd ≫ f) (DividedMonomials.ofHom A d hd f) := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ f = inclusion A d hd ≫
      lift A d hd (inclusion A d hd ≫ f) (DividedMonomials.ofHom A d hd f)
    rw [lift_base]
  · show ∀ i, f.map (i * d) (dividedMonomial A d i) =
      (lift A d hd (inclusion A d hd ≫ f) (DividedMonomials.ofHom A d hd f)).map
        (i * d) (dividedMonomial A d i)
    intro i
    rw [lift_dividedMonomial]
    rfl

/-- Postcomposition of an even-variable lift acts on its base map and divided-monomial family. -/
@[simp]
theorem lift_comp (hd : Even d) {B C : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) (f : B ⟶ C) :
    lift A d hd g t ≫ f = lift A d hd (g ≫ f) (t.map f) := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ (lift A d hd g t ≫ f) =
      inclusion A d hd ≫ lift A d hd (g ≫ f) (t.map f)
    rw [← Category.assoc, lift_base, lift_base]
  · show ∀ i, (lift A d hd g t ≫ f).map (i * d) (dividedMonomial A d i) =
      (lift A d hd (g ≫ f) (t.map f)).map (i * d) (dividedMonomial A d i)
    intro i
    change f.map (i * d) ((lift A d hd g t).map (i * d) (dividedMonomial A d i)) = _
    rw [lift_dividedMonomial, lift_dividedMonomial]
    rfl

/-- A morphism from the even-variable extension has the prescribed base restriction and divided
monomial values. -/
def IsLift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) (f : algebra A d hd ⟶ B) : Prop :=
  inclusion A d hd ≫ f = g ∧
    ∀ i, f.map (i * d) (dividedMonomial A d i) = t.coefficient i

/-- The explicit even-variable lift satisfies its universal specification. -/
theorem lift_isLift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) : IsLift A d hd g t (lift A d hd g t) := by
  exact ⟨lift_base A d hd g t, lift_dividedMonomial A d hd g t⟩

/-- Every morphism satisfying the even-variable universal specification is the explicit lift. -/
theorem lift_unique (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) (f : algebra A d hd ⟶ B)
    (hf : IsLift A d hd g t f) : f = lift A d hd g t := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ f = inclusion A d hd ≫ lift A d hd g t
    rw [lift_base]
    exact hf.1
  · show ∀ i, f.map (i * d) (dividedMonomial A d i) =
      (lift A d hd g t).map (i * d) (dividedMonomial A d i)
    intro i
    rw [lift_dividedMonomial]
    exact hf.2 i

/-- A base map and a divided-monomial target family determine a unique even-variable lift. -/
theorem existsUnique_lift (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (t : DividedMonomials B d) :
    ∃! f : algebra A d hd ⟶ B, IsLift A d hd g t f := by
  exact ⟨lift A d hd g t, lift_isLift A d hd g t, fun f hf ↦
    lift_unique A d hd g t f hf⟩

end Even

end NonnegGradedAlgebra.Adjoin
