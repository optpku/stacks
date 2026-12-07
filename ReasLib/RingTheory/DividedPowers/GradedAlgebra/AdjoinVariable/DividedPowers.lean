module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers.Odd
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers.EvenStructure

/-! # Divided-power lifts for an even-degree adjoined variable -/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- The base inclusion into an even-variable extension preserves the transported divided powers. -/
theorem inclusion_map_gamma (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ) (x : A.evenPositivePart) :
    (inclusion A d hd).evenMap (gammaA n x) =
      dividedPowers A d gammaA hd hpos n ((inclusion A d hd).evenPositiveMap x) := by
  exact (dividedPowers_isCanonical A d gammaA hd hpos).base n x |>.symm

/-- The canonical inclusion into an even-variable extension as a divided-power morphism. -/
def inclusionDP (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) :
    NonnegGradedAlgebra.DividedPowers.Hom gammaA (dividedPowers A d gammaA hd hpos) where
  toGradedHom := inclusion A d hd
  map_gamma := inclusion_map_gamma A d gammaA hd hpos

/-- Forgetting divided powers from the canonical even-variable inclusion recovers `inclusion`. -/
@[simp]
theorem inclusionDP_toGradedHom (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) :
    (inclusionDP A d gammaA hd hpos).toGradedHom = inclusion A d hd := by
  rfl

/-- The lift determined by the canonical divided monomials of a positive even target element
preserves divided powers. -/
theorem lift_map_gamma (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1))) (n : ℕ)
    (x : (algebra A (2 * (q + 1)) (even_two_mul (q + 1))).evenPositivePart) :
    (lift A (2 * (q + 1)) (even_two_mul (q + 1)) g.toGradedHom
        (DividedMonomials.ofGamma gammaB q z)).evenMap
          (dividedPowers A (2 * (q + 1)) gammaA (even_two_mul (q + 1))
            (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ q)) n x) =
      gammaB n ((lift A (2 * (q + 1)) (even_two_mul (q + 1)) g.toGradedHom
        (DividedMonomials.ofGamma gammaB q z)).evenPositiveMap x) := sorry

/-- The canonical divided-power lift out of an extension by a variable in degree
`2 * (q + 1)`. -/
def liftDP (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1))) :
    NonnegGradedAlgebra.DividedPowers.Hom
      (dividedPowers A (2 * (q + 1)) gammaA (even_two_mul (q + 1))
        (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ q))) gammaB where
  toGradedHom := lift A (2 * (q + 1)) (even_two_mul (q + 1)) g.toGradedHom
    (DividedMonomials.ofGamma gammaB q z)
  map_gamma := lift_map_gamma A gammaA q gammaB g z

/-- Forgetting divided powers from the canonical even-variable lift recovers evaluation at the
target divided monomials. -/
@[simp]
theorem liftDP_toGradedHom (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1))) :
    (liftDP A gammaA q gammaB g z).toGradedHom =
      lift A (2 * (q + 1)) (even_two_mul (q + 1)) g.toGradedHom
        (DividedMonomials.ofGamma gammaB q z) := by
  rfl

/-- The positive even-variable divided-power lift restricts to its prescribed base morphism. -/
@[simp]
theorem inclusionDP_comp_liftDP (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1))) :
    NonnegGradedAlgebra.DividedPowers.Hom.comp (liftDP A gammaA q gammaB g z)
      (inclusionDP A (2 * (q + 1)) gammaA (even_two_mul (q + 1))
        (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ q))) = g := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  exact lift_base A (2 * (q + 1)) (even_two_mul (q + 1)) g.toGradedHom
    (DividedMonomials.ofGamma gammaB q z)

/-- The positive even-variable divided-power lift sends the adjoined generator to the prescribed
element. -/
@[simp]
theorem liftDP_generator (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1))) :
    (liftDP A gammaA q gammaB g z).toGradedHom.map (2 * (q + 1))
      (generator A (2 * (q + 1))) = z := by
  change (lift A _ _ g.toGradedHom (DividedMonomials.ofGamma gammaB q z)).map _ _ = z
  rw [lift_generator, DividedMonomials.ofGamma_generator]

/-- A divided-power morphism out of the positive even-variable extension is determined by its
base restriction and generator value. -/
theorem liftDP_unique (gammaA : NonnegGradedAlgebra.DividedPowers A) (q : ℕ)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB)
    (z : B.piece (2 * (q + 1)))
    (f : NonnegGradedAlgebra.DividedPowers.Hom
      (dividedPowers A (2 * (q + 1)) gammaA (even_two_mul (q + 1))
        (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ q))) gammaB)
    (hbase : NonnegGradedAlgebra.DividedPowers.Hom.comp f
      (inclusionDP A (2 * (q + 1)) gammaA (even_two_mul (q + 1))
        (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ q))) = g)
    (hgenerator : f.toGradedHom.map (2 * (q + 1))
      (generator A (2 * (q + 1))) = z) :
    f = liftDP A gammaA q gammaB g z := sorry

namespace DividedMonomials

/-- The canonical half-degree index used to present a positive even degree as
`2 * (halfIndex d + 1)`. -/
def halfIndex (d : ℕ+) : ℕ :=
  (d : ℕ) / 2 - 1

/-- A positive even degree is twice the successor of its canonical half-degree index. -/
theorem two_mul_halfIndex_succ (d : ℕ+) (hd : Even (d : ℕ)) :
    2 * (halfIndex d + 1) = (d : ℕ) := by
  have hdiv : 2 * ((d : ℕ) / 2) = (d : ℕ) := Nat.two_mul_div_two_of_even hd
  have hpos := d.property
  change 2 * ((d : ℕ) / 2 - 1 + 1) = (d : ℕ)
  have hquot : 1 ≤ (d : ℕ) / 2 := by
    by_contra h
    have hz : (d : ℕ) / 2 = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.mul_zero] at hdiv
    exact (Nat.ne_of_gt hpos) hdiv.symm
  rw [Nat.sub_add_cancel hquot]
  exact hdiv

/-- The homogeneous coefficient obtained by transporting the canonical divided power from the
half-degree presentation to an arbitrary positive even degree. -/
def ofEvenGammaCoefficient (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) (i : ℕ) : B.piece (i * (d : ℕ)) :=
  B.pieceCast (congrArg (fun e : ℕ ↦ i * e) (two_mul_halfIndex_succ d hd)) <|
    (ofGamma gamma (halfIndex d)
      (B.pieceCast (two_mul_halfIndex_succ d hd).symm x)).coefficient i

private theorem transportCoefficient_zero (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) :
    B.pieceCast (congrArg (fun q : ℕ ↦ 0 * q) h) (t.coefficient 0) =
      cast (congrArg B.piece (Nat.zero_mul f).symm) GradedMonoid.GOne.one := by
  cases h
  exact t.coefficient_zero

private theorem transportCoefficient_mul (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) (i j : ℕ) :
    cast (congrArg B.piece (Nat.add_mul i j f).symm)
        (GradedMonoid.GMul.mul
          (B.pieceCast (congrArg (fun q : ℕ ↦ i * q) h) (t.coefficient i))
          (B.pieceCast (congrArg (fun q : ℕ ↦ j * q) h) (t.coefficient j))) =
      Nat.choose (i + j) i •
        B.pieceCast (congrArg (fun q : ℕ ↦ (i + j) * q) h) (t.coefficient (i + j)) := by
  cases h
  exact t.coefficient_mul i j

private theorem transportCoefficient_generator (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) :
    cast (congrArg B.piece (Nat.one_mul f))
        (B.pieceCast (congrArg (fun q : ℕ ↦ 1 * q) h) (t.coefficient 1)) =
      B.pieceCast h t.generator := by
  cases h
  rfl

private theorem pieceCast_symm_cancel (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (x : B.piece f) :
    B.pieceCast h (B.pieceCast h.symm x) = x := by
  cases h
  rfl

/-- The zeroth transported even divided-monomial coefficient is the graded unit. -/
theorem ofEvenGammaCoefficient_zero (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) :
    ofEvenGammaCoefficient B gamma d hd x 0 =
      cast (congrArg B.piece (Nat.zero_mul (d : ℕ)).symm)
        GradedMonoid.GOne.one := by
  exact transportCoefficient_zero B (two_mul_halfIndex_succ d hd)
    (ofGamma gamma (halfIndex d) (B.pieceCast (two_mul_halfIndex_succ d hd).symm x))

/-- Transported even divided-monomial coefficients satisfy the binomial multiplication law. -/
theorem ofEvenGammaCoefficient_mul (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) (i j : ℕ) :
    cast (congrArg B.piece (Nat.add_mul i j (d : ℕ)).symm)
        (GradedMonoid.GMul.mul
          (ofEvenGammaCoefficient B gamma d hd x i)
          (ofEvenGammaCoefficient B gamma d hd x j)) =
      Nat.choose (i + j) i • ofEvenGammaCoefficient B gamma d hd x (i + j) := by
  exact transportCoefficient_mul B (two_mul_halfIndex_succ d hd)
    (ofGamma gamma (halfIndex d) (B.pieceCast (two_mul_halfIndex_succ d hd).symm x)) i j

/-- The divided-monomial family canonically induced by the divided powers of a homogeneous
element in an arbitrary positive even degree. -/
@[stacks 09PM "canonical divided monomials in positive even degree"]
def ofEvenGamma (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) : DividedMonomials B d where
  coefficient := ofEvenGammaCoefficient B gamma d hd x
  coefficient_zero := ofEvenGammaCoefficient_zero B gamma d hd x
  coefficient_mul := ofEvenGammaCoefficient_mul B gamma d hd x

/-- The coefficients of `ofEvenGamma` are the transported homogeneous divided powers of the
chosen element. -/
@[simp]
theorem ofEvenGamma_coefficient (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) (i : ℕ) :
    (ofEvenGamma B gamma d hd x).coefficient i =
      ofEvenGammaCoefficient B gamma d hd x i := by
  rfl

/-- The generator of `ofEvenGamma` is the chosen positive even homogeneous element. -/
@[simp]
theorem ofEvenGamma_generator (B : NonnegGradedAlgebra.{u, v} R)
    (gamma : NonnegGradedAlgebra.DividedPowers B) (d : ℕ+) (hd : Even (d : ℕ))
    (x : B.piece d) : (ofEvenGamma B gamma d hd x).generator = x := by
  change cast (congrArg B.piece (Nat.one_mul (d : ℕ)))
    (ofEvenGammaCoefficient B gamma d hd x 1) = x
  rw [ofEvenGammaCoefficient, transportCoefficient_generator, ofGamma_generator]
  exact pieceCast_symm_cancel B (two_mul_halfIndex_succ d hd) x

end DividedMonomials

/-- The graded-algebra evaluation map determined by a divided-power morphism on the base and a
homogeneous generator image in arbitrary positive even degree. -/
def liftPositiveMap (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) :
    algebra A d hd ⟶ B :=
  lift A d hd g.toGradedHom (DividedMonomials.ofEvenGamma B gammaB d hd x)

/-- The arbitrary-positive-even-degree evaluation map preserves divided powers. -/
theorem liftPositiveMap_map_gamma (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d)
    (n : ℕ) (a : (algebra A d hd).evenPositivePart) :
    (liftPositiveMap A gammaA d hd gammaB g x).evenMap
        (dividedPowers A d gammaA hd d.2 n a) =
      gammaB n ((liftPositiveMap A gammaA d hd gammaB g x).evenPositiveMap a) := sorry

/-- The divided-power lift from an even-variable algebra in arbitrary positive even degree. -/
@[stacks 09PM "positive-even-degree divided-power lift"]
def liftPositiveDP (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) :
    NonnegGradedAlgebra.DividedPowers.Hom
      (dividedPowers A d gammaA hd d.2) gammaB where
  toGradedHom := liftPositiveMap A gammaA d hd gammaB g x
  map_gamma := liftPositiveMap_map_gamma A gammaA d hd gammaB g x

/-- Forgetting divided powers from `liftPositiveDP` recovers its explicit evaluation map. -/
@[simp]
theorem liftPositiveDP_toGradedHom (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) :
    (liftPositiveDP A gammaA d hd gammaB g x).toGradedHom =
      liftPositiveMap A gammaA d hd gammaB g x := by
  rfl

/-- The arbitrary-positive-even-degree divided-power lift restricts to its prescribed base
morphism. -/
@[simp]
theorem inclusionDP_comp_liftPositiveDP (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) :
    NonnegGradedAlgebra.DividedPowers.Hom.comp
        (liftPositiveDP A gammaA d hd gammaB g x)
        (inclusionDP A d gammaA hd d.2) = g := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  exact lift_base A d hd g.toGradedHom (DividedMonomials.ofEvenGamma B gammaB d hd x)

/-- The arbitrary-positive-even-degree lift sends each source divided monomial to the
corresponding canonical divided power of the chosen generator image. -/
@[simp]
theorem liftPositiveDP_dividedMonomial (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) (i : ℕ) :
    (liftPositiveDP A gammaA d hd gammaB g x).toGradedHom.map (i * (d : ℕ))
        (dividedMonomial A d i) =
      (DividedMonomials.ofEvenGamma B gammaB d hd x).coefficient i := by
  exact lift_dividedMonomial A d hd g.toGradedHom
    (DividedMonomials.ofEvenGamma B gammaB d hd x) i

/-- The arbitrary-positive-even-degree lift sends the adjoined generator to the chosen
homogeneous element. -/
@[simp]
theorem liftPositiveDP_generator (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d) :
    (liftPositiveDP A gammaA d hd gammaB g x).toGradedHom.map d (generator A d) = x := by
  change (lift A d hd g.toGradedHom (DividedMonomials.ofEvenGamma B gammaB d hd x)).map d _ = x
  rw [lift_generator, DividedMonomials.ofEvenGamma_generator]

/-- A divided-power morphism out of an arbitrary positive even-variable extension is determined
by its base restriction and generator value. -/
theorem liftPositiveDP_unique (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (d : ℕ+) (hd : Even (d : ℕ))
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (x : B.piece d)
    (p : NonnegGradedAlgebra.DividedPowers.Hom
      (dividedPowers A d gammaA hd d.2) gammaB)
    (hbase : NonnegGradedAlgebra.DividedPowers.Hom.comp p
      (inclusionDP A d gammaA hd d.2) = g)
    (hgenerator : p.toGradedHom.map d (generator A d) = x) :
    p = liftPositiveDP A gammaA d hd gammaB g x := sorry

end Even

end NonnegGradedAlgebra.Adjoin
