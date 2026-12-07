module

public import Mathlib.RingTheory.PowerSeries.Exp
public import ReasLib.AlgebraicGeometry.ChernClass.Total
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

namespace ChernCharacter

/-- The formal exponential of an element of a ring over `ℚ`, represented coefficientwise
as a power series. -/
def exp {R : Type u} [Ring R] [Algebra ℚ R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun i ↦ algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * a ^ i

/-- The coefficient of `exp a` in degree `i` is `a ^ i / i!`. -/
theorem coeff_exp {R : Type u} [Ring R] [Algebra ℚ R] (a : R) (i : ℕ) :
    PowerSeries.coeff i (exp a) =
      algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * a ^ i := PowerSeries.coeff_mk _ _

/-- The source's coefficient formula, evaluated using the canonical augmented
Newton polynomials. The rank is the separate degree-zero datum. The argument
`c i` records the degree-`i` Chern coefficient for positive `i`.

The Newton-polynomial owner uses mathlib's proved elementary-symmetric
equivalence; this definition does not extract data from its unproved
compatibility lemmas or from an existence theorem for Chern characters. -/
def fromChernCoefficients {R : Type u} [CommRing R] [Algebra ℚ R]
    (rank : R) (c : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
    (ChernPolynomial.Newton.augmented n).eval₂ (Int.castRingHom R)
      (fun i ↦ if i = 0 then rank else c i)

theorem coeff_fromChernCoefficients {R : Type u} [CommRing R] [Algebra ℚ R]
    (rank : R) (c : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (fromChernCoefficients rank c) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        (ChernPolynomial.Newton.augmented n).eval₂ (Int.castRingHom R)
          (fun i ↦ if i = 0 then rank else c i) := PowerSeries.coeff_mk _ _

@[simp] theorem coeff_zero_fromChernCoefficients
    {R : Type u} [CommRing R] [Algebra ℚ R] (rank : R) (c : ℕ → R) :
    PowerSeries.coeff 0 (fromChernCoefficients rank c) = rank := by
  simp [coeff_fromChernCoefficients, ChernPolynomial.Newton.augmented_zero]

/-- Changing a zero-indexed Chern input has no effect: rank is carried by its
own Newton variable. -/
theorem fromChernCoefficients_congr {R : Type u} [CommRing R] [Algebra ℚ R]
    (rank : R) (c d : ℕ → R) (h : ∀ i, i ≠ 0 → c i = d i) :
    fromChernCoefficients rank c = fromChernCoefficients rank d := by
  have hv : (fun i ↦ if i = 0 then rank else c i) =
      (fun i ↦ if i = 0 then rank else d i) := by
    funext i
    split_ifs with hi
    · rfl
    · exact h i hi
  simp only [fromChernCoefficients, hv]

/-- The explicit coefficient construction is natural in the coefficient algebra. -/
theorem map_fromChernCoefficients
    {R : Type u} {R' : Type v} [CommRing R] [CommRing R']
    [Algebra ℚ R] [Algebra ℚ R'] (f : R →ₐ[ℚ] R') (rank : R) (c : ℕ → R) :
    PowerSeries.map f.toRingHom (fromChernCoefficients rank c) =
      fromChernCoefficients (f rank) (fun i ↦ f (c i)) := by
  have hf : f.toRingHom.comp (Int.castRingHom R) = Int.castRingHom R' := by
    ext n
    simp
  have hs (q : ℚ) : f.toRingHom (algebraMap ℚ R q) = algebraMap ℚ R' q :=
    f.commutes q
  have hv : (fun i ↦ f.toRingHom (if i = 0 then rank else c i)) =
      (fun i ↦ if i = 0 then f rank else f (c i)) := by
    funext i
    split_ifs <;> rfl
  ext n
  rw [PowerSeries.coeff_map, coeff_fromChernCoefficients,
    coeff_fromChernCoefficients, map_mul, hs, MvPolynomial.hom_eval₂, hf, hv]

end ChernCharacter

/-- A natural Chern character from vector-bundle `K₀` to the completed graded
cohomology ring, normalized on classes of line bundles. -/
structure ChernCharacter
    {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
    (A : Cᵒᵖ ⥤ RingCat.{x})
    (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
    [∀ X, GradedAlgebra (Agrade X)]
    (firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1)
    [∀ X, Algebra ℚ (A.obj (Opposite.op X))] where
  /-- The Chern character on the vector-bundle Grothendieck ring. -/
  app : ∀ X, Scheme.VectorBundleK0 (toScheme.obj X) →+*
    PowerSeries (A.obj (Opposite.op X))
  /-- The coefficient of degree `i` belongs to the degree-`i` part of cohomology. -/
  coeff_mem : ∀ X (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) (i : ℕ),
    PowerSeries.coeff i (app X alpha) ∈ Agrade X i
  /-- Chern characters commute with pullback. -/
  naturality : ∀ {X' X : C} (f : X' ⟶ X)
      (alpha : Scheme.VectorBundleK0 (toScheme.obj X)),
    PowerSeries.map (A.map f.op).hom (app X alpha) =
      app X' (Scheme.VectorBundleK0.pullback (toScheme.map f) alpha)
  /-- On a Picard class `L`, the Chern character is `exp(c₁(L))`. -/
  lineBundle : ∀ (X : C) (L : (toScheme.obj X).PicardGroup),
    app X (picardK0Class (toScheme.obj X) L) =
      ChernCharacter.exp (firstChernClass X L : A.obj (Opposite.op X))

namespace ChernCharacter

variable {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
  (A : Cᵒᵖ ⥤ RingCat.{x})
  (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
  [∀ X, GradedAlgebra (Agrade X)]
  (firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1)
  [∀ X, Algebra ℚ (A.obj (Opposite.op X))]

/-- Two Chern characters are equal when their objectwise ring homomorphisms agree. -/
@[ext]
theorem ext
    (ch ch' : ChernCharacter toScheme A Agrade firstChernClass)
    (h : ∀ X, ch.app X = ch'.app X) : ch = ch' := by
  cases ch with
  | mk app mem natural line =>
    cases ch' with
    | mk app' mem' natural' line' =>
      have happ : app = app' := funext h
      cases happ
      rfl

/-- On a line-bundle class, the coefficient of degree `i` is
`c₁(L) ^ i / i!`. -/
theorem lineBundle_coeff
    (ch : ChernCharacter toScheme A Agrade firstChernClass)
    (X : C) (L : (toScheme.obj X).PicardGroup) (i : ℕ) :
    PowerSeries.coeff i (ch.app X (picardK0Class (toScheme.obj X) L)) =
      algebraMap ℚ (A.obj (Opposite.op X)) ((i.factorial : ℚ)⁻¹) *
        (firstChernClass X L : A.obj (Opposite.op X)) ^ i := by
  rw [ch.lineBundle, coeff_exp]

end ChernCharacter

namespace TotalChernClass

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
  {A : Cᵒᵖ ⥤ RingCat.{x}}
  {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
  {firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1}

/-- Evaluate the character coefficient formula on existing total Chern data
in a commutative coefficient algebra. The separate rank input must come from
the geometric rank construction when assembling the global character. -/
def characterSeriesIn {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (f : A.obj (Opposite.op X) →+* R) (rank : R)
    (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) : PowerSeries R :=
  ChernCharacter.fromChernCoefficients rank
    (fun n ↦ f (PowerSeries.coeff n (↑(c.appUnit X alpha))))

theorem characterSeriesIn_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (f : A.obj (Opposite.op X) →+* R) (rank : R)
    (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) (n : ℕ) :
    PowerSeries.coeff n (c.characterSeriesIn X f rank alpha) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        (ChernPolynomial.Newton.augmented n).eval₂ (Int.castRingHom R)
          (fun i ↦ if i = 0 then rank else f (PowerSeries.coeff i (c.app X alpha))) :=
  ChernCharacter.coeff_fromChernCoefficients _ _ _

@[simp] theorem characterSeriesIn_coeff_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (f : A.obj (Opposite.op X) →+* R) (rank : R)
    (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    PowerSeries.coeff 0 (c.characterSeriesIn X f rank alpha) = rank :=
  ChernCharacter.coeff_zero_fromChernCoefficients _ _

end TotalChernClass

/-- A graded cohomology theory valued in `ℚ`-algebras admits a unique natural Chern
character on vector-bundle Grothendieck rings with the prescribed line-bundle values. -/
theorem existsUniqueChernCharacter
    {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
    (A : Cᵒᵖ ⥤ RingCat.{x})
    (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
    [∀ X, GradedAlgebra (Agrade X)] [∀ X, Algebra ℚ (A.obj (Opposite.op X))]
    {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) :
    ∃ ch : ChernCharacter toScheme A Agrade S.firstChernClass,
      ∀ ch', ch' = ch := sorry

end AlgebraicGeometry.ChernClass
