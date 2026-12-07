module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Tail-algebra localization maps

The polynomial comparison in More on Morphisms, Section 37.51 sends the copy
`a^(e)` of a tail element to `a * T^e`. Its inverse after inverting `σ(f)`
sends `T` to `f^(1) / σ(f)`. The latter formula works for every positive
degree, including nilpotent `f`; no nonzerodivisor assumption is used.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.ProjSpec.RawInput

variable (R : RawInput)

attribute [local instance] Scheme.Hom.AbsoluteProjModel.gradeSetLike
  Scheme.Hom.AbsoluteProjModel.gradeAddSubgroupClass
  Scheme.Hom.AbsoluteProjModel.grading_inst

/-- Forget the tail bound on a homogeneous piece of `B`. -/
def tailCoefficient (e : ℕ) : R.B.grading e →+ R.A.ring :=
  { toFun := fun b => (R.tailPieceIso e ⟨b, Submodule.subset_span b.property⟩).val
    map_zero' := by
      have h := congrArg Subtype.val (R.tailPieceIso e).map_zero
      exact h
    map_add' := fun b c => by
      have h := congrArg Subtype.val
        ((R.tailPieceIso e).map_add
          ⟨b, Submodule.subset_span b.property⟩
          ⟨c, Submodule.subset_span c.property⟩)
      exact h }

/-- The coefficient of a product is the product of coefficients. -/
theorem tailCoefficient_mul {e k : ℕ} (b : R.B.grading e) (c : R.B.grading k) :
    R.tailCoefficient (e + k) ((SetLike.gMul R.B.grading).mul b c) =
      R.tailCoefficient e b * R.tailCoefficient k c :=
  R.tailPieceIso_mul e k b c (Submodule.subset_span b.property)
    (Submodule.subset_span c.property)
    (Submodule.subset_span (SetLike.mul_mem_graded b.property c.property))

/-- The unit of the degree-zero tail is the original unit. -/
theorem tailCoefficient_one :
    R.tailCoefficient 0 (@GradedMonoid.GOne.one ℕ (fun n => R.B.grading n) _ _) = 1 := by
  change (R.tailPieceIso 0
    ⟨1, Submodule.subset_span (SetLike.one_mem_graded R.B.grading)⟩).val = 1
  have h := R.tailPieceIso_σ 1
  simpa only [map_one] using h

/-- On each tail piece the polynomial map is the monomial with that coefficient. -/
def tailMonomial (e : ℕ) : R.B.grading e →+ Polynomial R.A.ring :=
  (Polynomial.monomial e).toAddMonoidHom.comp (R.tailCoefficient e)

/-- The explicit map `B → A[T]`, obtained by summing homogeneous monomials. -/
def tailPolynomial : R.B.ring →+* Polynomial R.A.ring :=
  (DirectSum.toSemiring (R.tailMonomial)
    (by
      change Polynomial.monomial 0 _ = 1
      rw [R.tailCoefficient_one, Polynomial.monomial_zero_left, map_one])
    (by
      intro e k b c
      change Polynomial.monomial (e + k) _ =
        Polynomial.monomial e _ * Polynomial.monomial k _
      rw [R.tailCoefficient_mul, Polynomial.monomial_mul_monomial])).comp
    (DirectSum.decomposeRingEquiv R.B.grading).toRingHom

/-- The polynomial map has its advertised value on homogeneous elements. -/
@[simp] theorem tailPolynomial_homogeneous (e : ℕ) (b : R.B.grading e) :
    R.tailPolynomial b = Polynomial.monomial e (R.tailCoefficient e b) := by
  change DirectSum.toAddMonoid R.tailMonomial
    (DirectSum.decompose R.B.grading b) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

/-- The original ring maps to constant polynomials. -/
@[simp] theorem tailPolynomial_σ (a : R.A.ring) :
    R.tailPolynomial (R.σ a) = Polynomial.C a := by
  have h := R.tailPolynomial_homogeneous 0 ⟨R.σ a, R.σ_mem_zero a⟩
  simpa only [tailCoefficient, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    R.tailPieceIso_σ, Polynomial.monomial_zero_left] using h

/-- The tail coefficient retains all the information in a homogeneous piece. -/
theorem tailCoefficient_injective (e : ℕ) : Function.Injective (R.tailCoefficient e) := by
  intro b c h
  have h' : (⟨b, Submodule.subset_span b.property⟩ :
      Submodule.span ℤ (R.B.grading e : Set R.B.ring)) =
      ⟨c, Submodule.subset_span c.property⟩ :=
    (R.tailPieceIso e).injective (Subtype.ext h)
  exact Subtype.ext (congrArg
    (fun x : Submodule.span ℤ (R.B.grading e : Set R.B.ring) => x.val) h')

/-- The coefficient of the polynomial is the corresponding homogeneous tail component. -/
@[simp] theorem coeff_tailPolynomial (e : ℕ) (b : R.B.ring) :
    (R.tailPolynomial b).coeff e =
      R.tailCoefficient e (DirectSum.decompose R.B.grading b e) := by
  classical
  refine DirectSum.Decomposition.inductionOn R.B.grading ?_ ?_ ?_ b
  · simp
  · intro k c
    rw [R.tailPolynomial_homogeneous, DirectSum.decompose_coe]
    by_cases h : k = e
    · subst k
      simp
    · simp [Polynomial.coeff_monomial, h, DirectSum.of_eq_of_ne, Ne.symm h]
  · intro b c hb hc
    rw [map_add, Polynomial.coeff_add, DirectSum.decompose_add]
    change _ = R.tailCoefficient e
      (DirectSum.decompose R.B.grading b e + DirectSum.decompose R.B.grading c e)
    rw [map_add, hb, hc]

/-- The tail algebra embeds in the polynomial ring; no localization is needed here. -/
theorem tailPolynomial_injective : Function.Injective R.tailPolynomial := by
  intro b c h
  apply (DirectSum.decompose R.B.grading).injective
  apply DFinsupp.ext
  intro e
  apply R.tailCoefficient_injective e
  simpa only [R.coeff_tailPolynomial] using congrArg (Polynomial.coeff · e) h

/-- A tail element can be placed back in the specified homogeneous component of `B`. -/
def tailElement (e : ℕ) (a : tail R.A e) : R.B.ring :=
  ((R.tailPieceIso e).symm a).val

/-- The inverse tail identification lands in the actual homogeneous subset, since its
integer span equals that subset. -/
theorem tailElement_mem (e : ℕ) (a : tail R.A e) :
    R.tailElement e a ∈ R.B.grading e := by
  have h : Submodule.span ℤ (R.B.grading e : Set R.B.ring) ≤
      Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading R.B.grading e :=
    Submodule.span_le.mpr (fun _ hx => hx)
  exact h ((R.tailPieceIso e).symm a).property

/-- Placing a tail element in `B` and then reading its coefficient recovers it. -/
@[simp] theorem tailCoefficient_tailElement (e : ℕ) (a : tail R.A e) :
    R.tailCoefficient e ⟨R.tailElement e a, R.tailElement_mem e a⟩ = a := by
  change (R.tailPieceIso e ((R.tailPieceIso e).symm a)).val = a.val
  rw [AddEquiv.apply_symm_apply]

/-- The polynomial image of the copy of a tail element. -/
@[simp] theorem tailPolynomial_tailElement (e : ℕ) (a : tail R.A e) :
    R.tailPolynomial (R.tailElement e a) = Polynomial.monomial e a.val := by
  have h := R.tailPolynomial_homogeneous e ⟨R.tailElement e a, R.tailElement_mem e a⟩
  simpa only [R.tailCoefficient_tailElement] using h

/-- A positive-degree homogeneous element belongs to the first tail. -/
theorem homogeneous_mem_firstTail {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    (f : R.A.ring) ∈ tail R.A 1 := by
  exact (le_iSup (fun n : {n : ℕ // 1 ≤ n} =>
    Submodule.span ℤ (R.A.grading n.val : Set R.A.ring)) ⟨d, hd⟩)
      (Submodule.subset_span f.property)

/-- The ordinary localization of `B` at the degree-zero element `σ(f)`. -/
abbrev sigmaLocalization (f : R.A.ring) := Localization.Away (R.σ f)

/-- The coefficient localization `A[1/f]`. -/
abbrev coefficientLocalization (f : R.A.ring) := Localization.Away f

/-- Map each coefficient to `A[1/f]`, keeping the polynomial variable. -/
def localizedTailPolynomial (f : R.A.ring) :
    R.B.ring →+* Polynomial (R.coefficientLocalization f) :=
  (Polynomial.mapRingHom (algebraMap R.A.ring (R.coefficientLocalization f))).comp
    R.tailPolynomial

/-- The denominator has a proven unit image, using the actual localization unit. -/
theorem localizedTailPolynomial_σ_isUnit (f : R.A.ring) :
    IsUnit (R.localizedTailPolynomial f (R.σ f)) := by
  change IsUnit (Polynomial.map _ (R.tailPolynomial (R.σ f)))
  rw [R.tailPolynomial_σ, Polynomial.map_C]
  exact (IsLocalization.Away.algebraMap_isUnit f).map Polynomial.C

/-- Forward polynomial comparison, defined by the localization universal property. -/
def sigmaToPolynomial (f : R.A.ring) :
    R.sigmaLocalization f →+* Polynomial (R.coefficientLocalization f) :=
  IsLocalization.Away.lift (R.σ f) (R.localizedTailPolynomial_σ_isUnit f)

/-- The coefficient map of the inverse comparison is the localization of `σ`. -/
def sigmaCoefficients (f : R.A.ring) :
    R.coefficientLocalization f →+* R.sigmaLocalization f :=
  IsLocalization.Away.lift f
    (show IsUnit (((algebraMap R.B.ring (R.sigmaLocalization f)).comp R.σ.hom) f) from
      IsLocalization.Away.algebraMap_isUnit (R.σ f))

/-- The image of `T` is the explicit fraction `f^(1) / σ(f)`. -/
def sigmaVariable {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.sigmaLocalization (f : R.A.ring) :=
  Localization.mk (R.tailElement 1 ⟨f, R.homogeneous_mem_firstTail hd f⟩)
    ⟨R.σ f, Submonoid.mem_powers _⟩

/-- The inverse polynomial comparison is evaluation at the specified fraction. -/
def polynomialToSigma {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    Polynomial (R.coefficientLocalization (f : R.A.ring)) →+*
      R.sigmaLocalization (f : R.A.ring) :=
  Polynomial.eval₂RingHom (R.sigmaCoefficients f) (R.sigmaVariable hd f)

/-- On the original algebra the comparison sends each tail piece to its monomial. -/
@[simp] theorem sigmaToPolynomial_homogeneous (f : R.A.ring) (e : ℕ)
    (b : R.B.grading e) :
    R.sigmaToPolynomial f (algebraMap R.B.ring (R.sigmaLocalization f) b) =
      Polynomial.monomial e
        (algebraMap R.A.ring (R.coefficientLocalization f) (R.tailCoefficient e b)) := by
  simp [sigmaToPolynomial, localizedTailPolynomial]

/-- The coefficient localization extends the original map `σ`. -/
@[simp] theorem sigmaCoefficients_algebraMap (f a : R.A.ring) :
    R.sigmaCoefficients f (algebraMap R.A.ring (R.coefficientLocalization f) a) =
      algebraMap R.B.ring (R.sigmaLocalization f) (R.σ a) := by
  simp [sigmaCoefficients]

/-- Clearing the displayed denominator recovers the copy in the first tail. -/
theorem sigmaVariable_mul_denominator {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.sigmaVariable hd f *
        algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring)) (R.σ f) =
      algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring))
        (R.tailElement 1 ⟨f, R.homogeneous_mem_firstTail hd f⟩) := by
  unfold sigmaVariable
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

/-- The polynomial embedding proves the denominator-clearing identity in the tail ring. -/
theorem tailPolynomial_clear {d : ℕ} (hd : 0 < d) (f : R.A.grading d)
    (e : ℕ) (b : R.B.grading e) :
    R.σ (R.tailCoefficient e b) *
        R.tailElement 1 ⟨f, R.homogeneous_mem_firstTail hd f⟩ ^ e =
      (b : R.B.ring) * R.σ f ^ e := by
  apply R.tailPolynomial_injective
  simp only [map_mul, map_pow, R.tailPolynomial_σ, R.tailPolynomial_tailElement,
    R.tailPolynomial_homogeneous, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one,
    mul_pow]
  ac_rfl

/-- The inverse has the required value on every homogeneous element of `B`. -/
theorem polynomialToSigma_on_homogeneous {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (e : ℕ) (b : R.B.grading e) :
    R.polynomialToSigma hd f
        (Polynomial.monomial e
          (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))
            (R.tailCoefficient e b))) =
      algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring)) b := by
  change Polynomial.eval₂ _ _ (Polynomial.monomial e _) = _
  rw [Polynomial.eval₂_monomial, R.sigmaCoefficients_algebraMap]
  apply ((IsLocalization.Away.algebraMap_isUnit (R.σ (f : R.A.ring))).pow e).mul_right_cancel
  calc
    _ = algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring))
        (R.σ (R.tailCoefficient e b) *
          R.tailElement 1 ⟨f, R.homogeneous_mem_firstTail hd f⟩ ^ e) := by
      rw [mul_assoc, ← mul_pow, R.sigmaVariable_mul_denominator, ← map_pow, ← map_mul]
    _ = _ := by rw [R.tailPolynomial_clear hd f e b, map_mul, map_pow]

/-- The explicitly defined maps are inverse on `B[1/σ(f)]`. -/
theorem polynomialToSigma_sigmaToPolynomial {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (b : R.sigmaLocalization (f : R.A.ring)) :
    R.polynomialToSigma hd f (R.sigmaToPolynomial f b) = b := by
  have h : (R.polynomialToSigma hd f).comp (R.sigmaToPolynomial f) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (R.σ (f : R.A.ring)))
    apply RingHom.ext
    intro c
    change R.polynomialToSigma hd f
      (R.sigmaToPolynomial f (algebraMap R.B.ring _ c)) = algebraMap R.B.ring _ c
    refine DirectSum.Decomposition.inductionOn R.B.grading ?_ ?_ ?_ c
    · simp
    · intro e a
      rw [R.sigmaToPolynomial_homogeneous, R.polynomialToSigma_on_homogeneous]
    · intro a c ha hc
      simpa only [map_add] using congrArg₂ (· + ·) ha hc
  exact RingHom.congr_fun h b

/-- The explicitly defined maps are inverse on `A[1/f][T]`. -/
theorem sigmaToPolynomial_variable {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.sigmaToPolynomial f (R.sigmaVariable hd f) = Polynomial.X := by
  apply ((IsLocalization.Away.algebraMap_isUnit (f : R.A.ring)).map
    (Polynomial.C : R.coefficientLocalization (f : R.A.ring) →+*
      Polynomial (R.coefficientLocalization (f : R.A.ring)))).mul_right_cancel
  have h := congrArg (R.sigmaToPolynomial (f : R.A.ring))
    (R.sigmaVariable_mul_denominator hd f)
  rw [map_mul] at h
  have hσ : R.sigmaToPolynomial f
      (algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring)) (R.σ f)) =
      Polynomial.C (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) f) := by
    simp [sigmaToPolynomial, localizedTailPolynomial]
  rw [hσ] at h
  rw [h]
  simp only [sigmaToPolynomial, IsLocalization.Away.lift_eq, localizedTailPolynomial,
    RingHom.comp_apply, Polynomial.coe_mapRingHom, R.tailPolynomial_tailElement,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  exact mul_comm _ _

/-- The explicitly defined maps are inverse on `A[1/f][T]`. -/
theorem sigmaToPolynomial_polynomialToSigma {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (p : Polynomial (R.coefficientLocalization (f : R.A.ring))) :
    R.sigmaToPolynomial f (R.polynomialToSigma hd f p) = p := by
  have hC : (R.sigmaToPolynomial (f : R.A.ring)).comp (R.sigmaCoefficients f) =
      Polynomial.C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (f : R.A.ring))
    apply RingHom.ext
    intro a
    simp [sigmaToPolynomial, sigmaCoefficients, localizedTailPolynomial]
  have h : (R.sigmaToPolynomial (f : R.A.ring)).comp (R.polynomialToSigma hd f) =
      RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa only [RingHom.comp_apply, RingHom.id_apply, polynomialToSigma,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using RingHom.congr_fun hC a
    · simpa [polynomialToSigma] using R.sigmaToPolynomial_variable hd f
  exact RingHom.congr_fun h p

/-- The polynomial comparison, with both maps constructed before their inverse laws. -/
def sigmaPolynomialEquiv {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.sigmaLocalization (f : R.A.ring) ≃+*
      Polynomial (R.coefficientLocalization (f : R.A.ring)) where
  __ := R.sigmaToPolynomial f
  invFun := R.polynomialToSigma hd f
  left_inv := R.polynomialToSigma_sigmaToPolynomial hd f
  right_inv := R.sigmaToPolynomial_polynomialToSigma hd f

/-- The comparison agrees with the original coefficient structure map. -/
@[simp] theorem sigmaToPolynomial_σ (f a : R.A.ring) :
    R.sigmaToPolynomial f (algebraMap R.B.ring (R.sigmaLocalization f) (R.σ a)) =
      Polynomial.C (algebraMap R.A.ring (R.coefficientLocalization f) a) := by
  simp [sigmaToPolynomial, localizedTailPolynomial]

/-- The inverse extends `σ` on coefficients. -/
@[simp] theorem polynomialToSigma_C {d : ℕ} (hd : 0 < d) (f : R.A.grading d)
    (a : R.A.ring) :
    R.polynomialToSigma hd f
        (Polynomial.C (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a)) =
      algebraMap R.B.ring (R.sigmaLocalization (f : R.A.ring)) (R.σ a) := by
  simp [polynomialToSigma, sigmaCoefficients]

/-- The inverse sends the polynomial variable to the displayed fraction. -/
@[simp] theorem polynomialToSigma_X {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.polynomialToSigma hd f Polynomial.X = R.sigmaVariable hd f := by
  simp [polynomialToSigma]

/-! ## Homogeneous pieces of the actual coefficient localization -/

/-- The degree-`n` subgroup of `A[1/f]`: it is generated by the homogeneous fractions
`a/f^k` with `deg(a) = k * deg(f) + n`. This definition also handles zero rings. -/
def localizedPiece {d : ℕ} (f : R.A.grading d) (n : ℤ) :
    AddSubgroup (R.coefficientLocalization (f : R.A.ring)) :=
  AddSubgroup.closure {x | ∃ (k i : ℕ), (i : ℤ) = (k * d : ℕ) + n ∧
    ∃ a : R.A.grading i,
      x = (Localization.mk (a : R.A.ring) ⟨(f : R.A.ring) ^ k,
        ⟨k, rfl⟩⟩ : R.coefficientLocalization (f : R.A.ring))}

/-- Homogeneous fractions multiply by adding their integral degrees. -/
theorem localizedPiece_mul {d : ℕ} (f : R.A.grading d) {n m : ℤ}
    {x y : R.coefficientLocalization (f : R.A.ring)}
    (hx : x ∈ R.localizedPiece f n) (hy : y ∈ R.localizedPiece f m) :
    x * y ∈ R.localizedPiece f (n + m) := by
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∀ y ∈ R.localizedPiece f m, x * y ∈ R.localizedPiece f (n + m))
    ?_ ?_ ?_ ?_ hx y hy
  · intro x hx y hy
    refine AddSubgroup.closure_induction
      (p := fun y _ => x * y ∈ R.localizedPiece f (n + m)) ?_ ?_ ?_ ?_ hy
    · intro y hy
      obtain ⟨k, i, hi, a, rfl⟩ := hx
      obtain ⟨l, j, hj, b, rfl⟩ := hy
      apply AddSubgroup.subset_closure
      refine ⟨k + l, i + j, ?_, (SetLike.gMul R.A.grading).mul a b, ?_⟩
      · simp only [Nat.cast_add, Nat.add_mul] at *
        omega
      · rw [Localization.mk_mul]
        congr 1
        exact Subtype.ext (pow_add (f : R.A.ring) k l).symm
    · simpa only [mul_zero] using (R.localizedPiece f (n + m)).zero_mem
    · intro y z hy hz hxy hxz
      simpa only [mul_add] using (R.localizedPiece f (n + m)).add_mem hxy hxz
    · intro y hy hxy
      simpa only [mul_neg] using (R.localizedPiece f (n + m)).neg_mem hxy
  · intro y hy
    simpa only [zero_mul] using (R.localizedPiece f (n + m)).zero_mem
  · intro x z hx hz hxy hzy y hy
    simpa only [add_mul] using (R.localizedPiece f (n + m)).add_mem (hxy y hy) (hzy y hy)
  · intro x hx hxy y hy
    simpa only [neg_mul] using (R.localizedPiece f (n + m)).neg_mem (hxy y hy)

/-- The fraction `1/1` has degree zero. -/
theorem localizedPiece_one {d : ℕ} (f : R.A.grading d) :
    1 ∈ R.localizedPiece f 0 := by
  apply AddSubgroup.subset_closure
  refine ⟨0, 0, by simp, ⟨1, SetLike.one_mem_graded R.A.grading⟩, ?_⟩
  simp

instance localizedPiece_gradedMonoid {d : ℕ} (f : R.A.grading d) :
    SetLike.GradedMonoid (R.localizedPiece f) where
  one_mem := R.localizedPiece_one f
  mul_mem := by
    intro i j x y hx hy
    exact R.localizedPiece_mul f hx hy

instance localizedPiece_nat_gradedMonoid {d : ℕ} (f : R.A.grading d) :
    SetLike.GradedMonoid (fun n : ℕ => R.localizedPiece f (n : ℤ)) where
  one_mem := R.localizedPiece_one f
  mul_mem := by
    intro i j x y hx hy
    simpa only [Nat.cast_add] using R.localizedPiece_mul f hx hy

/-- The actual direct sum of all homogeneous pieces of `A[1/f]`. -/
abbrev integerLocalizedSum {d : ℕ} (f : R.A.grading d) :=
  DirectSum ℤ (fun n => R.localizedPiece f n)

/-- The actual direct sum of the nonnegative homogeneous pieces of `A[1/f]`. -/
abbrev nonnegativeLocalizedSum {d : ℕ} (f : R.A.grading d) :=
  DirectSum ℕ (fun n => R.localizedPiece f (n : ℤ))

/-- Regard a homogeneous element of `A` as the same fraction with denominator one. -/
def localizedHomogeneous {d : ℕ} (f : R.A.grading d) (e : ℕ) :
    R.A.grading e →+ R.localizedPiece f (e : ℤ) where
  toFun a := ⟨algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a,
    AddSubgroup.subset_closure
      ⟨0, e, by simp, a, by simp only [pow_zero]; rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext
    (map_add (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)))
      (a : R.A.ring) (b : R.A.ring))

/-- Include the localized image of a homogeneous element in the integral sum. -/
def integerLocalizedGenerator {d : ℕ} (f : R.A.grading d) (e : ℕ) :
    R.A.grading e →+ R.integerLocalizedSum f :=
  (DirectSum.of (fun n : ℤ => R.localizedPiece f n) (e : ℤ)).comp
    (R.localizedHomogeneous f e)

/-- The homogeneous coefficient maps preserve the graded unit. -/
theorem integerLocalizedGenerator_one {d : ℕ} (f : R.A.grading d) :
    R.integerLocalizedGenerator f 0
      (@GradedMonoid.GOne.one ℕ (fun n => R.A.grading n) _ _) = 1 := by
  change DirectSum.of (fun n : ℤ => R.localizedPiece f n) 0
    ⟨algebraMap R.A.ring _ 1, _⟩ = 1
  rw [DirectSum.one_def]
  apply congrArg (DirectSum.of (fun n : ℤ => R.localizedPiece f n) 0)
  apply Subtype.ext
  exact map_one (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)))

/-- The homogeneous coefficient maps preserve graded multiplication. -/
theorem integerLocalizedGenerator_mul {d : ℕ} (f : R.A.grading d)
    {e k : ℕ} (a : R.A.grading e) (b : R.A.grading k) :
    R.integerLocalizedGenerator f (e + k) ((SetLike.gMul R.A.grading).mul a b) =
      R.integerLocalizedGenerator f e a * R.integerLocalizedGenerator f k b := by
  change DirectSum.of (fun n : ℤ => R.localizedPiece f n) ((e + k : ℕ) : ℤ)
    ⟨algebraMap R.A.ring _ ((a : R.A.ring) * (b : R.A.ring)), _⟩ =
    DirectSum.of (fun n : ℤ => R.localizedPiece f n) (e : ℤ) _ *
      DirectSum.of (fun n : ℤ => R.localizedPiece f n) (k : ℤ) _
  rw [DirectSum.of_mul_of]
  simp only [Int.natCast_add, map_mul]
  congr 1

/-- Decompose `A` and send each piece to the corresponding localized piece. -/
def integerLocalizedBase {d : ℕ} (f : R.A.grading d) :
    R.A.ring →+* R.integerLocalizedSum f :=
  (DirectSum.toSemiring (R.integerLocalizedGenerator f)
    (R.integerLocalizedGenerator_one f) (R.integerLocalizedGenerator_mul f)).comp
    (DirectSum.decomposeRingEquiv R.A.grading).toRingHom

/-- On a homogeneous element the integral decomposition has a single summand. -/
@[simp] theorem integerLocalizedBase_homogeneous {d : ℕ} (f : R.A.grading d)
    (e : ℕ) (a : R.A.grading e) :
    R.integerLocalizedBase f a = R.integerLocalizedGenerator f e a := by
  change DirectSum.toAddMonoid (R.integerLocalizedGenerator f)
    (DirectSum.decompose R.A.grading a) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]

/-- The prescribed inverse of `f` in the integral sum is `1/f` in degree `-d`. -/
def integerLocalizedInverse {d : ℕ} (f : R.A.grading d) : R.integerLocalizedSum f :=
  DirectSum.of _ (-(d : ℤ))
    ⟨Localization.mk 1 ⟨(f : R.A.ring), Submonoid.mem_powers _⟩,
      AddSubgroup.subset_closure
        ⟨1, 0, by simp, ⟨1, SetLike.one_mem_graded R.A.grading⟩, by simp⟩⟩

/-- Equal fractions in equal degrees define the same homogeneous summand. -/
theorem integerLocalized_of_eq {d : ℕ} (f : R.A.grading d) {n m : ℤ} (hnm : n = m)
    (a : R.localizedPiece f n) (b : R.localizedPiece f m)
    (hab : (a : R.coefficientLocalization (f : R.A.ring)) = b) :
    DirectSum.of (fun j : ℤ => R.localizedPiece f j) n a =
      DirectSum.of (fun j : ℤ => R.localizedPiece f j) m b := by
  subst m
  exact congrArg (DirectSum.of (fun j : ℤ => R.localizedPiece f j) n) (Subtype.ext hab)

/-- The explicit homogeneous fractions `f/1` and `1/f` multiply to one. -/
theorem integerLocalizedBase_mul_inverse {d : ℕ} (f : R.A.grading d) :
    R.integerLocalizedBase f f * R.integerLocalizedInverse f = 1 := by
  rw [R.integerLocalizedBase_homogeneous]
  change DirectSum.of _ (d : ℤ) _ * DirectSum.of _ (-(d : ℤ)) _ = 1
  rw [DirectSum.of_mul_of]
  have h : algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) f *
      (Localization.mk 1 ⟨(f : R.A.ring), Submonoid.mem_powers _⟩ :
        R.coefficientLocalization (f : R.A.ring)) = 1 := by
    rw [Localization.mk_eq_mk']
    simpa only [map_one] using IsLocalization.mk'_spec'_mk
      (R.coefficientLocalization (f : R.A.ring)) 1 (f : R.A.ring) (Submonoid.mem_powers _)
  rw [DirectSum.one_def]
  apply R.integerLocalized_of_eq f (show (d : ℤ) + -(d : ℤ) = 0 by omega)
  exact h

/-- An explicit unit, with specified inverse; no inverse is selected from a bijectivity
or existence assertion. -/
def integerLocalizedUnit {d : ℕ} (f : R.A.grading d) : (R.integerLocalizedSum f)ˣ where
  val := R.integerLocalizedBase f f
  inv := R.integerLocalizedInverse f
  val_inv := R.integerLocalizedBase_mul_inverse f
  inv_val := by rw [mul_comm, R.integerLocalizedBase_mul_inverse]

/-- The explicit integral decomposition of a localized element. -/
def integerLocalizedDecomposition {d : ℕ} (f : R.A.grading d) :
    R.coefficientLocalization (f : R.A.ring) →+* R.integerLocalizedSum f :=
  IsLocalization.Away.lift (f : R.A.ring) (R.integerLocalizedUnit f).isUnit

/-- The decomposition extends the original graded coefficient map. -/
@[simp] theorem integerLocalizedDecomposition_algebraMap {d : ℕ} (f : R.A.grading d)
    (a : R.A.ring) :
    R.integerLocalizedDecomposition f
      (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a) =
      R.integerLocalizedBase f a :=
  IsLocalization.Away.lift_eq _ _ _

/-- Sum the homogeneous fractions in the ambient coefficient localization. -/
def integerLocalizedAugmentation {d : ℕ} (f : R.A.grading d) :
    R.integerLocalizedSum f →+* R.coefficientLocalization (f : R.A.ring) :=
  DirectSum.coeRingHom (R.localizedPiece f)

/-- Decomposition does not change the value of a fraction. -/
theorem integerLocalizedAugmentation_decomposition {d : ℕ} (f : R.A.grading d)
    (x : R.coefficientLocalization (f : R.A.ring)) :
    R.integerLocalizedAugmentation f (R.integerLocalizedDecomposition f x) = x := by
  have h : (R.integerLocalizedAugmentation f).comp (R.integerLocalizedDecomposition f) =
      RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (f : R.A.ring))
    apply RingHom.ext
    intro a
    change R.integerLocalizedAugmentation f
      (R.integerLocalizedDecomposition f (algebraMap R.A.ring _ a)) = algebraMap R.A.ring _ a
    rw [integerLocalizedDecomposition, IsLocalization.Away.lift_eq]
    refine DirectSum.Decomposition.inductionOn R.A.grading ?_ ?_ ?_ a
    · simp
    · intro e b
      rw [R.integerLocalizedBase_homogeneous]
      exact DirectSum.coeRingHom_of _ _ _
    · intro a b ha hb
      simpa only [map_add] using congrArg₂ (· + ·) ha hb
  exact RingHom.congr_fun h x

/-- Decomposition of a homogeneous fraction is concentrated in its prescribed degree. -/
theorem integerLocalizedDecomposition_fraction {d : ℕ} (f : R.A.grading d)
    (n : ℤ) (k i : ℕ) (hi : (i : ℤ) = (k * d : ℕ) + n)
    (a : R.A.grading i) :
    R.integerLocalizedDecomposition f (Localization.mk (a : R.A.ring)
      ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩) =
    DirectSum.of (fun j : ℤ => R.localizedPiece f j) n
      ⟨Localization.mk (a : R.A.ring) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩,
        AddSubgroup.subset_closure ⟨k, i, hi, a, rfl⟩⟩ := by
  apply ((R.integerLocalizedUnit f).isUnit.pow k).mul_right_injective
  change (R.integerLocalizedBase f f) ^ k * _ = (R.integerLocalizedBase f f) ^ k * _
  have hclear :
      algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))
          ((f : R.A.ring) ^ k) *
        (Localization.mk (a : R.A.ring) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ :
          R.coefficientLocalization (f : R.A.ring)) =
      algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' (R.coefficientLocalization (f : R.A.ring))
      (a : R.A.ring) (⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (f : R.A.ring))
  have hbase : (R.integerLocalizedBase f f) ^ k =
      R.integerLocalizedDecomposition f
        (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))
          ((f : R.A.ring) ^ k)) := by
    rw [R.integerLocalizedDecomposition_algebraMap, map_pow]
  rw [hbase, ← map_mul, hclear, R.integerLocalizedDecomposition_algebraMap,
    R.integerLocalizedDecomposition_algebraMap]
  rw [R.integerLocalizedBase_homogeneous f i a,
    R.integerLocalizedBase_homogeneous f (k * d)
    ⟨(f : R.A.ring) ^ k, SetLike.pow_mem_graded k f.property⟩]
  change DirectSum.of _ (i : ℤ) _ = DirectSum.of _ ((k * d : ℕ) : ℤ) _ * _
  rw [DirectSum.of_mul_of]
  apply R.integerLocalized_of_eq f hi
  exact hclear.symm

/-- Every homogeneous sum is recovered by decomposing its value. -/
theorem integerLocalizedDecomposition_augmentation {d : ℕ} (f : R.A.grading d)
    (x : R.integerLocalizedSum f) :
    R.integerLocalizedDecomposition f (R.integerLocalizedAugmentation f x) = x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n a
    simp only [integerLocalizedAugmentation, DirectSum.coeRingHom_of]
    change R.integerLocalizedDecomposition f (a : R.coefficientLocalization (f : R.A.ring)) =
      DirectSum.of (fun j : ℤ => R.localizedPiece f j) n a
    rcases a with ⟨a, ha⟩
    induction ha using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨k, i, hi, b, rfl⟩ := hy
      exact R.integerLocalizedDecomposition_fraction f n k i hi b
    | zero =>
      change R.integerLocalizedDecomposition f 0 = DirectSum.of _ n 0
      rw [map_zero, map_zero]
    | add y z hy hz ihy ihz =>
      change R.integerLocalizedDecomposition f (y + z) =
        DirectSum.of _ n ((⟨y, hy⟩ : R.localizedPiece f n) + ⟨z, hz⟩)
      rw [map_add, map_add, ihy, ihz]
    | neg y hy ih =>
      change R.integerLocalizedDecomposition f (-y) =
        DirectSum.of _ n (-(⟨y, hy⟩ : R.localizedPiece f n))
      rw [map_neg, map_neg, ih]
  · intro a b ha hb
    simpa only [map_add] using congrArg₂ (· + ·) ha hb

/-- The localization is the direct sum of its integral homogeneous pieces, with explicit
decomposition and summation as its two functions. -/
def integerLocalizedEquiv {d : ℕ} (f : R.A.grading d) :
    R.coefficientLocalization (f : R.A.ring) ≃+* R.integerLocalizedSum f where
  __ := R.integerLocalizedDecomposition f
  invFun := R.integerLocalizedAugmentation f
  left_inv := R.integerLocalizedAugmentation_decomposition f
  right_inv := R.integerLocalizedDecomposition_augmentation f

/-! ## The chart comparisons -/

/-- Forget the tail degree by evaluating the polynomial embedding at one. -/
def forgetTail : R.B.ring →+* R.A.ring :=
  (Polynomial.evalRingHom 1).comp R.tailPolynomial

/-- Evaluation at one forgets only the external tail degree. -/
@[simp] theorem forgetTail_homogeneous (e : ℕ) (b : R.B.grading e) :
    R.forgetTail b = R.tailCoefficient e b := by
  change (R.tailPolynomial b).eval 1 = _
  rw [R.tailPolynomial_homogeneous]
  simp

/-- Forgetting the external degree is faithful on each individual tail piece. -/
theorem forgetTail_homogeneous_injective (e : ℕ) :
    Function.Injective (fun b : R.B.grading e => R.forgetTail b) := by
  intro b c h
  apply R.tailCoefficient_injective e
  simpa only [R.forgetTail_homogeneous] using h

@[simp] theorem forgetTail_σ (a : R.A.ring) : R.forgetTail (R.σ a) = a := by
  simp [forgetTail]

@[simp] theorem forgetTail_ψ {d : ℕ} (f : R.A.grading d) :
    R.forgetTail (R.ψ f) = f := by
  have h := R.tailPolynomial_homogeneous d ⟨R.ψ f, R.ψ.map_mem f.property⟩
  have hc : R.tailCoefficient d ⟨R.ψ f, R.ψ.map_mem f.property⟩ = f :=
    R.tailPieceIso_ψ d f f.property
  change (R.tailPolynomial (R.ψ f)).eval 1 = f
  rw [h, hc]
  simp

/-- The full localization at `ψ(f)`, before taking degree zero. -/
abbrev psiLocalization {d : ℕ} (f : R.A.grading d) := Localization.Away (R.ψ f)

/-- The actual degree-zero homogeneous localization `(B[1/ψ(f)])₀`. -/
abbrev psiZeroLocalization {d : ℕ} (f : R.A.grading d) :=
  HomogeneousLocalization.Away R.B.grading (R.ψ f)

/-- The ordinary localization of the map which forgets tail degrees. -/
def localizedForgetTail {d : ℕ} (f : R.A.grading d) :
    R.psiLocalization f →+* R.coefficientLocalization (f : R.A.ring) :=
  IsLocalization.Away.lift (R.ψ f)
    (show IsUnit (((algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))).comp
      R.forgetTail) (R.ψ f)) by
      simpa only [RingHom.comp_apply, R.forgetTail_ψ] using
        IsLocalization.Away.algebraMap_isUnit (f : R.A.ring))

/-- Forgetting tail degrees sends a fraction with denominator `ψ(f)^k` to the
same coefficient fraction with denominator `f^k`. -/
theorem localizedForgetTail_fraction {d : ℕ} (f : R.A.grading d)
    (b : R.B.ring) (k : ℕ) :
    R.localizedForgetTail f (Localization.mk b ⟨R.ψ f ^ k, ⟨k, rfl⟩⟩) =
      (Localization.mk (R.forgetTail b) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ :
        R.coefficientLocalization (f : R.A.ring)) := by
  apply ((IsLocalization.Away.algebraMap_isUnit (f : R.A.ring)).pow k).mul_right_injective
  have h := congrArg (R.localizedForgetTail f)
    (IsLocalization.mk'_spec' (R.psiLocalization f) b
      (⟨R.ψ f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (R.ψ f)))
  calc
    _ = algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))
        (R.forgetTail b) := by
      simpa [Localization.mk_eq_mk', map_mul, localizedForgetTail, map_pow] using h
    _ = _ := by
      simpa only [map_pow, Localization.mk_eq_mk'] using
        (IsLocalization.mk'_spec' (R.coefficientLocalization (f : R.A.ring))
          (R.forgetTail b)
          (⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (f : R.A.ring))).symm

/-- The canonical chart map to the integral homogeneous sum. -/
def psiToInteger {d : ℕ} (f : R.A.grading d) :
    R.psiZeroLocalization f →+* R.integerLocalizedSum f :=
  (R.integerLocalizedDecomposition f).comp
    ((R.localizedForgetTail f).comp
      (algebraMap (R.psiZeroLocalization f) (R.psiLocalization f)))

/-- Discard negative summands using the explicit left inverse of `ℕ → ℤ`. -/
def nonnegativePart {d : ℕ} (f : R.A.grading d)
    (x : R.integerLocalizedSum f) : R.nonnegativeLocalizedSum f :=
  DFinsupp.comapDomain' (fun n : ℕ => (n : ℤ)) (fun n => Int.toNat_natCast n) x

/-- Include the nonnegative homogeneous summands in the integral homogeneous sum. -/
def nonnegativeToIntegerLocalized {d : ℕ} (f : R.A.grading d) :
    R.nonnegativeLocalizedSum f →+* R.integerLocalizedSum f :=
  DirectSum.toSemiring
    (fun n => DirectSum.of (fun j : ℤ => R.localizedPiece f j) (n : ℤ))
    (by exact (DirectSum.one_def (fun n : ℤ => R.localizedPiece f n)).symm)
    (by
      intro i j a b
      rw [DirectSum.of_mul_of]
      try simp only [Int.natCast_add]
      rfl)

/-- The inclusion sends a summand in degree `n` to that same summand in degree `↑n`. -/
@[simp] theorem nonnegativeToIntegerLocalized_of {d : ℕ} (f : R.A.grading d)
    (n : ℕ) (a : R.localizedPiece f (n : ℤ)) :
    R.nonnegativeToIntegerLocalized f (DirectSum.of _ n a) =
      DirectSum.of (fun j : ℤ => R.localizedPiece f j) (n : ℤ) a := by
  change DirectSum.toAddMonoid (fun j : ℕ => DirectSum.of
    (fun l : ℤ => R.localizedPiece f l) (j : ℤ)) (DirectSum.of _ n a) = _
  exact DirectSum.toAddMonoid_of _ _ _

/-- Restricting an included nonnegative homogeneous sum recovers every summand. -/
@[simp] theorem nonnegativePart_inclusion {d : ℕ} (f : R.A.grading d)
    (x : R.nonnegativeLocalizedSum f) :
    R.nonnegativePart f (R.nonnegativeToIntegerLocalized f x) = x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · rw [map_zero]
    rfl
  · intro i a
    change R.nonnegativePart f
      (DirectSum.toAddMonoid (fun n : ℕ => DirectSum.of
        (fun j : ℤ => R.localizedPiece f j) (n : ℤ)) (DirectSum.of _ i a)) = _
    rw [DirectSum.toAddMonoid_of]
    apply DFinsupp.ext
    intro j
    change (DirectSum.of (fun n : ℤ => R.localizedPiece f n) (i : ℤ) a) (j : ℤ) =
      (DirectSum.of (fun n : ℕ => R.localizedPiece f (n : ℤ)) i a) j
    by_cases hji : j = i
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne, hji, Ne.symm hji]
  · intro x y hx hy
    rw [map_add]
    apply DFinsupp.ext
    intro n
    have hxn := congrArg (fun z : R.nonnegativeLocalizedSum f => z n) hx
    have hyn := congrArg (fun z : R.nonnegativeLocalizedSum f => z n) hy
    change R.nonnegativeToIntegerLocalized f x (n : ℤ) +
        R.nonnegativeToIntegerLocalized f y (n : ℤ) = x n + y n
    exact congrArg₂ (· + ·) hxn hyn

/-- The canonical inclusion of nonnegative homogeneous sums is faithful. -/
theorem nonnegativeToIntegerLocalized_injective {d : ℕ} (f : R.A.grading d) :
    Function.Injective (R.nonnegativeToIntegerLocalized f) :=
  Function.LeftInverse.injective (R.nonnegativePart_inclusion f)

/-- A numerator in the `kd`-tail has only nonnegative degrees after division by `f^k`. -/
theorem integerLocalizedDecomposition_tail {d : ℕ} (f : R.A.grading d) (k : ℕ)
    (a : tail R.A (k * d)) :
    R.integerLocalizedDecomposition f
        (Localization.mk (a : R.A.ring) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩) ∈
      (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range := by
  let g := (R.integerLocalizedDecomposition f).toAddMonoidHom.comp
    (Localization.mkAddMonoidHom (⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ :
      Submonoid.powers (f : R.A.ring)))
  let S : Submodule ℤ R.A.ring :=
    { carrier := {a | g a ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range}
      zero_mem' := by
        change g 0 ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range
        rw [map_zero]
        exact (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range.zero_mem
      add_mem' := fun hx hy => by
        change g (_ + _) ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range
        rw [map_add]
        exact (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range.add_mem hx hy
      smul_mem' := fun z a ha => by
        change g (z • a) ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range
        rw [map_zsmul]
        exact (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range.zsmul_mem ha z }
  have htail : tail R.A (k * d) ≤ S := by
    apply iSup_le
    intro i
    apply Submodule.span_le.mpr
    intro b hb
    change g b ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range
    refine ⟨DirectSum.of _ (i.val - k * d)
      ⟨Localization.mk b ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩,
        AddSubgroup.subset_closure
          ⟨k, i.val, by omega, ⟨b, hb⟩, rfl⟩⟩, ?_⟩
    change R.nonnegativeToIntegerLocalized f (DirectSum.of _ _ _) =
      R.integerLocalizedDecomposition f (Localization.mk b _)
    rw [R.integerLocalizedDecomposition_fraction f ((i.val - k * d : ℕ) : ℤ)
      k i.val (by omega) ⟨b, hb⟩]
    exact R.nonnegativeToIntegerLocalized_of f _ _
  exact htail a.property

/-- The chart map lands in the included nonnegative direct sum. -/
theorem psiToInteger_mem_nonnegative {d : ℕ} (f : R.A.grading d)
    (x : R.psiZeroLocalization f) :
    R.psiToInteger f x ∈ (R.nonnegativeToIntegerLocalized f).toAddMonoidHom.range := by
  obtain ⟨k, b, hb, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective R.B.grading (R.ψ.map_mem f.property) x
  change R.integerLocalizedDecomposition f
    (R.localizedForgetTail f (Localization.mk b ⟨R.ψ f ^ k, ⟨k, rfl⟩⟩)) ∈ _
  rw [R.localizedForgetTail_fraction]
  have hb' : b ∈ R.B.grading (k * d) := by simpa using hb
  have hc : R.forgetTail b = R.tailCoefficient (k * d) ⟨b, hb'⟩ := by
    change (R.tailPolynomial b).eval 1 = _
    rw [R.tailPolynomial_homogeneous (k * d) ⟨b, hb'⟩]
    simp
  rw [hc]
  exact R.integerLocalizedDecomposition_tail f k
    (R.tailPieceIso (k * d) ⟨b, Submodule.subset_span hb'⟩)

/-- The chart map has no negative-degree contribution, so truncation preserves products. -/
theorem psiToNonnegative_mul {d : ℕ} (hd : 0 < d) (f : R.A.grading d)
    (x y : R.psiZeroLocalization f) :
    R.nonnegativePart f (R.psiToInteger f (x * y)) =
      R.nonnegativePart f (R.psiToInteger f x) *
        R.nonnegativePart f (R.psiToInteger f y) := by
  obtain ⟨a, ha⟩ := R.psiToInteger_mem_nonnegative f x
  obtain ⟨b, hb⟩ := R.psiToInteger_mem_nonnegative f y
  change R.nonnegativeToIntegerLocalized f a = R.psiToInteger f x at ha
  change R.nonnegativeToIntegerLocalized f b = R.psiToInteger f y at hb
  rw [map_mul, ← ha, ← hb, ← map_mul, R.nonnegativePart_inclusion,
    R.nonnegativePart_inclusion, R.nonnegativePart_inclusion]

/-- The unit stays in the zero summand under nonnegative truncation. -/
theorem nonnegativePart_one {d : ℕ} (f : R.A.grading d) :
    R.nonnegativePart f 1 = 1 := by
  apply DFinsupp.ext
  intro n
  change (1 : R.integerLocalizedSum f) (n : ℤ) = (1 : R.nonnegativeLocalizedSum f) n
  by_cases hn : n = 0
  · subst n
    rfl
  · simp [DirectSum.one_def, DirectSum.of_eq_of_ne, hn]

/-- First comparison: its forward function is the explicit fraction map followed by
homogeneous decomposition and restriction to nonnegative indices. -/
def psiToNonnegative {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.psiZeroLocalization f →+* R.nonnegativeLocalizedSum f where
  toFun x := R.nonnegativePart f (R.psiToInteger f x)
  map_zero' := by
    apply DFinsupp.ext
    intro n
    change R.psiToInteger f 0 (n : ℤ) = 0
    rw [map_zero]
    rfl
  map_one' := by rw [map_one, R.nonnegativePart_one]
  map_add' x y := by
    apply DFinsupp.ext
    intro n
    change R.psiToInteger f (x + y) (n : ℤ) =
      R.psiToInteger f x (n : ℤ) + R.psiToInteger f y (n : ℤ)
    rw [map_add]
    rfl
  map_mul' := R.psiToNonnegative_mul hd f

/-- The first comparison is the nonnegative part of the integral chart map, with no
negative summands omitted from its value. -/
theorem psiToNonnegative_inclusion {d : ℕ} (hd : 0 < d) (f : R.A.grading d)
    (x : R.psiZeroLocalization f) :
    R.nonnegativeToIntegerLocalized f (R.psiToNonnegative hd f x) =
      R.psiToInteger f x := by
  obtain ⟨a, ha⟩ := R.psiToInteger_mem_nonnegative f x
  change R.nonnegativeToIntegerLocalized f a = R.psiToInteger f x at ha
  change R.nonnegativeToIntegerLocalized f
    (R.nonnegativePart f (R.psiToInteger f x)) = _
  rw [← ha, R.nonnegativePart_inclusion]

/-- The coefficient fraction map on the homogeneous chart is injective, even when
`f` is a zero divisor: vanishing is detected after multiplication by a power of `f`. -/
theorem psiToInteger_injective {d : ℕ} (f : R.A.grading d) :
    Function.Injective (R.psiToInteger f) := by
  apply (injective_iff_map_eq_zero (R.psiToInteger f)).2
  intro x hx
  have hval := congrArg (R.integerLocalizedAugmentation f) hx
  change R.integerLocalizedAugmentation f (R.integerLocalizedDecomposition f
    (R.localizedForgetTail f x.val)) = R.integerLocalizedAugmentation f 0 at hval
  rw [R.integerLocalizedAugmentation_decomposition, map_zero] at hval
  obtain ⟨k, b, hb, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective R.B.grading (R.ψ.map_mem f.property) x
  rw [HomogeneousLocalization.Away.val_mk] at hval
  have hcoeff : (Localization.mk (R.forgetTail b)
      ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩ : R.coefficientLocalization (f : R.A.ring)) = 0 :=
    (R.localizedForgetTail_fraction f b k).symm.trans hval
  rw [Localization.mk_eq_mk'] at hcoeff
  obtain ⟨⟨_, t, rfl⟩, ht⟩ :=
    (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers (f : R.A.ring))
      (S := R.coefficientLocalization (f : R.A.ring))
      (R.forgetTail b) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩).mp hcoeff
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨R.ψ f ^ t, ⟨t, rfl⟩⟩, ?_⟩
  have hmem : R.ψ f ^ t * b ∈ R.B.grading (t * d + k * d) := by
    exact SetLike.mul_mem_graded (SetLike.pow_mem_graded t (R.ψ.map_mem f.property)) hb
  have hz : (⟨R.ψ f ^ t * b, hmem⟩ : R.B.grading (t * d + k * d)) = 0 := by
    apply R.forgetTail_homogeneous_injective
    simpa only [map_mul, map_pow, R.forgetTail_ψ, ZeroMemClass.coe_zero, map_zero] using ht
  exact congrArg Subtype.val hz

/-- Every nonnegative homogeneous fraction is represented by its numerator in the
corresponding tail piece. -/
theorem psiToNonnegative_surjective {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    Function.Surjective (R.psiToNonnegative hd f) := by
  have hfrac (n k i : ℕ) (hi : (i : ℤ) = (k * d : ℕ) + (n : ℤ))
      (a : R.A.grading i) :
      DirectSum.of (fun j : ℕ => R.localizedPiece f (j : ℤ)) n
        ⟨Localization.mk (a : R.A.ring) ⟨(f : R.A.ring) ^ k, ⟨k, rfl⟩⟩,
          AddSubgroup.subset_closure ⟨k, i, hi, a, rfl⟩⟩ ∈
      (R.psiToNonnegative hd f).toAddMonoidHom.range := by
    have ha : (a : R.A.ring) ∈ tail R.A (k * d) :=
      (le_iSup (fun j : {j : ℕ // k * d ≤ j} =>
        Submodule.span ℤ (R.A.grading j.val : Set R.A.ring)) ⟨i, by omega⟩)
        (Submodule.subset_span a.property)
    let b := R.tailElement (k * d) ⟨a, ha⟩
    have hb : b ∈ R.B.grading (k • d) := R.tailElement_mem _ _
    refine ⟨HomogeneousLocalization.Away.mk R.B.grading (R.ψ.map_mem f.property) k b hb, ?_⟩
    change R.psiToNonnegative hd f
      (HomogeneousLocalization.Away.mk R.B.grading (R.ψ.map_mem f.property) k b hb) = _
    apply R.nonnegativeToIntegerLocalized_injective f
    rw [R.psiToNonnegative_inclusion]
    change R.integerLocalizedDecomposition f
      (R.localizedForgetTail f (Localization.mk b ⟨R.ψ f ^ k, ⟨k, rfl⟩⟩)) = _
    rw [R.localizedForgetTail_fraction f b k]
    rw [R.forgetTail_homogeneous (k * d) ⟨b, R.tailElement_mem _ _⟩]
    rw [R.tailCoefficient_tailElement]
    rw [R.integerLocalizedDecomposition_fraction f (n : ℤ) k i hi a]
    exact (R.nonnegativeToIntegerLocalized_of f _ _).symm
  have hpiece (n : ℕ) (a : R.localizedPiece f (n : ℤ)) :
      DirectSum.of (fun j : ℕ => R.localizedPiece f (j : ℤ)) n a ∈
        (R.psiToNonnegative hd f).toAddMonoidHom.range := by
    rcases a with ⟨a, ha⟩
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k, i, hi, a, rfl⟩ := ha
      exact hfrac n k i hi a
    | zero =>
      change DirectSum.of (fun j : ℕ => R.localizedPiece f (j : ℤ)) n
        (0 : R.localizedPiece f (n : ℤ)) ∈ _
      rw [map_zero]
      exact (R.psiToNonnegative hd f).toAddMonoidHom.range.zero_mem
    | add a b ha hb iha ihb =>
      change DirectSum.of (fun j : ℕ => R.localizedPiece f (j : ℤ)) n
        ((⟨a, ha⟩ : R.localizedPiece f (n : ℤ)) + ⟨b, hb⟩) ∈ _
      rw [map_add]
      exact (R.psiToNonnegative hd f).toAddMonoidHom.range.add_mem iha ihb
    | neg a ha ih =>
      change DirectSum.of (fun j : ℕ => R.localizedPiece f (j : ℤ)) n
        (-(⟨a, ha⟩ : R.localizedPiece f (n : ℤ))) ∈ _
      rw [map_neg]
      exact (R.psiToNonnegative hd f).toAddMonoidHom.range.neg_mem ih
  intro x
  change x ∈ (R.psiToNonnegative hd f).toAddMonoidHom.range
  refine DirectSum.induction_on x ?_ hpiece ?_
  · exact (R.psiToNonnegative hd f).toAddMonoidHom.range.zero_mem
  · intro a b ha hb
    exact (R.psiToNonnegative hd f).toAddMonoidHom.range.add_mem ha hb

/-- The specified canonical first comparison is bijective. Its inverse is determined
by the homogeneous fraction representatives used in the surjectivity proof. -/
theorem psiToNonnegative_isIso {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    IsIso (CommRingCat.ofHom (R.psiToNonnegative hd f)) := by
  have hinj : Function.Injective (R.psiToNonnegative hd f) := by
    intro x y h
    apply R.psiToInteger_injective f
    simpa only [R.psiToNonnegative_inclusion] using
      congrArg (R.nonnegativeToIntegerLocalized f) h
  exact (RingEquiv.ofBijective (R.psiToNonnegative hd f)
    ⟨hinj, R.psiToNonnegative_surjective hd f⟩).toCommRingCatIso.isIso_hom

/-- First comparison, using the unique inverse of the already specified canonical map. -/
def psiNonnegativeEquiv {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.psiZeroLocalization f ≃+* R.nonnegativeLocalizedSum f := by
  letI := R.psiToNonnegative_isIso hd f
  exact (asIso (CommRingCat.ofHom (R.psiToNonnegative hd f))).commRingCatIsoToRingEquiv

/-- The coefficient structure map on a homogeneous chart. -/
def sigmaChart {d : ℕ} (f : R.A.grading d) : R.A.ring →+* R.psiZeroLocalization f :=
  (HomogeneousLocalization.fromZeroRingHom R.B.grading (Submonoid.powers (R.ψ f))).comp
    { toFun := fun a => ⟨R.σ a, R.σ_mem_zero a⟩
      map_one' := Subtype.ext R.σ.hom.map_one
      map_mul' := fun a b => Subtype.ext (R.σ.hom.map_mul a b)
      map_zero' := Subtype.ext R.σ.hom.map_zero
      map_add' := fun a b => Subtype.ext (R.σ.hom.map_add a b) }

/-- Under the fraction map the chart coefficient map is the original localization map. -/
@[simp] theorem localizedForgetTail_sigmaChart {d : ℕ} (f : R.A.grading d)
    (a : R.A.ring) :
    R.localizedForgetTail f ((R.sigmaChart f a).val) =
      algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a := by
  change R.localizedForgetTail f (Localization.mk (R.σ a) 1) = _
  rw [Localization.mk_one_eq_algebraMap]
  simp [localizedForgetTail]

/-- The chart coefficient map is carried to the homogeneous decomposition of `a/1`. -/
@[simp] theorem psiToInteger_sigmaChart {d : ℕ} (f : R.A.grading d) (a : R.A.ring) :
    R.psiToInteger f (R.sigmaChart f a) = R.integerLocalizedBase f a := by
  change R.integerLocalizedDecomposition f
    (R.localizedForgetTail f ((R.sigmaChart f a).val)) = _
  rw [R.localizedForgetTail_sigmaChart]
  exact IsLocalization.Away.lift_eq _ _ _

/-- The chart element `σ(f)` has a proven unit image in the integral sum. -/
theorem psiToInteger_sigmaChart_isUnit {d : ℕ} (f : R.A.grading d) :
    IsUnit (R.psiToInteger f (R.sigmaChart f f)) := by
  change IsUnit (R.integerLocalizedDecomposition f
    (R.localizedForgetTail f ((R.sigmaChart f f).val)))
  rw [R.localizedForgetTail_sigmaChart]
  exact (IsLocalization.Away.algebraMap_isUnit (f : R.A.ring)).map
    (R.integerLocalizedDecomposition f)

/-- The source of the third comparison is precisely the first chart localized at `σ(f)`. -/
abbrev psiSigmaLocalization {d : ℕ} (f : R.A.grading d) :=
  Localization.Away (R.sigmaChart f f)

/-- Third comparison: extend the explicit integral chart map by inverting `σ(f)`. -/
def psiSigmaToInteger {d : ℕ} (f : R.A.grading d) :
    R.psiSigmaLocalization f →+* R.integerLocalizedSum f :=
  IsLocalization.Away.lift (R.sigmaChart f f) (R.psiToInteger_sigmaChart_isUnit f)

/-- The third map extends the integral chart map on every element of the first chart. -/
@[simp] theorem psiSigmaToInteger_algebraMap {d : ℕ} (f : R.A.grading d)
    (x : R.psiZeroLocalization f) :
    R.psiSigmaToInteger f
        (algebraMap (R.psiZeroLocalization f) (R.psiSigmaLocalization f) x) =
      R.psiToInteger f x := by
  simp [psiSigmaToInteger]

/-- The original coefficient map extends after inverting `σ(f)`. -/
def coefficientToPsiSigma {d : ℕ} (f : R.A.grading d) :
    R.coefficientLocalization (f : R.A.ring) →+* R.psiSigmaLocalization f :=
  IsLocalization.Away.lift (f : R.A.ring)
    (show IsUnit (((algebraMap (R.psiZeroLocalization f) (R.psiSigmaLocalization f)).comp
      (R.sigmaChart f)) f) from
      IsLocalization.Away.algebraMap_isUnit (R.sigmaChart f f))

/-- The lifted coefficient map agrees with `σ` on original coefficients. -/
@[simp] theorem coefficientToPsiSigma_algebraMap {d : ℕ} (f : R.A.grading d)
    (a : R.A.ring) :
    R.coefficientToPsiSigma f
      (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a) =
      algebraMap (R.psiZeroLocalization f) (R.psiSigmaLocalization f) (R.sigmaChart f a) :=
  IsLocalization.Away.lift_eq _ _ _

/-- Under the third map, localized coefficients have their usual integral decomposition. -/
theorem psiSigmaToInteger_coefficientToPsiSigma {d : ℕ} (f : R.A.grading d) :
    (R.psiSigmaToInteger f).comp (R.coefficientToPsiSigma f) =
      R.integerLocalizedDecomposition f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (f : R.A.ring))
  apply RingHom.ext
  intro a
  simp

/-- Localizing the injective chart comparison preserves injectivity. -/
theorem psiSigmaToInteger_injective {d : ℕ} (f : R.A.grading d) :
    Function.Injective (R.psiSigmaToInteger f) := by
  apply (injective_iff_map_eq_zero (R.psiSigmaToInteger f)).2
  intro x hx
  obtain ⟨a, s, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (R.sigmaChart f f)) x
  have hz : R.psiToInteger f a = 0 := by
    calc
      _ = R.psiSigmaToInteger f
          (IsLocalization.mk' (R.psiSigmaLocalization f) a s *
            algebraMap (R.psiZeroLocalization f) (R.psiSigmaLocalization f) s) := by
        rw [IsLocalization.mk'_spec, R.psiSigmaToInteger_algebraMap]
      _ = 0 := by rw [map_mul, hx, zero_mul]
  have ha : a = 0 := R.psiToInteger_injective f (hz.trans (map_zero _).symm)
  subst a
  exact IsLocalization.mk'_zero s

/-- Inverting `σ(f)` supplies every coefficient fraction and hence every integral sum. -/
theorem psiSigmaToInteger_surjective {d : ℕ} (f : R.A.grading d) :
    Function.Surjective (R.psiSigmaToInteger f) := by
  intro x
  refine ⟨R.coefficientToPsiSigma f (R.integerLocalizedAugmentation f x), ?_⟩
  change ((R.psiSigmaToInteger f).comp (R.coefficientToPsiSigma f))
    (R.integerLocalizedAugmentation f x) = x
  rw [R.psiSigmaToInteger_coefficientToPsiSigma,
    R.integerLocalizedDecomposition_augmentation]

/-- Invertibility of the specified canonical third comparison. -/
theorem psiSigmaToInteger_isIso {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    IsIso (CommRingCat.ofHom (R.psiSigmaToInteger f)) := by
  exact (RingEquiv.ofBijective (R.psiSigmaToInteger f)
    ⟨R.psiSigmaToInteger_injective f, R.psiSigmaToInteger_surjective f⟩).toCommRingCatIso.isIso_hom

/-- Third comparison, with inverse given by summation followed by the localized
coefficient structure map. -/
def psiSigmaIntegerEquiv {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    R.psiSigmaLocalization f ≃+* R.integerLocalizedSum f where
  __ := R.psiSigmaToInteger f
  invFun x := R.coefficientToPsiSigma f (R.integerLocalizedAugmentation f x)
  left_inv x := by
    apply R.psiSigmaToInteger_injective f
    change ((R.psiSigmaToInteger f).comp (R.coefficientToPsiSigma f))
      (R.integerLocalizedAugmentation f (R.psiSigmaToInteger f x)) = R.psiSigmaToInteger f x
    rw [R.psiSigmaToInteger_coefficientToPsiSigma,
      R.integerLocalizedDecomposition_augmentation]
  right_inv x := by
    change ((R.psiSigmaToInteger f).comp (R.coefficientToPsiSigma f))
      (R.integerLocalizedAugmentation f x) = x
    rw [R.psiSigmaToInteger_coefficientToPsiSigma,
      R.integerLocalizedDecomposition_augmentation]

/-- The third inverse has the stated coefficient formula on every integral sum. -/
@[simp] theorem psiSigmaIntegerEquiv_symm_apply {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (x : R.integerLocalizedSum f) :
    (R.psiSigmaIntegerEquiv hd f).symm x =
      R.coefficientToPsiSigma f (R.integerLocalizedAugmentation f x) := rfl

/-- The third comparison extends the first comparison along the canonical inclusion. -/
theorem psiSigmaToInteger_extends_nonnegative {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (x : R.psiZeroLocalization f) :
    R.psiSigmaToInteger f
        (algebraMap (R.psiZeroLocalization f) (R.psiSigmaLocalization f) x) =
      R.nonnegativeToIntegerLocalized f (R.psiToNonnegative hd f x) := by
  rw [R.psiSigmaToInteger_algebraMap, R.psiToNonnegative_inclusion]

/-! ## Further localization -/

/-- The actual localization map `A_f → A_(fh)`. -/
def coefficientFurther (f h : R.A.ring) :
    R.coefficientLocalization f →+* R.coefficientLocalization (f * h) :=
  IsLocalization.Away.lift f
    (isUnit_of_dvd_unit (map_dvd (algebraMap R.A.ring (R.coefficientLocalization (f * h)))
      (show f ∣ f * h from ⟨h, rfl⟩))
      (IsLocalization.Away.algebraMap_isUnit (f * h)))

/-- The actual localization map `B_σ(f) → B_σ(fh)`. -/
def sigmaFurther (f h : R.A.ring) :
    R.sigmaLocalization f →+* R.sigmaLocalization (f * h) :=
  IsLocalization.Away.lift (R.σ f)
    (isUnit_of_dvd_unit (map_dvd (algebraMap R.B.ring (R.sigmaLocalization (f * h)))
      (show R.σ f ∣ R.σ (f * h) from ⟨R.σ h, R.σ.hom.map_mul f h⟩))
      (IsLocalization.Away.algebraMap_isUnit (R.σ (f * h))))

/-- The polynomial comparison commutes with further localization, keeping `T` fixed. -/
theorem sigmaToPolynomial_further (f h : R.A.ring) :
    (Polynomial.mapRingHom (R.coefficientFurther f h)).comp (R.sigmaToPolynomial f) =
      (R.sigmaToPolynomial (f * h)).comp (R.sigmaFurther f h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (R.σ f))
  apply RingHom.ext
  intro b
  change (Polynomial.mapRingHom (R.coefficientFurther f h))
    (R.sigmaToPolynomial f (algebraMap R.B.ring _ b)) =
      R.sigmaToPolynomial (f * h) (R.sigmaFurther f h (algebraMap R.B.ring _ b))
  refine DirectSum.Decomposition.inductionOn R.B.grading ?_ ?_ ?_ b
  · simp
  · intro e c
    simp [sigmaToPolynomial, sigmaFurther, coefficientFurther, localizedTailPolynomial]
  · intro b c hb hc
    simpa only [map_add] using congrArg₂ (· + ·) hb hc

/-- Further localization of the actual degree-zero homogeneous chart. -/
def psiChartFurther {d e : ℕ} (f : R.A.grading d) (h : R.A.grading e) :
    R.psiZeroLocalization f →+*
      R.psiZeroLocalization ((SetLike.gMul R.A.grading).mul f h) :=
  HomogeneousLocalization.awayMap R.B.grading (R.ψ.map_mem h.property)
    (R.ψ.map_mul (f : R.A.ring) (h : R.A.ring))

/-- The integral direct-sum transition is decomposition of the ordinary localization
map. Its definition fixes every homogeneous numerator and sends `a/f^k` to
`a*h^k/(fh)^k`. -/
def integerSumFurther {d e : ℕ} (f : R.A.grading d) (h : R.A.grading e) :
    R.integerLocalizedSum f →+*
      R.integerLocalizedSum ((SetLike.gMul R.A.grading).mul f h) :=
  (R.integerLocalizedDecomposition ((SetLike.gMul R.A.grading).mul f h)).comp
    ((R.coefficientFurther (f : R.A.ring) (h : R.A.ring)).comp
      (R.integerLocalizedAugmentation f))

/-- The integral chart map commutes with the ordinary standard-open transition. -/
theorem psiToInteger_further {d e : ℕ} (f : R.A.grading d) (h : R.A.grading e)
    (x : R.psiZeroLocalization f) :
    R.integerSumFurther f h (R.psiToInteger f x) =
      R.psiToInteger ((SetLike.gMul R.A.grading).mul f h) (R.psiChartFurther f h x) := by
  let fh := (SetLike.gMul R.A.grading).mul f h
  let q : R.psiLocalization f →+* R.psiLocalization fh :=
    Localization.awayLift (algebraMap R.B.ring (R.psiLocalization fh)) (R.ψ f)
      (isUnit_of_dvd_unit
        (map_dvd (algebraMap R.B.ring (R.psiLocalization fh))
          (show R.ψ f ∣ R.ψ fh from ⟨R.ψ h, R.ψ.map_mul (f : R.A.ring) h⟩))
        (IsLocalization.Away.algebraMap_isUnit (R.ψ fh)))
  have hsquare : (R.localizedForgetTail fh).comp q =
      (R.coefficientFurther (f : R.A.ring) (h : R.A.ring)).comp
        (R.localizedForgetTail f) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (R.ψ f))
    apply RingHom.ext
    intro b
    simp [q, Localization.awayLift, localizedForgetTail, coefficientFurther]
    rfl
  have hv : (R.psiChartFurther f h x).val = q x.val :=
    HomogeneousLocalization.val_awayMap _ _ _ _
  change R.integerLocalizedDecomposition fh
      (R.coefficientFurther (f : R.A.ring) (h : R.A.ring)
        (R.integerLocalizedAugmentation f
          (R.integerLocalizedDecomposition f (R.localizedForgetTail f x.val)))) =
    R.integerLocalizedDecomposition fh
      (R.localizedForgetTail fh (R.psiChartFurther f h x).val)
  rw [R.integerLocalizedAugmentation_decomposition, hv]
  exact congrArg (R.integerLocalizedDecomposition fh)
    (RingHom.congr_fun hsquare x.val).symm

/-- The first comparison commutes with further localization, after the faithful
inclusion of its nonnegative direct sum in the integral sum. -/
theorem psiToNonnegative_further {d e : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (h : R.A.grading e) (x : R.psiZeroLocalization f) :
    R.nonnegativeToIntegerLocalized ((SetLike.gMul R.A.grading).mul f h)
        (R.psiToNonnegative (by omega) ((SetLike.gMul R.A.grading).mul f h)
          (R.psiChartFurther f h x)) =
      R.integerSumFurther f h
        (R.nonnegativeToIntegerLocalized f (R.psiToNonnegative hd f x)) := by
  rw [R.psiToNonnegative_inclusion, R.psiToNonnegative_inclusion, R.psiToInteger_further]

/-- The chart coefficient map commutes with the standard-open transition. -/
@[simp] theorem psiChartFurther_sigmaChart {d e : ℕ}
    (f : R.A.grading d) (h : R.A.grading e) (a : R.A.ring) :
    R.psiChartFurther f h (R.sigmaChart f a) =
      R.sigmaChart ((SetLike.gMul R.A.grading).mul f h) a := by
  exact HomogeneousLocalization.awayMap_fromZeroRingHom _ _ _ _

/-- The transition between the charts with `σ(f)` inverted. -/
def psiSigmaFurther {d e : ℕ} (f : R.A.grading d) (h : R.A.grading e) :
    R.psiSigmaLocalization f →+*
      R.psiSigmaLocalization ((SetLike.gMul R.A.grading).mul f h) :=
  IsLocalization.Away.lift (R.sigmaChart f f)
    (show IsUnit
      (((algebraMap
        (R.psiZeroLocalization ((SetLike.gMul R.A.grading).mul f h))
        (R.psiSigmaLocalization ((SetLike.gMul R.A.grading).mul f h))).comp
          (R.psiChartFurther f h)) (R.sigmaChart f f)) by
      rw [RingHom.comp_apply, R.psiChartFurther_sigmaChart]
      apply isUnit_of_dvd_unit
        (map_dvd (algebraMap
          (R.psiZeroLocalization ((SetLike.gMul R.A.grading).mul f h))
          (R.psiSigmaLocalization ((SetLike.gMul R.A.grading).mul f h)))
          (map_dvd (R.sigmaChart ((SetLike.gMul R.A.grading).mul f h))
            (show (f : R.A.ring) ∣ f * h from ⟨h, rfl⟩)))
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- The third comparison commutes with further localization. -/
theorem psiSigmaToInteger_further {d e : ℕ}
    (f : R.A.grading d) (h : R.A.grading e) :
    (R.integerSumFurther f h).comp (R.psiSigmaToInteger f) =
      (R.psiSigmaToInteger ((SetLike.gMul R.A.grading).mul f h)).comp
        (R.psiSigmaFurther f h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (R.sigmaChart f f))
  apply RingHom.ext
  intro x
  change R.integerSumFurther f h
      (R.psiSigmaToInteger f (algebraMap _ (R.psiSigmaLocalization f) x)) =
    R.psiSigmaToInteger ((SetLike.gMul R.A.grading).mul f h)
      (R.psiSigmaFurther f h (algebraMap _ (R.psiSigmaLocalization f) x))
  rw [R.psiSigmaToInteger_algebraMap]
  simp only [psiSigmaFurther, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  rw [R.psiSigmaToInteger_algebraMap, R.psiToInteger_further]

end AlgebraicGeometry.ProjSpec.RawInput
