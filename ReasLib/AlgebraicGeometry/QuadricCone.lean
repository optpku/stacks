module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Weil
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# The affine quadratic cone `Spec (k[X₀, X₁, X₂] / (X₀ * X₁ - X₂ ^ 2))`

This module packages the standard affine quadratic cone over a field, together
with the ruling `V(X₀, X₂)` as a prime divisor and the associated Weil divisor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.QuadricCone

/-- The quadratic cone polynomial `X 0 * X 1 - X 2 ^ 2` in three variables. -/
def quadricPoly (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  X 0 * X 1 - X 2 ^ 2

/-- The defining polynomial is `X 0 * X 1 - X 2 ^ 2`. -/
theorem quadricPoly_def (k : Type u) [CommRing k] :
    quadricPoly k = X 0 * X 1 - X 2 ^ 2 :=
  rfl

/-- The coordinate ring `k[X₀, X₁, X₂] / (X₀ * X₁ - X₂ ^ 2)` of the quadratic cone. -/
abbrev coordinateRing (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {quadricPoly k}

/-- The defining equation vanishes in the coordinate ring. -/
theorem coordinateRing_mk_quadricPoly_eq_zero (k : Type u) [CommRing k] :
    Ideal.Quotient.mk (Ideal.span {quadricPoly k}) (quadricPoly k) = 0 :=
  Ideal.Quotient.mk_singleton_self (quadricPoly k)

/-- The class of the `i`-th coordinate in the coordinate ring of the quadratic cone. -/
def coord (k : Type u) [CommRing k] (i : Fin 3) : coordinateRing k :=
  Ideal.Quotient.mk (Ideal.span {quadricPoly k}) (X i)

/-- `coord k i` is the class of `X i`. -/
theorem coord_eq_mk (k : Type u) [CommRing k] (i : Fin 3) :
    coord k i = Ideal.Quotient.mk (Ideal.span {quadricPoly k}) (X i) :=
  rfl

/-- The affine quadratic cone `Spec (k[X₀, X₁, X₂] / (X₀ * X₁ - X₂ ^ 2))`. -/
abbrev scheme (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (CommRingCat.of (coordinateRing k))

/-- The quadratic cone as a scheme over `Spec k`. -/
abbrev overField (k : Type u) [Field k] : SchemeOverField k :=
  OverSpec.affine (CommRingCat.ofHom (algebraMap k (coordinateRing k)))

/-- The underlying scheme of `overField k` is `scheme k`. -/
theorem overField_left_eq_scheme (k : Type u) [Field k] :
    (overField k).left = scheme k :=
  rfl

/-- The cone equation is primitive and linear in `X₁`, with relatively prime
coefficient `X₀` and constant term `-X₂²`. -/
theorem quadricPoly_irreducible (k : Type u) [CommRing k] [IsDomain k] :
    Irreducible (quadricPoly k) := by
  classical
  have hcoprime : IsRelPrime (X 0 : MvPolynomial (Fin 3) k) (-(X 2) ^ 2) :=
    (X_prime (R := k) (i := (0 : Fin 3))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by
        intro h
        have hx : (X 0 : MvPolynomial (Fin 3) k) ∣ X 2 :=
          (X_prime (R := k) (i := (0 : Fin 3))).dvd_of_dvd_pow (dvd_neg.mp h)
        simpa [X_dvd_X] using hx)
  simpa only [quadricPoly, sub_eq_add_neg] using
    irreducible_mul_X_add (X 0 : MvPolynomial (Fin 3) k) (-(X 2) ^ 2) 1
      (X_ne_zero 0) (by simp) (by
        rw [vars_neg]
        exact fun h ↦ (by simp : (1 : Fin 3) ∉ (X 2 : MvPolynomial (Fin 3) k).vars)
          (vars_pow _ _ h)) hcoprime

/-- The underlying scheme of the quadratic cone is integral. -/
instance instIsIntegral_scheme (k : Type u) [Field k] : IsIntegral (scheme k) :=
  by
    letI : (Ideal.span {quadricPoly k}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime (quadricPoly_irreducible k).prime
    change IsIntegral (Spec (CommRingCat.of (coordinateRing k)))
    infer_instance

/-- The quadratic cone is a variety over `k`. -/
instance instVariety_overField (k : Type u) [Field k] : Variety (overField k) :=
  by
    letI : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k)))) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    refine { toIsIntegral := ?_, toIsSeparated := ?_, toFiniteType := ?_ }
    · change IsIntegral (Spec (CommRingCat.of (coordinateRing k)))
      infer_instance
    · change IsSeparated
        (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))))
      infer_instance
    · change Scheme.Hom.FiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))))
      infer_instance

/-- The underlying scheme of the quadratic cone is Noetherian. -/
instance instIsNoetherian_scheme (k : Type u) [Field k] : IsNoetherian (scheme k) :=
  by
    change IsNoetherian (Spec (CommRingCat.of (coordinateRing k)))
    infer_instance

/-- The ruling ideal generated by the images of `X 0` and `X 2`. -/
def rulingIdeal (k : Type u) [CommRing k] : Ideal (coordinateRing k) :=
  Ideal.span {coord k 0, coord k 2}

/-- The ruling ideal is the span of the images of `X 0` and `X 2`. -/
theorem rulingIdeal_span (k : Type u) [CommRing k] :
    rulingIdeal k = Ideal.span {coord k 0, coord k 2} :=
  rfl

/-- Setting `X₀ = X₂ = 0` identifies the ruling ideal as the kernel of evaluation
in the remaining coordinate `X₁`. -/
theorem rulingIdeal_isPrime (k : Type u) [CommRing k] [IsDomain k] :
    (rulingIdeal k).IsPrime := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {quadricPoly k})
  let e₀ := MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k)
    (fun i : Fin 3 ↦ if i = 1 then Polynomial.X else 0)
  have hrel : ∀ p ∈ Ideal.span {quadricPoly k}, e₀ p = 0 := by
    change Ideal.span {quadricPoly k} ≤ RingHom.ker e₀
    apply Ideal.span_le.mpr
    rintro p (rfl : p = quadricPoly k)
    simp [e₀, quadricPoly, RingHom.mem_ker]
  let e : coordinateRing k →+* Polynomial k := Ideal.Quotient.lift _ e₀ hrel
  let s := Polynomial.eval₂RingHom (q.comp MvPolynomial.C) (coord k 1)
  have heC (a : k) : e (q (MvPolynomial.C a)) = Polynomial.C a := by
    simp [e, q, e₀]
  have heX (i : Fin 3) : e (q (X i)) = if i = 1 then Polynomial.X else 0 := by
    simp [e, q, e₀]
  have hsC (a : k) : s (Polynomial.C a) = q (MvPolynomial.C a) := by
    simp [s]
  have hsX : s Polynomial.X = coord k 1 := by simp [s]
  have hX₀ : coord k 0 ∈ rulingIdeal k := Ideal.subset_span (by simp)
  have hX₂ : coord k 2 ∈ rulingIdeal k := Ideal.subset_span (by simp)
  have hker : RingHom.ker e = rulingIdeal k := by
    apply le_antisymm
    · intro a ha
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hpoly (p : MvPolynomial (Fin 3) k) :
          q p - s (e (q p)) ∈ rulingIdeal k := by
        induction p using MvPolynomial.induction_on with
        | C a =>
          simpa only [heC, hsC, sub_self] using (rulingIdeal k).zero_mem
        | add p r hp hr =>
          simpa only [map_add, add_sub_add_comm] using (rulingIdeal k).add_mem hp hr
        | mul_X p i hp =>
          fin_cases i
          · simpa [map_mul, heX, coord, q] using
              (rulingIdeal k).mul_mem_left (q p) hX₀
          · simpa [map_mul, heX, hsX, sub_mul, coord, q] using
              (rulingIdeal k).mul_mem_right (coord k 1) hp
          · simpa [map_mul, heX, coord, q] using
              (rulingIdeal k).mul_mem_left (q p) hX₂
      have ha₀ : e (q p) = 0 := ha
      simpa only [ha₀, map_zero, sub_zero] using hpoly p
    · apply Ideal.span_le.mpr
      rintro a (rfl | rfl)
      · change e (q (X 0)) = 0
        simp [heX]
      · change e (q (X 2)) = 0
        simp [heX]
  rw [← hker]
  exact RingHom.ker_isPrime e

/-- The ideal sheaf on the quadratic cone cut out by the ruling ideal. -/
def rulingIdealSheaf (k : Type u) [CommRing k] : (scheme k).IdealSheafData :=
  idealSheafDataOfIdealOnSpec (rulingIdeal k)

/-- The ruling closed subscheme is integral. -/
theorem rulingIdealSheaf_isIntegral (k : Type u) [Field k] :
    IsIntegral (rulingIdealSheaf k).subscheme := by
  let I := rulingIdealSheaf k
  let U : (scheme k).affineOpens := ⟨⊤, isAffineOpen_top (scheme k)⟩
  letI : (rulingIdeal k).IsPrime := rulingIdeal_isPrime k
  have hprime : (I.ideal U).IsPrime := by
    simpa [I, U, rulingIdealSheaf, idealSheafDataOfIdealOnSpec] using
      (inferInstance :
        ((rulingIdeal k).comap
          (CommRingCat.Hom.hom (ΓSpecIso (CommRingCat.of (coordinateRing k))).hom)).IsPrime)
  letI := hprime
  letI : IsIso (I.subschemeCover.f U) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp [U])
  letI : IsIntegral (Spec (I.subschemeCover.X U)) := by
    change IsIntegral (Spec (CommRingCat.of (Γ(scheme k, U) ⧸ I.ideal U)))
    infer_instance
  exact IsIntegral.of_isIso (I.subschemeCover.f U)

/-- The support of the ruling is irreducible. -/
theorem rulingIdealSheaf_isIrreducible (k : Type u) [Field k] :
    IsIrreducible ((rulingIdealSheaf k).support : Set (scheme k)) := by
  letI := rulingIdealSheaf_isIntegral k
  rw [← (rulingIdealSheaf k).range_subschemeι]
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ _).image (rulingIdealSheaf k).subschemeι
      (rulingIdealSheaf k).subschemeι.continuous.continuousOn

/-- The ruling is the unique minimal prime over the principal ideal `(X₀)`,
and its height is one by Krull's principal ideal theorem. -/
theorem rulingIdeal_height (k : Type u) [Field k] : (rulingIdeal k).height = 1 := by
  classical
  letI := rulingIdeal_isPrime k
  have hxy : coord k 0 * coord k 1 = coord k 2 ^ 2 := by
    apply sub_eq_zero.mp
    change (Ideal.Quotient.mk (Ideal.span {quadricPoly k})) (quadricPoly k) = 0
    exact Ideal.Quotient.mk_singleton_self _
  have hX₀ : coord k 0 ∈ rulingIdeal k := Ideal.subset_span (by simp)
  have hmin : rulingIdeal k ∈ (Ideal.span {coord k 0}).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr ?_⟩, ?_⟩
    · rintro a (rfl : a = coord k 0)
      exact hX₀
    · intro J hJ _
      apply Ideal.span_le.mpr
      rintro a (rfl | rfl)
      · exact hJ.2 (Ideal.subset_span (by simp))
      · apply hJ.1.mem_of_pow_mem 2
        rw [← hxy]
        exact J.mul_mem_right _ (hJ.2 (Ideal.subset_span (by simp)))
  have hxne : coord k 0 ≠ 0 := by
    let e₀ := MvPolynomial.eval₂Hom (RingHom.id k)
      (fun i : Fin 3 ↦ if i = 0 then (1 : k) else 0)
    have hrel : ∀ p ∈ Ideal.span {quadricPoly k}, e₀ p = 0 := by
      change Ideal.span {quadricPoly k} ≤ RingHom.ker e₀
      apply Ideal.span_le.mpr
      rintro p (rfl : p = quadricPoly k)
      simp [e₀, quadricPoly, RingHom.mem_ker]
    let e : coordinateRing k →+* k := Ideal.Quotient.lift _ e₀ hrel
    intro h
    have he := congrArg e h
    simpa [e, e₀, coord] using he
  letI : IsDomain (coordinateRing k) :=
    (affine_isIntegral_iff (CommRingCat.of (coordinateRing k))).mp inferInstance
  apply le_antisymm
  · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  · rw [Order.one_le_iff_ne_zero]
    intro h
    have hbot : rulingIdeal k = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp h
    apply hxne
    simpa only [hbot, Ideal.mem_bot] using hX₀

/-- The ruling is an irreducible closed subset of codimension one. -/
theorem rulingIdealSheaf_coheight_eq_one (k : Type u) [Field k] :
    Order.coheight
      (⟨((rulingIdealSheaf k).support : Set (scheme k)), rulingIdealSheaf_isIrreducible k,
          (rulingIdealSheaf k).support.isClosed⟩ :
        TopologicalSpace.IrreducibleCloseds (scheme k)) = 1 :=
  by
    letI := rulingIdeal_isPrime k
    have hsupport : ((rulingIdealSheaf k).support : Set (scheme k)) =
        PrimeSpectrum.zeroLocus (rulingIdeal k) := by
      change (Spec (CommRingCat.of (coordinateRing k))).zeroLocus (U := ⊤)
        (↑((rulingIdeal k).comap
          (ΓSpecIso (CommRingCat.of (coordinateRing k))).hom.hom) : Set _) = _
      rw [Spec_zeroLocus]
      congr 1
      ext a
      change (ΓSpecIso (CommRingCat.of (coordinateRing k))).hom
        ((ΓSpecIso (CommRingCat.of (coordinateRing k))).inv a) ∈ rulingIdeal k ↔ _
      simp
    let p : PrimeSpectrum (coordinateRing k) := ⟨rulingIdeal k, inferInstance⟩
    have hp := Order.height_orderIso
      (PrimeSpectrum.pointsEquivIrreducibleCloseds (coordinateRing k)) p
    have heq : (PrimeSpectrum.pointsEquivIrreducibleCloseds (coordinateRing k)) p =
        (⟨((rulingIdealSheaf k).support : Set (scheme k)), rulingIdealSheaf_isIrreducible k,
            (rulingIdealSheaf k).support.isClosed⟩ :
          TopologicalSpace.IrreducibleCloseds (scheme k)) := by
      apply TopologicalSpace.IrreducibleCloseds.ext
      change closure ({p} : Set (PrimeSpectrum (coordinateRing k))) = _
      exact (PrimeSpectrum.closure_singleton p).trans hsupport.symm
    rw [heq] at hp
    exact hp.trans ((PrimeSpectrum.height_eq_orderHeight p).symm.trans (rulingIdeal_height k))

/-- The ruling `V(X₀, X₂)` as a prime divisor on the quadratic cone. -/
def rulingPrimeDivisor (k : Type u) [Field k] : PrimeDivisor (scheme k) :=
  PrimeDivisor.ofIdeal (scheme k) (rulingIdealSheaf k) (rulingIdealSheaf_isIntegral k)
    (rulingIdealSheaf_isIrreducible k) (rulingIdealSheaf_coheight_eq_one k)

/-- The ideal sheaf of the ruling prime divisor is the ruling ideal sheaf. -/
theorem rulingPrimeDivisor_ideal (k : Type u) [Field k] :
    (rulingPrimeDivisor k).ideal = rulingIdealSheaf k :=
  rfl

open Classical in
/-- The coefficient function of the ruling Weil divisor: `1` on the ruling and `0` elsewhere. -/
def rulingWeilDivisor_coeff (k : Type u) [Field k] : PrimeDivisor (scheme k) → ℤ :=
  fun Z ↦ if Z.ideal = rulingIdealSheaf k then 1 else 0

/-- The nonzero coefficients of the ruling Weil divisor form a locally finite family. -/
theorem locallyFinite_rulingWeilDivisor_coeff (k : Type u) [Field k] :
    LocallyFinite fun Z : PrimeDivisor (scheme k) ↦
      if rulingWeilDivisor_coeff k Z = 0 then (∅ : Set (scheme k))
      else (Z.support : Set (scheme k)) :=
  by
    classical
    have hideal : ∀ Z : PrimeDivisor (scheme k),
        Z.ideal = rulingIdealSheaf k ↔ Z = rulingPrimeDivisor k := by
      intro Z
      constructor
      · intro h
        apply Subtype.ext
        apply Subtype.ext
        exact h.trans (rulingPrimeDivisor_ideal k).symm
      · rintro rfl
        exact rulingPrimeDivisor_ideal k
    simpa [rulingWeilDivisor_coeff, hideal] using
      (WeilDivisor.locallyFinite_singleCoeff (rulingPrimeDivisor k))

/-- The Weil divisor `[V(X₀, X₂)]` on the quadratic cone. -/
def rulingWeilDivisor (k : Type u) [Field k] : WeilDivisor (scheme k) :=
  WeilDivisor.ofCoeff (scheme k) (rulingWeilDivisor_coeff k)
    (locallyFinite_rulingWeilDivisor_coeff k)

/-- The ruling prime divisor has coefficient `1` in the ruling Weil divisor. -/
theorem rulingWeilDivisor_coeff_ruling (k : Type u) [Field k] :
    (rulingWeilDivisor k).coeff (rulingPrimeDivisor k) = 1 :=
  by
    classical
    change (if (rulingPrimeDivisor k).ideal = rulingIdealSheaf k then 1 else 0) = 1
    by_cases h : (rulingPrimeDivisor k).ideal = rulingIdealSheaf k
    · rw [if_pos h]
    · exact False.elim (h (rulingPrimeDivisor_ideal k))

/-- Every prime divisor other than the ruling has coefficient `0`. -/
theorem rulingWeilDivisor_coeff_eq_zero_of_ne (k : Type u) [Field k]
    {Z : PrimeDivisor (scheme k)} (hZ : Z ≠ rulingPrimeDivisor k) :
    (rulingWeilDivisor k).coeff Z = 0 :=
  by
    classical
    change (if Z.ideal = rulingIdealSheaf k then 1 else 0) = 0
    by_cases h : Z.ideal = rulingIdealSheaf k
    · apply False.elim
      apply hZ
      apply Subtype.ext
      apply Subtype.ext
      exact h.trans (rulingPrimeDivisor_ideal k).symm
    · rw [if_neg h]

/-- Over any field, the ruling Weil divisor on the affine quadratic cone
`Spec (k[X₀, X₁, X₂] / (X₀ * X₁ - X₂ ^ 2))` is not associated to any Cartier divisor. -/
@[stacks 02F8]
theorem ruling_not_mem_range_weilDivisor_ofCartier
    (k : Type u) [Field k]
    [HasSheafify (Opens.grothendieckTopology (scheme k).toTopCat) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (scheme k).toTopCat).HasSheafCompose
      (forget CommRingCat.{u})] :
    rulingWeilDivisor k ∉ Set.range
      (weilDivisor_ofCartier : CartierDivisor (scheme k) → WeilDivisor (scheme k)) :=
  sorry

end AlgebraicGeometry.QuadricCone
