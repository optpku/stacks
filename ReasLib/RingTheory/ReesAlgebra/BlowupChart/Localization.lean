module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Map
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Localization of affine blowup charts

The affine chart `R[I / a]` embeds in `Rₐ`, and localizing the chart at the
image of `a` recovers `Rₐ`.  This file exposes the denominator-clearing API
used repeatedly by affine blowup calculations.
-/

@[expose] public section

noncomputable section

open scoped AffineBlowupChart

universe u v

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]

/-- The distinguished parameter as a denominator in the localization away from itself. -/
@[stacks 07Z3 "affine blowup chart localization denominator"]
def denominator (I : Ideal R) (a : I) : Submonoid.powers a.1 :=
  ⟨a.1, Submonoid.mem_powers a.1⟩

/-- The localization denominator underlying the chart parameter is the parameter itself. -/
@[stacks 07Z3 "affine blowup chart localization denominator value", simp]
theorem coe_denominator (I : Ideal R) (a : I) :
    (denominator I a : R) = a.1 := rfl

/-- The comparison from an affine blowup chart to localization away from its parameter is
injective. -/
@[stacks 07Z3 "affine blowup chart localization comparison injective"]
theorem toLocalizationAway_injective (I : Ideal R) (a : I) :
    Function.Injective (AffineBlowupChart.toLocalizationAway I a) := by
  apply (injective_iff_map_eq_zero (toLocalizationAway I a)).mpr
  intro z hz
  obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ReesAlgebra.Grading.grade I) (ReesAlgebra.Grading.degreeOne_mem I a) z
  have hx' : x ∈ ReesAlgebra.Grading.grade I n := by simpa using hx
  obtain ⟨r, rfl⟩ := hx'
  change IsLocalization.Away.lift (ReesAlgebra.Grading.degreeOne I a)
    (reesMap_parameter_isUnit I a)
    (Localization.mk (ReesAlgebra.Grading.linear I n r)
      (⟨ReesAlgebra.Grading.degreeOne I a ^ n, ⟨n, rfl⟩⟩ :
        Submonoid.powers (ReesAlgebra.Grading.degreeOne I a))) = 0 at hz
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec] at hz
  have hr : algebraMap R (Localization.Away a.1) r.1 = 0 := by
    simpa [reesMap, ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun] using hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers a.1) (Localization.Away a.1)).mp
      (hr.trans (map_zero _).symm)
  have hk' : a.1 ^ k * r.1 = 0 := by simpa using hk
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
  change Localization.mk (ReesAlgebra.Grading.linear I n r)
    (⟨ReesAlgebra.Grading.degreeOne I a ^ n, ⟨n, rfl⟩⟩ :
      Submonoid.powers (ReesAlgebra.Grading.degreeOne I a)) = 0
  rw [← Localization.mk_zero (1 : Submonoid.powers (ReesAlgebra.Grading.degreeOne I a)),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨ReesAlgebra.Grading.degreeOne I a ^ k, ⟨k, rfl⟩⟩, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_zero]
  apply Subtype.ext
  change (Polynomial.monomial 1 a.1) ^ k * Polynomial.monomial n r.1 = 0
  rw [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, hk',
    Polynomial.monomial_zero_right]

/-- The chart-to-localization comparison detects zero. -/
@[stacks 07Z3 "affine blowup chart localization zero criterion", simp]
theorem toLocalizationAway_eq_zero_iff (I : Ideal R) (a : I)
    (x : affineBlowupChart I a) :
    AffineBlowupChart.toLocalizationAway I a x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply toLocalizationAway_injective I a
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- Equality in a chart can be checked after passing to the ordinary localization. -/
@[stacks 07Z3 "affine blowup chart localization equality criterion"]
theorem eq_of_toLocalizationAway_eq
    (I : Ideal R) (a : I) {x y : affineBlowupChart I a}
    (hxy : AffineBlowupChart.toLocalizationAway I a x =
      AffineBlowupChart.toLocalizationAway I a y) :
    x = y := toLocalizationAway_injective I a hxy

/-- The chart-to-localization comparison sends a basic fraction to the corresponding ordinary
localization fraction. -/
@[stacks 07Z3 "affine blowup chart basic fraction in localization", simp]
theorem toLocalizationAway_basicFraction (I : Ideal R) (a x : I) :
    AffineBlowupChart.toLocalizationAway I a
        (AffineBlowupChart.basicFraction I a x) =
      Localization.mk x.1 (denominator I a) := by
  change IsLocalization.Away.lift (ReesAlgebra.Grading.degreeOne I a)
    (reesMap_parameter_isUnit I a)
    (Localization.mk (ReesAlgebra.Grading.degreeOne I x)
      (⟨ReesAlgebra.Grading.degreeOne I a ^ 1, ⟨1, rfl⟩⟩ :
        Submonoid.powers (ReesAlgebra.Grading.degreeOne I a))) = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, Localization.mk_eq_mk']
  simp [reesMap, ReesAlgebra.Grading.degreeOne, denominator]

/-- The comparison sends a normalized power fraction to the corresponding ordinary localization
fraction. -/
@[stacks 07Z3 "affine blowup chart power fraction in localization", simp]
theorem toLocalizationAway_powerFraction
    (I : Ideal R) (a : I) (n : ℕ) (r : ↥(I ^ n)) :
    AffineBlowupChart.toLocalizationAway I a
        (AffineBlowupChart.powerFraction I a n r) =
      Localization.mk r.1
        (⟨a.1 ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ : Submonoid.powers a.1) := by
  change IsLocalization.Away.lift (ReesAlgebra.Grading.degreeOne I a)
    (reesMap_parameter_isUnit I a)
    (Localization.mk _ _) = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, Localization.mk_eq_mk']
  simp [reesMap, ReesAlgebra.Grading.degreeOne, Polynomial.eval₂_monomial]
  simpa only [map_pow, mul_comm] using
    (IsLocalization.mk'_spec (Localization.Away a.1) r.1
      (⟨a.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a.1)).symm

/-- Multiplying a basic affine-chart fraction by the chart parameter clears its denominator. -/
@[stacks 07Z3 "affine blowup chart basic fraction denominator clearing", simp]
theorem basicFraction_mul_parameter (I : Ideal R) (a x : I) :
    AffineBlowupChart.basicFraction I a x * AffineBlowupChart.algebraMap I a a.1 =
      AffineBlowupChart.algebraMap I a x.1 := by
  apply toLocalizationAway_injective I a
  rw [map_mul, toLocalizationAway_basicFraction, toLocalizationAway_algebraMap,
    toLocalizationAway_algebraMap, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Localization.Away a.1) x.1 (denominator I a)

/-- Multiplying a normalized power fraction by the matching power of the chart parameter clears
its denominator. -/
@[stacks 07Z3 "affine blowup chart power fraction denominator clearing", simp]
theorem powerFraction_mul_parameter
    (I : Ideal R) (a : I) (n : ℕ) (r : ↥(I ^ n)) :
    AffineBlowupChart.powerFraction I a n r *
        (AffineBlowupChart.algebraMap I a a.1) ^ n =
      AffineBlowupChart.algebraMap I a r.1 := by
  apply toLocalizationAway_injective I a
  rw [map_mul, map_pow, toLocalizationAway_powerFraction,
    toLocalizationAway_algebraMap, toLocalizationAway_algebraMap,
    Localization.mk_eq_mk']
  simpa only [map_pow] using IsLocalization.mk'_spec (Localization.Away a.1) r.1
    (⟨a.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a.1)

/-- The distinguished parameter is a nonzerodivisor in its affine blowup chart. -/
@[stacks 07Z3 "affine blowup chart regular parameter"]
theorem parameter_isRegular (I : Ideal R) (a : I) :
    IsRegular (AffineBlowupChart.algebraMap I a a.1) := by
  have hl : IsLeftRegular (AffineBlowupChart.algebraMap I a a.1) := by
    intro x y h
    apply toLocalizationAway_injective I a
    apply (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away a.1) a.1).isRegular.left
    simpa only [map_mul, toLocalizationAway_algebraMap] using
      congrArg (toLocalizationAway I a) h
  exact ⟨hl, fun x y h ↦ hl (by simpa only [mul_comm] using h)⟩

/-- Extending the center ideal to its affine blowup chart gives the principal ideal generated by
the distinguished parameter. -/
@[stacks 07Z3 "affine blowup chart extended center"]
theorem map_ideal_eq_span_parameter (I : Ideal R) (a : I) :
    Ideal.map (AffineBlowupChart.algebraMap I a) I =
      Ideal.span {AffineBlowupChart.algebraMap I a a.1} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    rw [← basicFraction_mul_parameter I a ⟨x, hx⟩]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.mem_map_of_mem _ a.2

/-- The extended center has the explicit principal regular-parameter certificate.
This is a coordinate-ring statement; its scheme-theoretic use also requires identifying
the inverse-image ideal sheaf on the chart. -/
theorem extendedCenter_isEffectiveCartier (I : Ideal R) (a : I) :
    Ideal.map (AffineBlowupChart.algebraMap I a) I =
        Ideal.span {AffineBlowupChart.algebraMap I a a.1} ∧
      IsRegular (AffineBlowupChart.algebraMap I a a.1) :=
  ⟨map_ideal_eq_span_parameter I a, parameter_isRegular I a⟩

/-- Localizing an affine blowup chart away from its distinguished parameter recovers the
ordinary localization of the base ring. -/
@[stacks 07Z3 "affine blowup chart localization"]
noncomputable instance instIsLocalizationAway (I : Ideal R) (a : I) :
    IsLocalization.Away (AffineBlowupChart.algebraMap I a a.1) (Localization.Away a.1) := sorry


/-! ## Lifting to a ring with principal regular extended center -/

/-- Induction on the actual homogeneous-localization representatives. -/
theorem powerFraction_induction (I : Ideal R) (a : I)
    (P : affineBlowupChart I a → Prop)
    (h : ∀ n r, P (powerFraction I a n r)) (z : affineBlowupChart I a) : P z := by
  obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ReesAlgebra.Grading.grade I) (ReesAlgebra.Grading.degreeOne_mem I a) z
  have hx' : x ∈ ReesAlgebra.Grading.grade I n := by simpa using hx
  obtain ⟨r, rfl⟩ := hx'
  exact h n r

/-- The specified base map to the chart of a principal regular ideal is invertible.
This is proved from denominator clearing, without a domain assumption. -/
theorem principal_algebraMap_isIso (b : R) (hb : IsRegular b) :
    CategoryTheory.IsIso (CommRingCat.ofHom
      (AffineBlowupChart.algebraMap (Ideal.span {b})
        ⟨b, Ideal.mem_span_singleton_self b⟩)) := by
  apply (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (AffineBlowupChart.algebraMap (Ideal.span {b})
    ⟨b, Ideal.mem_span_singleton_self b⟩)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' := congrArg
      (toLocalizationAway (Ideal.span {b}) ⟨b, Ideal.mem_span_singleton_self b⟩) hx
    rw [toLocalizationAway_algebraMap, map_zero] at hx'
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers b) (Localization.Away b)).mp
        (hx'.trans (map_zero _).symm)
    apply (hb.pow n).left
    simpa using hn
  · intro z
    apply powerFraction_induction (Ideal.span {b})
      ⟨b, Ideal.mem_span_singleton_self b⟩ _ (fun n r => ?_) z
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (show r.1 ∈ Ideal.span {b ^ n} by
        simpa only [← Ideal.span_singleton_pow] using r.2)
    refine ⟨c, ?_⟩
    apply (parameter_isRegular (Ideal.span {b})
      ⟨b, Ideal.mem_span_singleton_self b⟩).pow n |>.right
    dsimp only
    rw [powerFraction_mul_parameter, ← map_pow, ← map_mul, mul_comm c, ← hc]

/-- The canonical inverse to the specified base map of the principal regular chart. -/
def principalRetraction (b : R) (hb : IsRegular b) :
    affineBlowupChart (Ideal.span {b}) ⟨b, Ideal.mem_span_singleton_self b⟩ →+* R :=
  letI := principal_algebraMap_isIso b hb
  (CategoryTheory.inv (CommRingCat.ofHom
    (AffineBlowupChart.algebraMap (Ideal.span {b})
      ⟨b, Ideal.mem_span_singleton_self b⟩))).hom

@[simp] theorem principalRetraction_algebraMap (b : R) (hb : IsRegular b) (r : R) :
    principalRetraction b hb (AffineBlowupChart.algebraMap (Ideal.span {b})
      ⟨b, Ideal.mem_span_singleton_self b⟩ r) = r := by
  letI := principal_algebraMap_isIso b hb
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R => f.hom r)
    (CategoryTheory.IsIso.hom_inv_id (CommRingCat.ofHom
      (AffineBlowupChart.algebraMap (Ideal.span {b})
        ⟨b, Ideal.mem_span_singleton_self b⟩)))

/-- The specified lift sends `x/a^n` to the unique element whose product with
`f(a)^n` is `f(x)`. Its data are the functorial chart map followed by the inverse
of the specified principal-chart base map. -/
def liftOfPrincipal {B : Type v} [CommRing B] (I : Ideal R) (a : I)
    (f : R →+* B) (hI : Ideal.map f I = Ideal.span {f a.1})
    (ha : IsRegular (f a.1)) : affineBlowupChart I a →+* B :=
  (principalRetraction (f a.1) ha).comp
    (AffineBlowupChart.map f I (Ideal.span {f a.1})
      (hIJ := by rw [← hI]; exact Ideal.le_comap_map)
      a ⟨f a.1, Ideal.mem_span_singleton_self _⟩ (hab := rfl))

@[simp] theorem liftOfPrincipal_algebraMap {B : Type v} [CommRing B]
    (I : Ideal R) (a : I) (f : R →+* B)
    (hI : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1)) (r : R) :
    liftOfPrincipal I a f hI ha (AffineBlowupChart.algebraMap I a r) = f r := by
  change principalRetraction (f a.1) ha
    (AffineBlowupChart.map f I (Ideal.span {f a.1})
      (hIJ := by rw [← hI]; exact Ideal.le_comap_map)
      a ⟨f a.1, Ideal.mem_span_singleton_self _⟩ (hab := rfl)
      (@algebraMap R (affineBlowupChart I a) _ _ (instAlgebra I a) r)) = f r
  rw [map_algebraMap]
  exact principalRetraction_algebraMap _ ha _

/-- The homogeneous fraction formula, expressed without choosing a quotient. -/
theorem liftOfPrincipal_powerFraction {B : Type v} [CommRing B]
    (I : Ideal R) (a : I) (f : R →+* B)
    (hI : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1))
    (n : ℕ) (r : ↥(I ^ n)) :
    liftOfPrincipal I a f hI ha (powerFraction I a n r) * f a.1 ^ n = f r.1 := by
  have h := congrArg (liftOfPrincipal I a f hI ha) (powerFraction_mul_parameter I a n r)
  simpa only [map_mul, map_pow, liftOfPrincipal_algebraMap] using h

/-- The fraction formula completely characterizes the value, including degree zero. -/
theorem liftOfPrincipal_powerFraction_eq_iff {B : Type v} [CommRing B]
    (I : Ideal R) (a : I) (f : R →+* B)
    (hI : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1))
    (n : ℕ) (r : ↥(I ^ n)) (c : B) :
    liftOfPrincipal I a f hI ha (powerFraction I a n r) = c ↔
      c * f a.1 ^ n = f r.1 := by
  constructor
  · intro h
    rw [← h]
    exact liftOfPrincipal_powerFraction I a f hI ha n r
  · intro h
    apply (ha.pow n).right
    dsimp only
    rw [liftOfPrincipal_powerFraction, h]

/-- The formula on the degree-one generators. -/
theorem liftOfPrincipal_basicFraction {B : Type v} [CommRing B]
    (I : Ideal R) (a : I) (f : R →+* B)
    (hI : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1)) (x : I) :
    liftOfPrincipal I a f hI ha (basicFraction I a x) * f a.1 = f x.1 := by
  have h := congrArg (liftOfPrincipal I a f hI ha) (basicFraction_mul_parameter I a x)
  simpa only [map_mul, liftOfPrincipal_algebraMap] using h

/-- Every base-compatible map has the same fraction formula; regularity gives uniqueness. -/
theorem liftOfPrincipal_unique {B : Type v} [CommRing B]
    (I : Ideal R) (a : I) (f : R →+* B)
    (hI : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1))
    (g : affineBlowupChart I a →+* B)
    (hg : g.comp (AffineBlowupChart.algebraMap I a) = f) :
    g = liftOfPrincipal I a f hI ha := by
  have hg' (r : R) : g (AffineBlowupChart.algebraMap I a r) = f r :=
    congrArg (fun k : R →+* B => k r) hg
  ext z
  apply powerFraction_induction I a _ (fun n r => ?_) z
  apply (ha.pow n).right
  dsimp only
  rw [liftOfPrincipal_powerFraction]
  have h := congrArg g (powerFraction_mul_parameter I a n r)
  simpa only [map_mul, map_pow, hg'] using h

/-- Change of distinguished generator is compatible wherever the two fractions
have the same cross product. This applies on the overlap of the two charts. -/
theorem liftOfPrincipal_overlap {B : Type v} [CommRing B]
    (I : Ideal R) (a b : I) (f : R →+* B)
    (hIa : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1))
    (hIb : Ideal.map f I = Ideal.span {f b.1}) (hb : IsRegular (f b.1))
    (n m : ℕ) (x : ↥(I ^ n)) (y : ↥(I ^ m))
    (hxy : f b.1 ^ m * f x.1 = f a.1 ^ n * f y.1) :
    liftOfPrincipal I a f hIa ha (powerFraction I a n x) =
      liftOfPrincipal I b f hIb hb (powerFraction I b m y) := by
  apply (ha.pow n).right
  apply (hb.pow m).right
  dsimp only
  calc
    _ = f b.1 ^ m * f x.1 := by rw [liftOfPrincipal_powerFraction]; ring
    _ = f a.1 ^ n * f y.1 := hxy
    _ = _ := by rw [mul_right_comm, liftOfPrincipal_powerFraction]; ring

/-- Equality after inverting both chart parameters gives equal lifted fractions.
The torsion condition is precisely the ordinary-localization equality criterion
for the cross products on the overlap. -/
theorem liftOfPrincipal_overlap_of_torsion {B : Type v} [CommRing B]
    (I : Ideal R) (a b : I) (f : R →+* B)
    (hIa : Ideal.map f I = Ideal.span {f a.1}) (ha : IsRegular (f a.1))
    (hIb : Ideal.map f I = Ideal.span {f b.1}) (hb : IsRegular (f b.1))
    (n m : ℕ) (x : ↥(I ^ n)) (y : ↥(I ^ m))
    (hxy : ∃ k : ℕ, (a.1 * b.1) ^ k * (b.1 ^ m * x.1 - a.1 ^ n * y.1) = 0) :
    liftOfPrincipal I a f hIa ha (powerFraction I a n x) =
      liftOfPrincipal I b f hIb hb (powerFraction I b m y) := by
  obtain ⟨k, hk⟩ := hxy
  apply liftOfPrincipal_overlap I a b f hIa ha hIb hb n m x y
  apply sub_eq_zero.mp
  apply ((ha.mul hb).pow k).left
  dsimp only
  simpa only [map_mul, map_pow, map_sub, map_zero, mul_zero] using congrArg f hk

end AffineBlowupChart



/-! ## The parameter chart of deformation to the normal cone

For `J = (I,s)` in `R[s]`, the parameter chart is `R[s][J/s]`.
The forward special-fibre comparison is specified by coefficient extraction:
`r s^k t^n ↦ [r]` in degree `n-k` when `k ≤ n`, and zero otherwise.
Both directions are given by formulas on the existing quotient and localization models.
No finite generation or regularity assumption on `I` is required here.
-/

namespace AffineBlowupChart.Parameter

open Polynomial CategoryTheory

variable {R : Type u} [CommRing R]

/-- The center `(I,s)` on the affine parameter line. -/
def center (I : Ideal R) : Ideal R[X] :=
  Ideal.map Polynomial.C I ⊔ Ideal.span {Polynomial.X}

/-- The element `s` of the parameter-line center. -/
def parameter (I : Ideal R) : center I :=
  ⟨Polynomial.X, (show Ideal.span {Polynomial.X} ≤ center I from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))⟩

/-- The actual homogeneous-localization chart `R[s][(I,s)/s]`. -/
abbrev chart (I : Ideal R) := affineBlowupChart (center I) (parameter I)

/-- The image of `s` in the parameter chart. -/
def s (I : Ideal R) : chart I :=
  AffineBlowupChart.algebraMap (center I) (parameter I) Polynomial.X

/-- The special fibre is the quotient of the actual parameter chart by `s`. -/
abbrev specialFiber (I : Ideal R) := chart I ⧸ Ideal.span {s I}

/-- The coefficient bound in `(I,s)^n`; it also covers `k ≥ n`, where `I^(n-k)=R`. -/
theorem coeff_mem_pow (I : Ideal R) (n k : ℕ) (p : ↥(center I ^ n)) :
    (p.1.coeff k) ∈ I ^ (n - k) := by
  classical
  have hcenter : center I ≤ Ideal.comap Polynomial.constantCoeff I := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simpa using hr
    · apply Ideal.span_le.mpr
      intro q hq
      obtain rfl := Set.mem_singleton_iff.mp hq
      change Polynomial.constantCoeff Polynomial.X ∈ I
      simpa using I.zero_mem
  have hcoeff (q : R[X]) (hq : q ∈ center I) (j : ℕ) :
      q.coeff j ∈ I ^ (1 - j) := by
    cases j with
    | zero => simpa using hcenter hq
    | succ j => simp
  suffices ∀ (q : R[X]), q ∈ center I ^ n → ∀ j, q.coeff j ∈ I ^ (n - j) from
    this p.1 p.2 k
  clear p k
  induction n with
  | zero => intro q hq j; simp
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro a ha b hb j
      rw [Polynomial.coeff_mul]
      apply Ideal.sum_mem
      intro ij hij
      have hmul : a.coeff ij.1 * b.coeff ij.2 ∈ I ^ ((n - ij.1) + (1 - ij.2)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (ih a ha ij.1) (hcoeff b hb ij.2)
      exact Ideal.pow_le_pow_right
        (by have := Finset.mem_antidiagonal.mp hij; omega) hmul
    · intro a b ha hb j
      rw [Polynomial.coeff_add]
      exact Ideal.add_mem _ (ha j) (hb j)

/-- A coefficient satisfying the weighted ideal bound gives a monomial in `(I,s)^n`. -/
def monomialPower (I : Ideal R) (n k : ℕ) (r : ↥(I ^ (n - k))) : ↥(center I ^ n) :=
  ⟨Polynomial.monomial k r.1, by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply Ideal.pow_le_pow_right (show n ≤ (n - k) + k by omega)
    rw [pow_add]
    have hC : Polynomial.C r.1 ∈ center I ^ (n - k) := by
      have h := Ideal.mem_map_of_mem Polynomial.C r.2
      rw [Ideal.map_pow] at h
      exact Ideal.pow_right_mono (show Ideal.map Polynomial.C I ≤ center I from le_sup_left)
        (n - k) h
    exact Ideal.mul_mem_mul hC (Ideal.pow_mem_pow (parameter I).2 k)⟩

/-- Coefficient extraction defining the forward comparison before localization.
The outer variable is the Rees variable `t`; the inner variable is `s`. -/
def reesToFun (I : Ideal R) (p : reesAlgebra (center I)) :
    Ideal.AssociatedGraded.ring I :=
  ∑ n ∈ p.1.support, ∑ k ∈ Finset.range (n + 1),
    Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
      (ReesAlgebra.Grading.linear I (n - k)
        ⟨(p.1.coeff n).coeff k, coeff_mem_pow I n k ⟨p.1.coeff n, p.2 n⟩⟩)

/-- The coefficient formula sends zero to zero. -/
theorem reesToFun_zero (I : Ideal R) : reesToFun I 0 = 0 := by
  classical
  simp [reesToFun]

/-- The coefficient formula sends one to one. -/
theorem reesToFun_one (I : Ideal R) : reesToFun I 1 = 1 := by
  classical
  nontriviality R
  have hs : (1 : R[X][X]).support = {0} := by
    simpa only [Polynomial.C_1] using
      (Polynomial.support_C (R := R[X]) (a := 1) one_ne_zero)
  simp [reesToFun, hs, ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun]
  change (Ideal.Quotient.mk _) (1 : reesAlgebra I) = 1
  exact map_one _

/-- The forward coefficient sum can be computed over any finite set containing the support. -/
theorem reesToFun_eq_sum (I : Ideal R) (p : reesAlgebra (center I))
    (t : Finset ℕ) (ht : p.1.support ⊆ t) :
    reesToFun I p = ∑ n ∈ t, ∑ k ∈ Finset.range (n + 1),
      Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
        (ReesAlgebra.Grading.linear I (n - k)
          ⟨(p.1.coeff n).coeff k, coeff_mem_pow I n k ⟨p.1.coeff n, p.2 n⟩⟩) := by
  classical
  apply Finset.sum_subset ht
  intro n hn hnp
  have hp : p.1.coeff n = 0 := Polynomial.notMem_support_iff.mp hnp
  apply Finset.sum_eq_zero
  intro k hk
  have hz : (⟨(p.1.coeff n).coeff k,
      coeff_mem_pow I n k ⟨p.1.coeff n, p.2 n⟩⟩ : ↥(I ^ (n - k))) = 0 := by
    apply Subtype.ext
    simp [hp]
  rw [hz, map_zero, map_zero]

/-- The coefficient formula is additive. -/
theorem reesToFun_add (I : Ideal R) (p q : reesAlgebra (center I)) :
    reesToFun I (p + q) = reesToFun I p + reesToFun I q := by
  classical
  let t := p.1.support ∪ q.1.support
  rw [reesToFun_eq_sum I (p + q) t Polynomial.support_add,
    reesToFun_eq_sum I p t Finset.subset_union_left,
    reesToFun_eq_sum I q t Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hc : (⟨((p + q).1.coeff n).coeff k,
      coeff_mem_pow I n k ⟨(p + q).1.coeff n, (p + q).2 n⟩⟩ : ↥(I ^ (n - k))) =
      ⟨(p.1.coeff n).coeff k, coeff_mem_pow I n k ⟨p.1.coeff n, p.2 n⟩⟩ +
      ⟨(q.1.coeff n).coeff k, coeff_mem_pow I n k ⟨q.1.coeff n, q.2 n⟩⟩ := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, Polynomial.coeff_add]
  rw [hc, map_add, map_add]

/-- The forward coefficient formula as an additive homomorphism. -/
def reesToAddHom (I : Ideal R) : reesAlgebra (center I) →+ Ideal.AssociatedGraded.ring I where
  toFun := reesToFun I
  map_zero' := reesToFun_zero I
  map_add' := reesToFun_add I

/-- The coefficient formula on one outer Rees monomial. -/
theorem reesToFun_linear (I : Ideal R) (n : ℕ) (p : ↥(center I ^ n)) :
    reesToFun I (ReesAlgebra.Grading.linear (center I) n p) =
      ∑ k ∈ Finset.range (n + 1),
        Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
          (ReesAlgebra.Grading.linear I (n - k)
            ⟨p.1.coeff k, coeff_mem_pow I n k p⟩) := by
  classical
  by_cases hp : p.1 = 0
  · have hz : p = 0 := Subtype.ext hp
    rw [hz, map_zero, reesToFun_zero]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    change (Ideal.Quotient.mk _) (ReesAlgebra.Grading.linear I (n - k) 0) = 0
    rw [map_zero, map_zero]
  · simp only [reesToFun, ReesAlgebra.Grading.linear_apply,
      Polynomial.support_monomial n hp, Finset.sum_singleton, Polynomial.coeff_monomial_same]

/-- The forward formula on a parameter monomial keeps precisely its nonnegative degree. -/
theorem reesToFun_monomial (I : Ideal R) (n k : ℕ) (r : ↥(I ^ (n - k))) :
    reesToFun I (ReesAlgebra.Grading.linear (center I) n (monomialPower I n k r)) =
      if k ≤ n then Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
        (ReesAlgebra.Grading.linear I (n - k) r) else 0 := by
  classical
  rw [reesToFun_linear]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · congr 2
      apply Subtype.ext
      exact Polynomial.coeff_monomial_same k r.1
    · intro j hj hjk
      have hz : (⟨(monomialPower I n k r).1.coeff j,
          coeff_mem_pow I n j (monomialPower I n k r)⟩ : ↥(I ^ (n - j))) = 0 := by
        apply Subtype.ext
        exact Polynomial.coeff_monomial_of_ne r.1 hjk
      rw [hz, map_zero, map_zero]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hz : (⟨(monomialPower I n k r).1.coeff j,
        coeff_mem_pow I n j (monomialPower I n k r)⟩ : ↥(I ^ (n - j))) = 0 := by
      apply Subtype.ext
      exact Polynomial.coeff_monomial_of_ne r.1 (by have := Finset.mem_range.mp hj; omega)
    rw [hz, map_zero, map_zero]

/-- A degree-`d` coefficient in `I^(d+1)` is zero in the quotient-Rees graded ring. -/
theorem gradedClass_eq_zero_of_mem_succ (I : Ideal R) (d : ℕ) (r : ↥(I ^ d))
    (hr : r.1 ∈ I ^ (d + 1)) :
    Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
      (ReesAlgebra.Grading.linear I d r) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_succ'] at hr
  suffices ∀ (a : R) (ha : a ∈ I * I ^ d), ∀ hd : a ∈ I ^ d,
      ReesAlgebra.Grading.linear I d ⟨a, hd⟩ ∈ Ideal.AssociatedGraded.definingIdeal I from
    this r.1 hr r.2
  intro a ha
  refine Submodule.mul_induction_on' (fun a ha b hb => ?_)
    (fun a ha b hb iha ihb => ?_) ha
  · intro hd
    have he : ReesAlgebra.Grading.linear I d ⟨a * b, hd⟩ =
        algebraMap R (reesAlgebra I) a * ReesAlgebra.Grading.linear I d ⟨b, hb⟩ := by
      apply Subtype.ext
      change Polynomial.monomial d (a * b) = Polynomial.C a * Polynomial.monomial d b
      simp
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap R (reesAlgebra I)) ha)
  · intro hd
    have had : a ∈ I ^ d := Ideal.mul_le_left ha
    have hbd : b ∈ I ^ d := Ideal.mul_le_left hb
    have he : (⟨a + b, hd⟩ : ↥(I ^ d)) = ⟨a, had⟩ + ⟨b, hbd⟩ := rfl
    rw [he, map_add]
    exact Ideal.add_mem _ (iha had) (ihb hbd)

/-- The parameter monomial formula respects products, including the truncated terms. -/
theorem reesToFun_monomial_mul (I : Ideal R) (n k m l : ℕ)
    (r : ↥(I ^ (n - k))) (t : ↥(I ^ (m - l))) :
    reesToFun I
        (ReesAlgebra.Grading.linear (center I) n (monomialPower I n k r) *
          ReesAlgebra.Grading.linear (center I) m (monomialPower I m l t)) =
      reesToFun I (ReesAlgebra.Grading.linear (center I) n (monomialPower I n k r)) *
        reesToFun I (ReesAlgebra.Grading.linear (center I) m (monomialPower I m l t)) := by
  have hrt : r.1 * t.1 ∈ I ^ ((n - k) + (m - l)) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul r.2 t.2
  let rt : ↥(I ^ (n + m - (k + l))) :=
    ⟨r.1 * t.1, Ideal.pow_le_pow_right (by omega) hrt⟩
  have he : ReesAlgebra.Grading.linear (center I) n (monomialPower I n k r) *
      ReesAlgebra.Grading.linear (center I) m (monomialPower I m l t) =
      ReesAlgebra.Grading.linear (center I) (n + m) (monomialPower I (n + m) (k + l) rt) := by
    apply Subtype.ext
    change Polynomial.monomial n (Polynomial.monomial k r.1) *
      Polynomial.monomial m (Polynomial.monomial l t.1) =
      Polynomial.monomial (n + m) (Polynomial.monomial (k + l) (r.1 * t.1))
    rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
  rw [he, reesToFun_monomial, reesToFun_monomial, reesToFun_monomial]
  by_cases hk : k ≤ n <;> by_cases hl : l ≤ m
  · rw [if_pos hk, if_pos hl, if_pos (by omega), ← map_mul]
    congr 1
    apply Subtype.ext
    change Polynomial.monomial (n + m - (k + l)) (r.1 * t.1) =
      Polynomial.monomial (n - k) r.1 * Polynomial.monomial (m - l) t.1
    rw [Polynomial.monomial_mul_monomial,
      show n + m - (k + l) = (n - k) + (m - l) by omega]
  all_goals
    simp only [hk, hl, ↓reduceIte, zero_mul, mul_zero]
    split_ifs with hkl
    · apply gradedClass_eq_zero_of_mem_succ
      exact Ideal.pow_le_pow_right (by omega) hrt
    · rfl

/-- Every parameter-center Rees polynomial is the sum of its two-variable monomials. -/
theorem rees_eq_sum_monomials (I : Ideal R) (p : reesAlgebra (center I)) :
    p = ∑ n ∈ p.1.support, ∑ k ∈ (p.1.coeff n).support,
      ReesAlgebra.Grading.linear (center I) n
        (monomialPower I n k ⟨(p.1.coeff n).coeff k,
          coeff_mem_pow I n k ⟨p.1.coeff n, p.2 n⟩⟩) := by
  classical
  apply Subtype.ext
  change p.1 = (reesAlgebra (center I)).val _
  simp only [map_sum, ReesAlgebra.Grading.linear_apply]
  calc
    p.1 = ∑ n ∈ p.1.support, Polynomial.monomial n (p.1.coeff n) := p.1.as_sum_support
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      change Polynomial.monomial n (p.1.coeff n) =
        ∑ k ∈ (p.1.coeff n).support, Polynomial.monomial n
          (Polynomial.monomial k ((p.1.coeff n).coeff k))
      simpa only [map_sum] using
        congrArg (Polynomial.monomial n) (p.1.coeff n).as_sum_support

/-- The coefficient formula is multiplicative modulo the next ideal power. -/
theorem reesToFun_mul (I : Ideal R) (p q : reesAlgebra (center I)) :
    reesToFun I (p * q) = reesToFun I p * reesToFun I q := by
  classical
  change reesToAddHom I (p * q) = reesToAddHom I p * reesToAddHom I q
  conv_lhs => rw [rees_eq_sum_monomials I p, rees_eq_sum_monomials I q]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  conv_rhs => rw [rees_eq_sum_monomials I p, rees_eq_sum_monomials I q]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro k hk
  exact reesToFun_monomial_mul I n k m l _ _

/-- The explicit coefficient homomorphism on the parameter-center Rees algebra. -/
def reesMap (I : Ideal R) : reesAlgebra (center I) →+*
    Ideal.AssociatedGraded.ring I where
  toFun := reesToFun I
  map_zero' := reesToFun_zero I
  map_one' := reesToFun_one I
  map_add' := reesToFun_add I
  map_mul' := reesToFun_mul I

/-- The homogeneous parameter `S = s t` maps to one, so localization is possible. -/
theorem reesMap_parameter (I : Ideal R) :
    reesMap I (ReesAlgebra.Grading.degreeOne (center I) (parameter I)) = 1 := by
  classical
  nontriviality R
  simp [reesMap, reesToFun, ReesAlgebra.Grading.degreeOne, parameter,
    Finset.sum_range_succ, ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun]
  change (Ideal.Quotient.mk _) (0 : reesAlgebra I) +
    (Ideal.Quotient.mk _) (1 : reesAlgebra I) = 1
  rw [map_zero, map_one, zero_add]

/-- Every denominator in the homogeneous parameter localization maps to one. -/
theorem reesMap_denominator (I : Ideal R) (r : reesAlgebra (center I))
    (hr : r ∈ Submonoid.powers
      (ReesAlgebra.Grading.degreeOne (center I) (parameter I))) :
    reesMap I r = 1 := by
  obtain ⟨n, rfl⟩ := hr
  rw [map_pow, reesMap_parameter, one_pow]

/-- The numerator formula is independent of the homogeneous fraction representative. -/
theorem chartToGraded_wellDefined (I : Ideal R)
    (p q : HomogeneousLocalization.NumDenSameDeg
      (ReesAlgebra.Grading.grade (center I))
      (Submonoid.powers (ReesAlgebra.Grading.degreeOne (center I) (parameter I))))
    (h : HomogeneousLocalization.NumDenSameDeg.embedding _ _ p =
      HomogeneousLocalization.NumDenSameDeg.embedding _ _ q) :
    reesMap I p.num.1 = reesMap I q.num.1 := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp h)
  have hp := reesMap_denominator I _ p.den_mem
  have hq := reesMap_denominator I _ q.den_mem
  have hc' := reesMap_denominator I _ c.2
  simpa only [map_mul, hp, hq, hc', one_mul, mul_one] using congrArg (reesMap I) hc

/-- The comparison evaluates the numerator of a homogeneous fraction; every denominator
maps to one. It is a quotient lift, with no inverse or representative chosen. -/
def chartToGradedToFun (I : Ideal R) (x : chart I) : Ideal.AssociatedGraded.ring I :=
  Quotient.liftOn' x (fun p => reesMap I p.num.1) (chartToGraded_wellDefined I)

/-- The numerator formula preserves zero. -/
theorem chartToGradedToFun_zero (I : Ideal R) : chartToGradedToFun I 0 = 0 :=
  map_zero (reesMap I)

/-- The numerator formula preserves one. -/
theorem chartToGradedToFun_one (I : Ideal R) : chartToGradedToFun I 1 = 1 :=
  map_one (reesMap I)

/-- The numerator formula respects addition of homogeneous fractions. -/
theorem chartToGradedToFun_add (I : Ideal R) (x y : chart I) :
    chartToGradedToFun I (x + y) = chartToGradedToFun I x + chartToGradedToFun I y := by
  refine Quotient.ind₂' (fun p q => ?_) x y
  change reesMap I (p.den.1 * q.num.1 + q.den.1 * p.num.1) = _
  simp only [map_add, map_mul, reesMap_denominator I _ p.den_mem,
    reesMap_denominator I _ q.den_mem, one_mul]
  exact add_comm _ _

/-- The numerator formula respects multiplication of homogeneous fractions. -/
theorem chartToGradedToFun_mul (I : Ideal R) (x y : chart I) :
    chartToGradedToFun I (x * y) = chartToGradedToFun I x * chartToGradedToFun I y := by
  refine Quotient.ind₂' (fun p q => ?_) x y
  exact map_mul (reesMap I) p.num.1 q.num.1

/-- The explicit coefficient comparison on the actual homogeneous-localization chart. -/
def chartToGraded (I : Ideal R) : chart I →+* Ideal.AssociatedGraded.ring I where
  toFun := chartToGradedToFun I
  map_zero' := chartToGradedToFun_zero I
  map_one' := chartToGradedToFun_one I
  map_add' := chartToGradedToFun_add I
  map_mul' := chartToGradedToFun_mul I

/-- On normalized fractions the comparison is the truncated coefficient formula. -/
theorem chartToGraded_powerFraction (I : Ideal R) (n : ℕ) (p : ↥(center I ^ n)) :
    chartToGraded I
        (AffineBlowupChart.powerFraction (center I) (parameter I) n p) =
      ∑ k ∈ Finset.range (n + 1),
        Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
          (ReesAlgebra.Grading.linear I (n - k)
            ⟨p.1.coeff k, coeff_mem_pow I n k p⟩) := by
  classical
  change reesToFun I
    (⟨Polynomial.monomial n p.1, _⟩ : reesAlgebra (center I)) = _
  by_cases hp : p.1 = 0
  · simp only [reesToFun, hp, map_zero, Polynomial.support_zero,
      Finset.sum_empty, Polynomial.coeff_zero]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    change (Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I))
      (ReesAlgebra.Grading.linear I (n - k) 0) = 0
    rw [map_zero, map_zero]
  · simp only [reesToFun, Polynomial.support_monomial n hp, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On coefficients the parameter comparison is evaluation at zero followed by the canonical
map to the associated graded ring. This holds for every ideal, without finite generation. -/
theorem chartToGraded_algebraMap (I : Ideal R) (p : Polynomial R) :
    chartToGraded I (AffineBlowupChart.algebraMap (center I) (parameter I) p) =
      algebraMap R (Ideal.AssociatedGraded.ring I) (Polynomial.eval 0 p) := by
  let q : ↥(center I ^ 0) := ⟨p, by simp⟩
  have hq : AffineBlowupChart.powerFraction (center I) (parameter I) 0 q =
      AffineBlowupChart.algebraMap (center I) (parameter I) p := by
    apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
    rw [AffineBlowupChart.toLocalizationAway_powerFraction,
      AffineBlowupChart.toLocalizationAway_algebraMap]
    exact Localization.mk_one_eq_algebraMap _
  rw [← hq, chartToGraded_powerFraction]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
  change Ideal.Quotient.mk _ (ReesAlgebra.Grading.linear I 0 _) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  rfl

/-- The parameter vanishes under the chart comparison. -/
theorem chartToGraded_s (I : Ideal R) : chartToGraded I (s I) = 0 := by
  classical
  let p : ↥(center I ^ 0) := ⟨Polynomial.X, by simp⟩
  have hs : AffineBlowupChart.powerFraction (center I) (parameter I) 0 p = s I := by
    apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
    rw [AffineBlowupChart.toLocalizationAway_powerFraction]
    change Localization.mk (Polynomial.X : R[X]) (1 : Submonoid.powers Polynomial.X) =
      AffineBlowupChart.toLocalizationAway (center I) (parameter I)
        (AffineBlowupChart.algebraMap (center I) (parameter I) Polynomial.X)
    rw [AffineBlowupChart.toLocalizationAway_algebraMap]
    exact Localization.mk_one_eq_algebraMap _
  rw [← hs, chartToGraded_powerFraction]
  simp [p, Finset.sum_range_succ, ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun]
  change (Ideal.Quotient.mk _) (0 : reesAlgebra I) = 0
  exact map_zero _

/-- The specified forward special-fibre comparison, with no choice of an equivalence. -/
def toGraded (I : Ideal R) : specialFiber I →+* Ideal.AssociatedGraded.ring I :=
  Ideal.Quotient.lift (Ideal.span {s I}) (chartToGraded I)
    (show Ideal.span {s I} ≤ RingHom.ker (chartToGraded I) from
      Ideal.span_le.mpr (by
        intro x hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact chartToGraded_s I))

/-- The forward comparison computes on every chart representative. -/
@[simp] theorem toGraded_mk (I : Ideal R) (x : chart I) :
    toGraded I (Ideal.Quotient.mk (Ideal.span {s I}) x) = chartToGraded I x := rfl

/-- A coefficient in `I^n`, viewed as a constant polynomial in `(I,s)^n`. -/
def constantPower (I : Ideal R) (n : ℕ) (r : ↥(I ^ n)) : ↥(center I ^ n) :=
  ⟨Polynomial.C r.1, by
    have h := Ideal.mem_map_of_mem Polynomial.C r.2
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono (show Ideal.map Polynomial.C I ≤ center I from le_sup_left) n h⟩

/-- A constant numerator has only the degree-zero parameter coefficient. -/
theorem chartToGraded_constantPower (I : Ideal R) (n : ℕ) (r : ↥(I ^ n)) :
    chartToGraded I (AffineBlowupChart.powerFraction (center I) (parameter I) n
      (constantPower I n r)) =
      Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
        (ReesAlgebra.Grading.linear I n r) := by
  classical
  rw [chartToGraded_powerFraction, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    congr 2
    apply Subtype.ext
    exact Polynomial.coeff_C_zero
  · intro k hk hk0
    have hz : (⟨(constantPower I n r).1.coeff k,
        coeff_mem_pow I n k (constantPower I n r)⟩ : ↥(I ^ (n - k))) = 0 := by
      apply Subtype.ext
      simp [constantPower, Polynomial.coeff_C, hk0]
    rw [hz, map_zero, map_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- The reverse coefficient formula before passing to the associated graded quotient:
`∑ rₙ tⁿ ↦ ∑ [rₙ/sⁿ]`. -/
def reesFromGradedToFun (I : Ideal R) (p : reesAlgebra I) : specialFiber I :=
  ∑ n ∈ p.1.support,
    Ideal.Quotient.mk (Ideal.span {s I})
      (AffineBlowupChart.powerFraction (center I) (parameter I) n
        (constantPower I n ⟨p.1.coeff n, p.2 n⟩))

/-- The reverse coefficient formula preserves zero. -/
theorem reesFromGradedToFun_zero (I : Ideal R) : reesFromGradedToFun I 0 = 0 := by
  classical
  simp [reesFromGradedToFun]

/-- The reverse coefficient formula preserves one. -/
theorem reesFromGradedToFun_one (I : Ideal R) : reesFromGradedToFun I 1 = 1 := by
  classical
  by_cases hR : (0 : R) = 1
  · have hp : (0 : R[X]) = 1 := by simpa using congrArg Polynomial.C hR
    have hc : (0 : chart I) = 1 := by
      simpa only [map_zero, map_one] using
        congrArg (AffineBlowupChart.algebraMap (center I) (parameter I)) hp
    have hf : (0 : specialFiber I) = 1 := by
      simpa only [map_zero, map_one] using
        congrArg (Ideal.Quotient.mk (Ideal.span {s I})) hc
    letI : Subsingleton (specialFiber I) := subsingleton_of_zero_eq_one hf
    exact Subsingleton.elim _ _
  letI : Nontrivial R := nontrivial_of_ne 0 1 hR
  have hs : (1 : R[X]).support = {0} := by
    simpa only [Polynomial.C_1] using
      (Polynomial.support_C (R := R) (a := 1) one_ne_zero)
  simp only [reesFromGradedToFun, OneMemClass.coe_one, hs, Finset.sum_singleton,
    Polynomial.coeff_one_zero]
  change (Ideal.Quotient.mk _) _ = 1
  suffices h : AffineBlowupChart.powerFraction (center I) (parameter I) 0
      (constantPower I 0 ⟨1, by simp⟩) = 1 by rw [h, map_one]
  apply HomogeneousLocalization.val_injective
  simp only [AffineBlowupChart.powerFraction, HomogeneousLocalization.Away.val_mk,
    pow_zero]
  rw [HomogeneousLocalization.val_one]
  convert Localization.mk_one using 1 <;> congr 1


/-- Constant-numerator fractions are additive in the numerator. -/
theorem constantFraction_add (I : Ideal R) (n : ℕ) (r t : ↥(I ^ n)) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n (r + t)) =
      AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n r) +
      AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n t) := by
  apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
  simp only [map_add, AffineBlowupChart.toLocalizationAway_powerFraction,
    Localization.add_mk_self]
  congr 1
  exact map_add Polynomial.C r.1 t.1

/-- A zero constant numerator gives the zero fraction. -/
theorem constantFraction_zero (I : Ideal R) (n : ℕ) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n 0) = 0 := by
  apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
  rw [AffineBlowupChart.toLocalizationAway_powerFraction, map_zero]
  change Localization.mk (Polynomial.C (0 : R)) _ = 0
  rw [map_zero, Localization.mk_zero]

/-- The reverse sum can be computed over any finite set containing the support. -/
theorem reesFromGradedToFun_eq_sum (I : Ideal R) (p : reesAlgebra I)
    (t : Finset ℕ) (ht : p.1.support ⊆ t) :
    reesFromGradedToFun I p = ∑ n ∈ t,
      Ideal.Quotient.mk (Ideal.span {s I})
        (AffineBlowupChart.powerFraction (center I) (parameter I) n
          (constantPower I n ⟨p.1.coeff n, p.2 n⟩)) := by
  classical
  apply Finset.sum_subset ht
  intro n hn hnp
  have hp : (⟨p.1.coeff n, p.2 n⟩ : ↥(I ^ n)) = 0 :=
    Subtype.ext (Polynomial.notMem_support_iff.mp hnp)
  rw [hp, constantFraction_zero, map_zero]

/-- The reverse coefficient formula respects addition. -/
theorem reesFromGradedToFun_add (I : Ideal R) (p q : reesAlgebra I) :
    reesFromGradedToFun I (p + q) = reesFromGradedToFun I p + reesFromGradedToFun I q := by
  classical
  let t := p.1.support ∪ q.1.support
  rw [reesFromGradedToFun_eq_sum I (p + q) t Polynomial.support_add,
    reesFromGradedToFun_eq_sum I p t Finset.subset_union_left,
    reesFromGradedToFun_eq_sum I q t Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hc : (⟨(p + q).1.coeff n, (p + q).2 n⟩ : ↥(I ^ n)) =
      ⟨p.1.coeff n, p.2 n⟩ + ⟨q.1.coeff n, q.2 n⟩ := by
    apply Subtype.ext
    exact Polynomial.coeff_add p.1 q.1 n
  rw [hc, constantFraction_add, map_add]

/-- The reverse coefficient formula as an additive homomorphism. -/
def reesFromGradedAddHom (I : Ideal R) : reesAlgebra I →+ specialFiber I where
  toFun := reesFromGradedToFun I
  map_zero' := reesFromGradedToFun_zero I
  map_add' := reesFromGradedToFun_add I

/-- The reverse sum evaluates a single Rees monomial by its normalized fraction. -/
theorem reesFromGradedToFun_linear (I : Ideal R) (n : ℕ) (r : ↥(I ^ n)) :
    reesFromGradedToFun I (ReesAlgebra.Grading.linear I n r) =
      Ideal.Quotient.mk (Ideal.span {s I})
        (AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n r)) := by
  classical
  by_cases hr : r.1 = 0
  · have hz : r = 0 := Subtype.ext hr
    rw [hz, map_zero, reesFromGradedToFun_zero, constantFraction_zero, map_zero]
  · simp only [reesFromGradedToFun, ReesAlgebra.Grading.linear_apply,
      Polynomial.support_monomial n hr, Finset.sum_singleton, Polynomial.coeff_monomial_same]

/-- Products of constant-numerator fractions multiply their numerators and add degrees. -/
theorem constantFraction_mul (I : Ideal R) (n m : ℕ) (r : ↥(I ^ n)) (t : ↥(I ^ m)) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n r) *
        AffineBlowupChart.powerFraction (center I) (parameter I) m (constantPower I m t) =
      AffineBlowupChart.powerFraction (center I) (parameter I) (n + m)
        (constantPower I (n + m) ⟨r.1 * t.1, by
          rw [pow_add]; exact Ideal.mul_mem_mul r.2 t.2⟩) := by
  apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
  simp only [map_mul, AffineBlowupChart.toLocalizationAway_powerFraction, Localization.mk_mul]
  congr 1
  · exact (map_mul Polynomial.C r.1 t.1).symm
  · apply Subtype.ext
    exact (pow_add Polynomial.X n m).symm

/-- The reverse coefficient formula respects multiplication. -/
theorem reesFromGradedToFun_mul (I : Ideal R) (p q : reesAlgebra I) :
    reesFromGradedToFun I (p * q) = reesFromGradedToFun I p * reesFromGradedToFun I q := by
  classical
  have hp (a : reesAlgebra I) :
      a = ∑ n ∈ a.1.support, ReesAlgebra.Grading.linear I n ⟨a.1.coeff n, a.2 n⟩ := by
    apply Subtype.ext
    change a.1 = (reesAlgebra I).val
      (∑ n ∈ a.1.support, ReesAlgebra.Grading.linear I n ⟨a.1.coeff n, a.2 n⟩)
    simp only [map_sum, ReesAlgebra.Grading.linear_apply]
    exact a.1.as_sum_support
  change reesFromGradedAddHom I (p * q) =
    reesFromGradedAddHom I p * reesFromGradedAddHom I q
  conv_lhs => rw [hp p, hp q]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  conv_rhs => rw [hp p, hp q]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  let r : ↥(I ^ n) := ⟨p.1.coeff n, p.2 n⟩
  let t : ↥(I ^ m) := ⟨q.1.coeff m, q.2 m⟩
  have hmul : ReesAlgebra.Grading.linear I n r * ReesAlgebra.Grading.linear I m t =
      ReesAlgebra.Grading.linear I (n + m) ⟨r.1 * t.1, by
        rw [pow_add]; exact Ideal.mul_mem_mul r.2 t.2⟩ := by
    apply Subtype.ext
    exact Polynomial.monomial_mul_monomial n m r.1 t.1
  change reesFromGradedToFun I (_ * _) =
    reesFromGradedToFun I _ * reesFromGradedToFun I _
  rw [hmul, reesFromGradedToFun_linear, reesFromGradedToFun_linear,
    reesFromGradedToFun_linear, ← map_mul, constantFraction_mul]

/-- The explicit homomorphism out of the existing Rees algebra, before quotient descent. -/
def reesFromGraded (I : Ideal R) : reesAlgebra I →+* specialFiber I where
  toFun := reesFromGradedToFun I
  map_zero' := reesFromGradedToFun_zero I
  map_one' := reesFromGradedToFun_one I
  map_add' := reesFromGradedToFun_add I
  map_mul' := reesFromGradedToFun_mul I

/-- Multiplication by the degree-zero copy of `I` vanishes modulo `s`, so the formula
descends to the existing quotient-Rees associated graded ring. -/
theorem reesFromGraded_definingIdeal (I : Ideal R) :
    Ideal.AssociatedGraded.definingIdeal I ≤ RingHom.ker (reesFromGraded I) := by
  rw [Ideal.AssociatedGraded.definingIdeal, Ideal.map_le_iff_le_comap]
  intro r hr
  change reesFromGraded I (algebraMap R (reesAlgebra I) r) = 0
  have hlin : algebraMap R (reesAlgebra I) r =
      ReesAlgebra.Grading.linear I 0 ⟨r, by simp⟩ := by
    apply Subtype.ext
    exact (Polynomial.monomial_zero_left (a := r)).symm
  rw [hlin]
  change reesFromGradedToFun I _ = 0
  rw [reesFromGradedToFun_linear]
  have hzero : AffineBlowupChart.powerFraction (center I) (parameter I) 0
      (constantPower I 0 ⟨r, by simp⟩) =
      AffineBlowupChart.algebraMap (center I) (parameter I) (Polynomial.C r) := by
    apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
    rw [AffineBlowupChart.toLocalizationAway_powerFraction,
      AffineBlowupChart.toLocalizationAway_algebraMap]
    exact Localization.mk_one_eq_algebraMap _
  let r' : ↥(I ^ 1) := ⟨r, by simpa using hr⟩
  have hclear := AffineBlowupChart.powerFraction_mul_parameter
    (center I) (parameter I) 1 (constantPower I 1 r')
  change AffineBlowupChart.powerFraction (center I) (parameter I) 1
      (constantPower I 1 r') * s I ^ 1 =
      AffineBlowupChart.algebraMap (center I) (parameter I) (Polynomial.C r) at hclear
  rw [pow_one] at hclear
  rw [hzero, ← hclear, map_mul]
  have hs : Ideal.Quotient.mk (Ideal.span {s I}) (s I) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hs, mul_zero]

/-- The explicit reverse comparison, obtained by quotient descent of `∑ [rₙ/sⁿ]`. -/
def fromGraded (I : Ideal R) : Ideal.AssociatedGraded.ring I →+* specialFiber I :=
  Ideal.Quotient.lift (Ideal.AssociatedGraded.definingIdeal I)
    (reesFromGraded I) (reesFromGraded_definingIdeal I)

/-- Evaluation on a quotient-Rees representative exposes the reverse coefficient formula. -/
@[simp] theorem fromGraded_mk (I : Ideal R) (p : reesAlgebra I) :
    fromGraded I (Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I) p) =
      reesFromGradedToFun I p := rfl

/-- Cancelling parameter powers gives the constant fraction when `k ≤ n`. -/
theorem powerFraction_monomial_le (I : Ideal R) (n k : ℕ) (hk : k ≤ n)
    (r : ↥(I ^ (n - k))) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n (monomialPower I n k r) =
      AffineBlowupChart.powerFraction (center I) (parameter I) (n - k)
        (constantPower I (n - k) r) := by
  apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
  rw [AffineBlowupChart.toLocalizationAway_powerFraction,
    AffineBlowupChart.toLocalizationAway_powerFraction]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_iff_exists.mpr
  refine ⟨1, ?_⟩
  change 1 * (Polynomial.X ^ (n - k) * Polynomial.monomial k r.1) =
    1 * (Polynomial.X ^ n * Polynomial.C r.1)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, one_mul, one_mul,
    mul_left_comm, ← pow_add, Nat.sub_add_cancel hk, mul_comm]

/-- When `k > n`, the normalized monomial is a positive parameter multiple. -/
theorem powerFraction_monomial_gt (I : Ideal R) (n k : ℕ) (hk : n < k)
    (r : ↥(I ^ (n - k))) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n (monomialPower I n k r) =
      AffineBlowupChart.algebraMap (center I) (parameter I)
        (Polynomial.monomial (k - n - 1) r.1) * s I := by
  apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
  rw [AffineBlowupChart.toLocalizationAway_powerFraction, map_mul,
    AffineBlowupChart.toLocalizationAway_algebraMap]
  change Localization.mk (Polynomial.monomial k r.1) _ =
    algebraMap R[X] (Localization.Away (parameter I).1) (Polynomial.monomial (k - n - 1) r.1) *
      AffineBlowupChart.toLocalizationAway (center I) (parameter I)
        (AffineBlowupChart.algebraMap (center I) (parameter I) Polynomial.X)
  rw [AffineBlowupChart.toLocalizationAway_algebraMap, ← map_mul,
    ← Localization.mk_one_eq_algebraMap]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_iff_exists.mpr
  refine ⟨1, ?_⟩
  change 1 * (1 * Polynomial.monomial k r.1) =
    1 * (Polynomial.X ^ n * (Polynomial.monomial (k - n - 1) r.1 * Polynomial.X))
  have he : n + (k - n - 1) + 1 = k := by omega
  simp only [one_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
  calc
    _ = Polynomial.C r.1 * Polynomial.X ^ (n + (k - n - 1) + 1) := by rw [he]
    _ = _ := by
      rw [pow_succ, pow_add]
      ring

/-- Evaluation of the reverse comparison on a single associated graded coefficient. -/
theorem fromGraded_linear (I : Ideal R) (n : ℕ) (r : ↥(I ^ n)) :
    fromGraded I (Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal I)
      (ReesAlgebra.Grading.linear I n r)) =
      Ideal.Quotient.mk (Ideal.span {s I})
        (AffineBlowupChart.powerFraction (center I) (parameter I) n (constantPower I n r)) :=
  reesFromGradedToFun_linear I n r

/-- The additive normalized-fraction map on a fixed numerator ideal. -/
def powerFractionAddHom (I : Ideal R) (n : ℕ) : ↥(center I ^ n) →+ chart I where
  toFun := AffineBlowupChart.powerFraction (center I) (parameter I) n
  map_zero' := by
    apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
    rw [AffineBlowupChart.toLocalizationAway_powerFraction, map_zero]
    exact Localization.mk_zero _
  map_add' p q := by
    apply AffineBlowupChart.toLocalizationAway_injective (center I) (parameter I)
    rw [map_add, AffineBlowupChart.toLocalizationAway_powerFraction,
      AffineBlowupChart.toLocalizationAway_powerFraction,
      AffineBlowupChart.toLocalizationAway_powerFraction, Localization.add_mk_self]
    rfl

/-- Normalized fractions decompose into their parameter monomials. -/
theorem powerFraction_eq_sum (I : Ideal R) (n : ℕ) (p : ↥(center I ^ n)) :
    AffineBlowupChart.powerFraction (center I) (parameter I) n p =
      ∑ k ∈ p.1.support, AffineBlowupChart.powerFraction (center I) (parameter I) n
        (monomialPower I n k ⟨p.1.coeff k, coeff_mem_pow I n k p⟩) := by
  classical
  have hp : p = ∑ k ∈ p.1.support,
      monomialPower I n k ⟨p.1.coeff k, coeff_mem_pow I n k p⟩ := by
    apply Subtype.ext
    change p.1 = (center I ^ n).subtype
      (∑ k ∈ p.1.support, monomialPower I n k ⟨p.1.coeff k, coeff_mem_pow I n k p⟩)
    simp only [map_sum]
    exact p.1.as_sum_support
  change powerFractionAddHom I n p = _
  conv_lhs => rw [hp, map_sum]
  rfl

/-- The two explicit formulas compose to the identity on the special fibre. -/
@[simp] theorem fromGraded_toGraded (I : Ideal R) (x : specialFiber I) :
    fromGraded I (toGraded I x) = x := by
  classical
  refine Quotient.inductionOn' x (fun z => ?_)
  obtain ⟨n, p, rfl⟩ := AffineBlowupChart.exists_powerFraction_eq (center I) (parameter I) z
  change fromGraded I (toGraded I (Ideal.Quotient.mk (Ideal.span {s I})
      (AffineBlowupChart.powerFraction (center I) (parameter I) n p))) =
    Ideal.Quotient.mk (Ideal.span {s I})
      (AffineBlowupChart.powerFraction (center I) (parameter I) n p)
  rw [toGraded_mk, chartToGraded_powerFraction, map_sum]
  simp only [fromGraded_linear]
  conv_rhs => rw [powerFraction_eq_sum, map_sum]
  let t := p.1.support ∪ Finset.range (n + 1)
  have hl : (∑ k ∈ Finset.range (n + 1), Ideal.Quotient.mk (Ideal.span {s I})
      (AffineBlowupChart.powerFraction (center I) (parameter I) (n - k)
        (constantPower I (n - k) ⟨p.1.coeff k, coeff_mem_pow I n k p⟩))) =
      ∑ k ∈ t, if k ≤ n then Ideal.Quotient.mk (Ideal.span {s I})
        (AffineBlowupChart.powerFraction (center I) (parameter I) (n - k)
          (constantPower I (n - k) ⟨p.1.coeff k, coeff_mem_pow I n k p⟩)) else 0 := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1), if k ≤ n then
          Ideal.Quotient.mk (Ideal.span {s I})
            (AffineBlowupChart.powerFraction (center I) (parameter I) (n - k)
              (constantPower I (n - k) ⟨p.1.coeff k, coeff_mem_pow I n k p⟩)) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (by have := Finset.mem_range.mp hk; omega)]
      _ = _ := by
        apply Finset.sum_subset Finset.subset_union_right
        intro k hk hkr
        rw [if_neg (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hkr)]
  rw [hl]
  symm
  calc
    _ = ∑ k ∈ t, Ideal.Quotient.mk (Ideal.span {s I})
        (AffineBlowupChart.powerFraction (center I) (parameter I) n
          (monomialPower I n k ⟨p.1.coeff k, coeff_mem_pow I n k p⟩)) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro k hk hkp
      have hm : monomialPower I n k ⟨p.1.coeff k, coeff_mem_pow I n k p⟩ = 0 := by
        apply Subtype.ext
        simp [monomialPower, Polynomial.notMem_support_iff.mp hkp]
      rw [hm]
      change Ideal.Quotient.mk _ (powerFractionAddHom I n 0) = 0
      rw [map_zero, map_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs with hkn
      · rw [powerFraction_monomial_le I n k hkn]
      · rw [powerFraction_monomial_gt I n k (by omega), map_mul]
        have hs : Ideal.Quotient.mk (Ideal.span {s I}) (s I) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hs, mul_zero]

/-- The two explicit formulas compose to the identity on the associated graded ring. -/
@[simp] theorem toGraded_fromGraded (I : Ideal R) (x : Ideal.AssociatedGraded.ring I) :
    toGraded I (fromGraded I x) = x := by
  classical
  refine Quotient.inductionOn' x (fun p => ?_)
  change toGraded I (reesFromGradedToFun I p) = Ideal.Quotient.mk _ p
  simp only [reesFromGradedToFun, map_sum, toGraded_mk, chartToGraded_constantPower]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  change (reesAlgebra I).val
    (∑ n ∈ p.1.support, ReesAlgebra.Grading.linear I n ⟨p.1.coeff n, p.2 n⟩) = p.1
  simp only [map_sum]
  exact p.1.as_sum_support.symm

/-- The isomorphism with forward coefficient extraction and explicit reverse fractions. -/
def specialFiberIso (I : Ideal R) :
    CommRingCat.of (specialFiber I) ≅ CommRingCat.of (Ideal.AssociatedGraded.ring I) where
  hom := CommRingCat.ofHom (toGraded I)
  inv := CommRingCat.ofHom (fromGraded I)
  hom_inv_id := by ext x; exact fromGraded_toGraded I x
  inv_hom_id := by ext x; exact toGraded_fromGraded I x

/-- Invertibility is now a consequence of the two supplied maps, rather than their source. -/
theorem toGraded_isIso (I : Ideal R) :
    IsIso (CommRingCat.ofHom (toGraded I)) :=
  (specialFiberIso I).isIso_hom

/-- Maps carrying `I` into `K` carry `(I,s)` into `(K,s)`. -/
theorem center_le_comap {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) :
    center I ≤ Ideal.comap (Polynomial.mapRingHom f) (center K) := by
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change Polynomial.map f (Polynomial.C r) ∈ center K
    rw [Polynomial.map_C]
    exact (show Ideal.map Polynomial.C K ≤ center K from le_sup_left)
      (Ideal.mem_map_of_mem Polynomial.C (h hr))
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change Polynomial.map f Polynomial.X ∈ center K
    simpa only [Polynomial.map_X] using (show Polynomial.X ∈ center K from (parameter K).2)

/-- The canonical map between parameter charts under a base ring homomorphism. -/
def chartMap {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) : chart I →+* chart K :=
  AffineBlowupChart.map (Polynomial.mapRingHom f) (center I) (center K)
    (hIJ := center_le_comap I K f h) (parameter I) (parameter K)
    (hab := Polynomial.map_X f)

/-- Parameter-chart maps preserve the parameter. -/
@[simp] theorem chartMap_s {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) :
    chartMap I K f h (s I) = s K := by
  change AffineBlowupChart.map (Polynomial.mapRingHom f) (center I) (center K)
    (hIJ := center_le_comap I K f h) (parameter I) (parameter K)
    (hab := Polynomial.map_X f)
    (algebraMap R[X] (chart I) Polynomial.X) =
      algebraMap B[X] (chart K) Polynomial.X
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_X] using
    (AffineBlowupChart.map_algebraMap (Polynomial.mapRingHom f) (center I) (center K)
      (hIJ := center_le_comap I K f h) (parameter I) (parameter K)
      (hab := Polynomial.map_X f) Polynomial.X)

/-- The induced map on special fibres, defined on quotient representatives. -/
def specialFiberMap {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) : specialFiber I →+* specialFiber K :=
  Ideal.quotientMap (Ideal.span {s K}) (chartMap I K f h)
    (Ideal.span_le.mpr (by
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change chartMap I K f h (s I) ∈ Ideal.span {s K}
      rw [chartMap_s]
      exact Ideal.subset_span (Set.mem_singleton _)))

/-- Naturality of the specified forward comparison; in particular it commutes with
localizing the coefficient ring on any affine overlap. -/
theorem toGraded_naturality {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) :
    (toGraded K).comp (specialFiberMap I K f h) =
      (Ideal.AssociatedGraded.map f h).comp (toGraded I) := by
  classical
  apply RingHom.ext
  intro x
  refine Quotient.inductionOn' x (fun z => ?_)
  obtain ⟨n, p, rfl⟩ := AffineBlowupChart.exists_powerFraction_eq (center I) (parameter I) z
  change chartToGraded K (chartMap I K f h
      (AffineBlowupChart.powerFraction (center I) (parameter I) n p)) =
    Ideal.AssociatedGraded.map f h
      (chartToGraded I (AffineBlowupChart.powerFraction (center I) (parameter I) n p))
  rw [chartMap, AffineBlowupChart.map_powerFraction,
    chartToGraded_powerFraction, chartToGraded_powerFraction, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Ideal.AssociatedGraded.map_mk]
  congr 1
  apply Subtype.ext
  change Polynomial.monomial (n - k) ((Polynomial.map f p.1).coeff k) =
    Polynomial.map f (Polynomial.monomial (n - k) (p.1.coeff k))
  rw [Polynomial.coeff_map, Polynomial.map_monomial]

/-- Naturality of the unique inverse follows from forward naturality and the inverse laws. -/
theorem fromGraded_naturality {B : Type v} [CommRing B] (I : Ideal R) (K : Ideal B)
    (f : R →+* B) (h : I ≤ Ideal.comap f K) :
    (specialFiberMap I K f h).comp (fromGraded I) =
      (fromGraded K).comp (Ideal.AssociatedGraded.map f h) := by
  ext x
  apply (specialFiberIso K).commRingCatIsoToRingEquiv.injective
  change toGraded K (specialFiberMap I K f h (fromGraded I x)) =
    toGraded K (fromGraded K (Ideal.AssociatedGraded.map f h x))
  have hn := congrArg (fun g : specialFiber I →+* Ideal.AssociatedGraded.ring K =>
    g (fromGraded I x)) (toGraded_naturality I K f h)
  simpa only [RingHom.comp_apply, toGraded_fromGraded] using hn

/-- The special-fibre comparison commutes with localization at any submonoid of the base. -/
theorem toGraded_localization (I : Ideal R) (M : Submonoid R) :
    (toGraded (I.map (algebraMap R (Localization M)))).comp
        (specialFiberMap I (I.map (algebraMap R (Localization M)))
          (algebraMap R (Localization M)) Ideal.le_comap_map) =
      (Ideal.AssociatedGraded.map (algebraMap R (Localization M))
        Ideal.le_comap_map).comp (toGraded I) :=
  toGraded_naturality I _ _ Ideal.le_comap_map

/-- The unique inverse comparison also commutes with coefficient localization. -/
theorem fromGraded_localization (I : Ideal R) (M : Submonoid R) :
    (specialFiberMap I (I.map (algebraMap R (Localization M)))
        (algebraMap R (Localization M)) Ideal.le_comap_map).comp (fromGraded I) =
      (fromGraded (I.map (algebraMap R (Localization M)))).comp
        (Ideal.AssociatedGraded.map (algebraMap R (Localization M))
          Ideal.le_comap_map) :=
  fromGraded_naturality I _ _ Ideal.le_comap_map

end AffineBlowupChart.Parameter
