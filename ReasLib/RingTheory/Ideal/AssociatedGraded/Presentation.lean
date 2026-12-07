module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import ReasLib.RingTheory.Ideal.AssociatedGraded.DegreeZero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial Presentations of Associated Graded Rings

A family `x : ι → I` determines the canonical polynomial evaluation map

`(R ⧸ I)[X_i] → gr_I(R)`

sending `X_i` to the degree-one class of `x i`.  This file owns that map
independently of any regularity or quasi-regularity hypothesis; such
hypotheses belong in theorems asserting that the map is bijective.

@stack 00NO
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.AssociatedGraded.Presentation

variable {R : Type u} [CommRing R]
variable {ι : Type v}

/-- Every coefficient of an element of the defining ideal lies one step
further down the adic filtration. This uses the explicit quotient-Rees model,
independently of any regularity or homogeneous-piece comparison. -/
theorem coeff_mem_pow_succ (I : Ideal R) {p : reesAlgebra I}
    (hp : p ∈ AssociatedGraded.definingIdeal I) (n : ℕ) :
    p.1.coeff n ∈ I ^ (n + 1) := by
  let J : Ideal (reesAlgebra I) :=
    { carrier := {q | ∀ i, q.1.coeff i ∈ I ^ (i + 1)}
      zero_mem' := by
        intro i
        simp
      add_mem' := by
        intro p q hp hq i
        change (p.1 + q.1).coeff i ∈ I ^ (i + 1)
        rw [Polynomial.coeff_add]
        exact (I ^ (i + 1)).add_mem (hp i) (hq i)
      smul_mem' := by
        intro p q hq i
        change (p.1 * q.1).coeff i ∈ I ^ (i + 1)
        rw [Polynomial.coeff_mul]
        apply Ideal.sum_mem
        rintro ⟨j, k⟩ hjk
        have hdeg : j + (k + 1) = i + 1 := by
          have := Finset.mem_antidiagonal.mp hjk
          omega
        rw [← hdeg, pow_add]
        exact Ideal.mul_mem_mul (p.2 j) (hq k) }
  have hle : AssociatedGraded.definingIdeal I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr i
    change (Polynomial.C r).coeff i ∈ I ^ (i + 1)
    by_cases hi : i = 0
    · simpa [hi] using hr
    · simp [Polynomial.coeff_C, hi]
  exact hle hp n

/-- Polynomial evaluation in the degree-one classes of a family in `I`. -/
@[stacks 00NO "associated graded polynomial presentation map"]
noncomputable def map {I : Ideal R} (x : ι → I) :
    MvPolynomial ι (R ⧸ I) →ₐ[R ⧸ I] AssociatedGraded.ring I :=
  MvPolynomial.aeval fun i ↦ AssociatedGraded.degreeOne (x i)

/-- The presentation map sends each variable to its prescribed degree-one
class. -/
@[simp]
theorem map_X {I : Ideal R} (x : ι → I) (i : ι) :
    map x (MvPolynomial.X i) = AssociatedGraded.degreeOne (x i) := by
  simp [map]

/-- The presentation map agrees with the canonical quotient algebra map on
coefficients. -/
@[simp]
theorem map_C {I : Ideal R} (x : ι → I) (r : R ⧸ I) :
    map x (MvPolynomial.C r) =
      algebraMap (R ⧸ I) (AssociatedGraded.ring I) r := by
  simp [map]

/-- A family generating the ideal gives a surjective polynomial presentation of
the associated graded ring. -/
@[stacks 00NO, stacks 063H "associated graded presentation map surjective"]
theorem map_surjective {I : Ideal R} (x : ι → I)
    (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R))) :
    Function.Surjective (map x) := by
  let S : Subalgebra R (AssociatedGraded.ring I) :=
    (map x).range.restrictScalars R
  let T : Subalgebra R (Polynomial R) :=
    (S.comap (AssociatedGraded.quotientMap I)).map (reesAlgebra I).val
  have hgen : Ideal.span (Set.range fun i ↦ (x i : R)) ≤
      T.toSubmodule.comap (Polynomial.monomial 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Polynomial.monomial 1 (x i : R) ∈ T
    refine ⟨ReesAlgebra.Grading.degreeOne I (x i), ?_, rfl⟩
    change AssociatedGraded.degreeOne (x i) ∈ (map x).range
    exact ⟨MvPolynomial.X i, map_X x i⟩
  have hrees : reesAlgebra I ≤ T := by
    rw [← adjoin_monomial_eq_reesAlgebra I]
    apply Algebra.adjoin_le
    rintro _ ⟨r, hr, rfl⟩
    exact hgen (hI hr)
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := AssociatedGraded.definingIdeal I) y
  obtain ⟨q, hq, hqp⟩ := hrees p.2
  have hqp' : q = p := Subtype.ext hqp
  subst q
  exact hq

/-- A generating family gives a presentation without zero divisors whenever
its specified presentation map is injective and the coefficient quotient is
a domain. This is a proposition: no inverse map is selected. -/
theorem noZeroDivisors_of_map_injective {I : Ideal R} [IsDomain (R ⧸ I)]
    (x : ι → I) (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R)))
    (hinj : Function.Injective (map x)) : NoZeroDivisors (AssociatedGraded.ring I) := by
  constructor
  intro a b hab
  obtain ⟨p, rfl⟩ := map_surjective x hI a
  obtain ⟨q, rfl⟩ := map_surjective x hI b
  have hpq : p * q = 0 := hinj (by simpa only [map_mul, map_zero] using hab)
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hpq with hp | hq
  · left
    simp [hp]
  · right
    simp [hq]

/-- The dimension comparison needed to certify a specified polynomial
presentation. A nonzero kernel element would drop the dimension by at least
one. The lower bound on the target is an explicit, separate obligation. -/
theorem map_injective_of_dimension {I : Ideal R} [I.IsMaximal] {d : ℕ}
    (x : Fin d → I) (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R)))
    (hdim : (d : WithBot ℕ∞) ≤ ringKrullDim (AssociatedGraded.ring I)) :
    Function.Injective (map x) := by
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  apply (injective_iff_map_eq_zero (map x)).mpr
  intro p hp
  by_contra hne
  have hdrop := ringKrullDim_succ_le_of_surjective (map x).toRingHom
    (map_surjective x hI) (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hp
  have hpoly : ringKrullDim (MvPolynomial (Fin d) (R ⧸ I)) = d := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  rw [hpoly] at hdrop
  have hbad : (d : WithBot ℕ∞) + 1 ≤ d :=
    (add_le_add hdim (le_refl (1 : WithBot ℕ∞))).trans hdrop
  have hnat : d + 1 ≤ d := by exact_mod_cast hbad
  exact Nat.not_succ_le_self d hnat

/-- A preimage under the canonical presentation, chosen only from its proved
surjectivity. No injectivity or regularity certificate is used to select this
polynomial. -/
noncomputable def preimage {I : Ideal R} (x : ι → I)
    (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R))) :
    AssociatedGraded.ring I → MvPolynomial ι (R ⧸ I) :=
  Function.surjInv (map_surjective x hI)

/-- The selected polynomial evaluates to the given associated-graded element. -/
@[simp]
theorem map_preimage {I : Ideal R} (x : ι → I)
    (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R)))
    (y : AssociatedGraded.ring I) :
    map x (preimage x hI y) = y :=
  Function.surjInv_eq (map_surjective x hI) y

/-- For a generating family, bijectivity of the presentation map reduces to
injectivity. -/
theorem map_bijective_iff_injective {I : Ideal R} (x : ι → I)
    (hI : I ≤ Ideal.span (Set.range fun i ↦ (x i : R))) :
    Function.Bijective (map x) ↔ Function.Injective (map x) :=
  and_iff_left (map_surjective x hI)

end Ideal.AssociatedGraded.Presentation
