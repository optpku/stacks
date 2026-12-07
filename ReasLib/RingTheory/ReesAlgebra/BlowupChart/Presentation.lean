module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Quotient.Head
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Polynomial presentations of affine blowup charts

This leaf owns the quotient presentation associated to a distinguished center
element `a : I` and a family of remaining center generators.  The generic API
is independent of a finite tuple; `AffineBlowupChart.Presentation.Tuple` is
the ergonomic specialization for a family indexed by `Fin (r + 1)`.
-/

@[expose] public section

noncomputable section

universe u v

open MvPolynomial
open scoped AffineBlowupChart

namespace AffineBlowupChart.Presentation

variable {R : Type u} [CommRing R]
variable {ι : Type v}

/-! ## A distinguished generator and an arbitrary family -/

/-- The relation `a X i - x i` used in a polynomial presentation of the chart away from `a`. -/
@[stacks 0G8S "affine blowup chart presentation relation"]
def relation {I : Ideal R} (a : I) (x : ι → I) (i : ι) : MvPolynomial ι R :=
  C a.1 * X i - C (x i).1

/-- The ideal of presentation relations `a X i - x i`. -/
@[stacks 0G8S "affine blowup chart presentation relation ideal"]
def relationIdeal {I : Ideal R} (a : I) (x : ι → I) : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range (relation a x))

/-- Each displayed presentation relation belongs to the presentation relation ideal. -/
@[stacks 0G8S "affine blowup chart presentation relation membership"]
theorem relation_mem_relationIdeal {I : Ideal R} (a : I) (x : ι → I) (i : ι) :
    relation a x i ∈ relationIdeal a x := by
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The polynomial quotient defined by the relations `a X i = x i`. -/
@[stacks 0G8S "affine blowup chart presentation quotient"]
abbrev Quotient {I : Ideal R} (a : I) (x : ι → I) :=
  MvPolynomial ι R ⧸ relationIdeal a x

/-- The chart fraction corresponding to a member of the chosen generator family. -/
@[stacks 0G8S "affine blowup chart presentation generator"]
noncomputable def generator {I : Ideal R} (a : I) (x : ι → I) (i : ι) : R[I / a] :=
  AffineBlowupChart.basicFraction I a (x i)

/-- Polynomial evaluation at the chosen chart fractions. -/
@[stacks 0G8S "affine blowup chart presentation polynomial map"]
noncomputable def toChart {I : Ideal R} (a : I) (x : ι → I) :
    MvPolynomial ι R →ₐ[R] R[I / a] :=
  MvPolynomial.aeval (generator a x)

/-- Each presentation relation vanishes under `toChart`. -/
@[stacks 0G8S "affine blowup chart presentation relation vanishing"]
theorem relation_toChart {I : Ideal R} (a : I) (x : ι → I) (i : ι) :
    toChart a x (relation a x i) = 0 := by
  simp only [relation, toChart, generator, map_sub, map_mul, aeval_C, aeval_X]
  have hmap (r : R) : algebraMap R (R[I / a]) r =
      AffineBlowupChart.algebraMap I a r := by
    calc
      algebraMap R (R[I / a]) r = algebraMap R (R[I / a]) r * 1 := (mul_one _).symm
      _ = r • (1 : R[I / a]) := (Algebra.smul_def r 1).symm
      _ = AffineBlowupChart.algebraMap I a r * 1 :=
        AffineBlowupChart.algebraMap_smul_def I a r 1
      _ = AffineBlowupChart.algebraMap I a r := mul_one _
  rw [hmap, hmap, mul_comm, AffineBlowupChart.basicFraction_mul_parameter,
    sub_self]

/-- Every member of the presentation relation ideal vanishes under `toChart`. -/
@[stacks 0G8S "affine blowup chart presentation relation ideal vanishing"]
theorem toChart_eq_zero_of_mem_relationIdeal {I : Ideal R} (a : I) (x : ι → I)
    (p : MvPolynomial ι R) (hp : p ∈ relationIdeal a x) :
    toChart a x p = 0 := by
  apply (show relationIdeal a x ≤ RingHom.ker (toChart a x).toRingHom from ?_) hp
  rw [relationIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact relation_toChart a x i

/-- The canonical quotient map from the polynomial presentation to the affine blowup chart. -/
@[stacks 0G8S "affine blowup chart presentation map"]
noncomputable def map {I : Ideal R} (a : I) (x : ι → I) :
    Quotient a x →ₐ[R] R[I / a] :=
  Ideal.Quotient.liftₐ (relationIdeal a x) (toChart a x)
    (toChart_eq_zero_of_mem_relationIdeal a x)

/-- The presentation map on a polynomial quotient class is polynomial evaluation in the chart. -/
@[stacks 0G8S "affine blowup chart presentation map on quotient representatives", simp]
theorem map_mk {I : Ideal R} (a : I) (x : ι → I) (p : MvPolynomial ι R) :
    map a x (Ideal.Quotient.mk (relationIdeal a x) p) = toChart a x p := by
  simp [map]

/-- The presentation map preserves the canonical copy of the base ring. -/
@[stacks 0G8S "affine blowup chart presentation map on scalars", simp]
theorem map_algebraMap {I : Ideal R} (a : I) (x : ι → I) (r : R) :
    map a x (Ideal.Quotient.mk (relationIdeal a x) (MvPolynomial.C r)) =
      AffineBlowupChart.algebraMap I a r := by
  rw [map_mk]
  simp [toChart]
  have hmap : algebraMap R (R[I / a]) r = AffineBlowupChart.algebraMap I a r := by
    calc
      algebraMap R (R[I / a]) r = algebraMap R (R[I / a]) r * 1 := (mul_one _).symm
      _ = r • (1 : R[I / a]) := (Algebra.smul_def r 1).symm
      _ = AffineBlowupChart.algebraMap I a r * 1 :=
        AffineBlowupChart.algebraMap_smul_def I a r 1
      _ = AffineBlowupChart.algebraMap I a r := mul_one _
  rw [hmap]
  rfl

/-- The presentation map sends a variable class to its prescribed chart fraction. -/
@[stacks 0G8S "affine blowup chart presentation map on variables", simp]
theorem map_X {I : Ideal R} (a : I) (x : ι → I) (i : ι) :
    map a x (Ideal.Quotient.mk (relationIdeal a x) (X i)) = generator a x i := by
  rw [map_mk]
  simp [toChart]

/-- The basic fraction of the distinguished generator is one. -/
private theorem presentation_basicFraction_self {I : Ideal R} (a : I) :
    AffineBlowupChart.basicFraction I a a = 1 := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  rw [AffineBlowupChart.toLocalizationAway_basicFraction]
  simpa [AffineBlowupChart.denominator] using
    (Localization.mk_self (⟨a.1, Submonoid.mem_powers a.1⟩ : Submonoid.powers a.1))

private theorem presentation_basicFraction_zero {I : Ideal R} (a : I) :
    AffineBlowupChart.basicFraction I a (0 : I) = 0 := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  rw [AffineBlowupChart.toLocalizationAway_basicFraction]
  simpa using (Localization.mk_zero (AffineBlowupChart.denominator I a))

private theorem presentation_basicFraction_add {I : Ideal R} (a x y : I) :
    AffineBlowupChart.basicFraction I a (x + y) =
      AffineBlowupChart.basicFraction I a x + AffineBlowupChart.basicFraction I a y := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  simp only [AffineBlowupChart.toLocalizationAway_basicFraction]
  simpa [AffineBlowupChart.denominator] using
    (Localization.add_mk_self (x.1) (AffineBlowupChart.denominator I a) (y.1)).symm

private theorem presentation_basicFraction_smul {I : Ideal R} (a x : I) (c : R) :
    AffineBlowupChart.basicFraction I a (c • x) =
      AffineBlowupChart.algebraMap I a c * AffineBlowupChart.basicFraction I a x := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  simp only [AffineBlowupChart.toLocalizationAway_basicFraction, map_mul,
    AffineBlowupChart.toLocalizationAway_algebraMap]
  simpa [AffineBlowupChart.denominator, smul_eq_mul, Localization.mk_one_eq_algebraMap] using
    (Localization.mk_mul c x.1 (1 : Submonoid.powers a.1)
      (AffineBlowupChart.denominator I a)).symm

private theorem presentation_powerFraction_zero {I : Ideal R} (a : I) (r : ↥(I ^ 0)) :
    AffineBlowupChart.powerFraction I a 0 r =
      AffineBlowupChart.algebraMap I a r.1 := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  rw [AffineBlowupChart.toLocalizationAway_powerFraction,
    AffineBlowupChart.toLocalizationAway_algebraMap]
  convert (Localization.mk_one_eq_algebraMap r.1) using 1
  congr 1
  apply Subtype.ext
  simp

private theorem presentation_powerFraction_add {I : Ideal R} (a : I) (n : ℕ) (r s : ↥(I ^ n)) :
    AffineBlowupChart.powerFraction I a n (r + s) =
      AffineBlowupChart.powerFraction I a n r +
        AffineBlowupChart.powerFraction I a n s := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  simp only [map_add, AffineBlowupChart.toLocalizationAway_powerFraction,
    Localization.add_mk_self]
  rfl

private theorem presentation_powerFraction_mul_basic {I : Ideal R} (a : I) (n : ℕ) (r : ↥(I ^ n)) (x : I) :
    AffineBlowupChart.powerFraction I a (n+1)
      ⟨r.1 * x.1, by rw [pow_succ]; exact Ideal.mul_mem_mul r.2 x.2⟩ =
      AffineBlowupChart.powerFraction I a n r *
        AffineBlowupChart.basicFraction I a x := by
  apply AffineBlowupChart.toLocalizationAway_injective I a
  simp only [map_mul, AffineBlowupChart.toLocalizationAway_powerFraction,
    AffineBlowupChart.toLocalizationAway_basicFraction, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  simp [AffineBlowupChart.denominator, pow_succ]


private theorem presentation_basicFraction_preimage {I : Ideal R} (a : I) (x : ι → I)
    (hI : I ≤ Ideal.span (Set.insert a.1 (Set.range fun i : ι ↦ (x i : R))))
    (v : R) (hv : v ∈ I) :
    ∃ p : MvPolynomial ι R,
      toChart a x p = AffineBlowupChart.basicFraction I a ⟨v, hv⟩ := by
  let S : Set R := Set.insert a.1 (Set.range fun i : ι ↦ (x i : R))
  have hSI : S ≤ I := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact a.2
    · rcases Set.mem_range.mp hy with ⟨i, rfl⟩
      exact (x i).2
  have hSeq : Ideal.span S = I := le_antisymm (Ideal.span_le.mpr hSI) hI
  have hspan : v ∈ Ideal.span S := hI hv
  induction hspan using Submodule.span_induction with
  | mem y hy =>
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · have ha : (⟨a.1, hv⟩ : I) = a := Subtype.ext rfl
        rw [ha]
        refine ⟨1, ?_⟩
        simpa [toChart] using (presentation_basicFraction_self a).symm
      · rcases Set.mem_range.mp hy with ⟨i, rfl⟩
        refine ⟨X i, ?_⟩
        simp [toChart, generator]
  | zero =>
      have hz : (⟨0, hv⟩ : I) = 0 := Subtype.ext rfl
      rw [hz]
      refine ⟨0, ?_⟩
      simpa [toChart] using (presentation_basicFraction_zero a).symm
  | add y z hy hz iy iz =>
      have hyI : y ∈ I := hSeq ▸ hy
      have hzI : z ∈ I := hSeq ▸ hz
      obtain ⟨p, hp⟩ := iy hyI
      obtain ⟨q, hq⟩ := iz hzI
      refine ⟨p + q, ?_⟩
      rw [map_add, hp, hq]
      exact (presentation_basicFraction_add a ⟨y, hyI⟩ ⟨z, hzI⟩).symm
  | smul c y hy iy =>
      have hyI : y ∈ I := hSeq ▸ hy
      obtain ⟨p, hp⟩ := iy hyI
      refine ⟨C c * p, ?_⟩
      rw [map_mul, hp]
      have ht : toChart a x (C c) = algebraMap R (R[I / a]) c := by
        simp [toChart]
      rw [ht]
      have hmap : algebraMap R (R[I / a]) c = AffineBlowupChart.algebraMap I a c := by
        calc
          algebraMap R (R[I / a]) c = algebraMap R (R[I / a]) c * 1 := (mul_one _).symm
          _ = c • (1 : R[I / a]) := (Algebra.smul_def c 1).symm
          _ = AffineBlowupChart.algebraMap I a c * 1 :=
            AffineBlowupChart.algebraMap_smul_def I a c 1
          _ = AffineBlowupChart.algebraMap I a c := mul_one _
      rw [hmap]
      exact (presentation_basicFraction_smul a ⟨y, hyI⟩ c).symm


private theorem presentation_powerFraction_preimage {I : Ideal R} (a : I) (x : ι → I)
    (hI : I ≤ Ideal.span (Set.insert a.1 (Set.range fun i : ι ↦ (x i : R))))
    (n : ℕ) (r : ↥(I ^ n)) :
    ∃ p : MvPolynomial ι R,
      toChart a x p = AffineBlowupChart.powerFraction I a n r := by
  have hp : ∀ (n : ℕ) (v : R) (hv : v ∈ I ^ n),
      ∃ p : MvPolynomial ι R,
        toChart a x p = AffineBlowupChart.powerFraction I a n ⟨v, hv⟩ := by
    intro n
    induction n with
    | zero =>
        intro v hv
        refine ⟨C v, ?_⟩
        have hmap : algebraMap R (R[I / a]) v =
            AffineBlowupChart.algebraMap I a v := by
          calc
            algebraMap R (R[I / a]) v = algebraMap R (R[I / a]) v * 1 := (mul_one _).symm
            _ = v • (1 : R[I / a]) := (Algebra.smul_def v 1).symm
            _ = AffineBlowupChart.algebraMap I a v * 1 :=
              AffineBlowupChart.algebraMap_smul_def I a v 1
            _ = AffineBlowupChart.algebraMap I a v := mul_one _
        have ht : toChart a x (C v) = algebraMap R (R[I / a]) v := by
          simp [toChart]
        rw [ht, hmap]
        exact (presentation_powerFraction_zero a ⟨v, hv⟩).symm
    | succ n ih =>
        intro v hv
        rw [pow_succ] at hv
        refine Submodule.mul_induction_on' (C := fun v hmem =>
          ∃ p : MvPolynomial ι R,
            toChart a x p = AffineBlowupChart.powerFraction I a (n + 1) ⟨v, hmem⟩) ?_ ?_ hv
        · intro u hu w hw
          obtain ⟨p, hp⟩ := ih u hu
          obtain ⟨q, hq⟩ := presentation_basicFraction_preimage a x hI w hw
          refine ⟨p * q, ?_⟩
          rw [map_mul, hp, hq]
          exact (presentation_powerFraction_mul_basic a n ⟨u, hu⟩ ⟨w, hw⟩).symm
        · intro u v hu hv hpu hpv
          obtain ⟨p, hp⟩ := hpu
          obtain ⟨q, hq⟩ := hpv
          refine ⟨p + q, ?_⟩
          rw [map_add, hp, hq]
          exact (presentation_powerFraction_add a (n + 1) _ _).symm
  exact hp n r.1 r.2


/-- If `a` together with the chosen family generates the center, the presentation map is
surjective. -/
@[stacks 0G8S "affine blowup chart presentation map surjective"]
theorem map_surjective {I : Ideal R} (a : I) (x : ι → I)
    (hI : I ≤ Ideal.span (Set.insert a.1 (Set.range fun i : ι ↦ (x i : R)))) :
    Function.Surjective (map a x) := by
  intro z
  obtain ⟨n, p, hp, hz⟩ := HomogeneousLocalization.Away.mk_surjective
    (ReesAlgebra.Grading.grade I) (ReesAlgebra.Grading.degreeOne_mem I a) z
  have hp' : p ∈ ReesAlgebra.Grading.grade I n := by simpa using hp
  obtain ⟨r, hr⟩ := hp'
  have hmk :
      HomogeneousLocalization.Away.mk (ReesAlgebra.Grading.grade I)
          (ReesAlgebra.Grading.degreeOne_mem I a) n p hp =
        HomogeneousLocalization.Away.mk (ReesAlgebra.Grading.grade I)
          (ReesAlgebra.Grading.degreeOne_mem I a) n
          (ReesAlgebra.Grading.linear I n r)
          (by simpa [ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun] using
            ReesAlgebra.Grading.grade_monomial I n r) := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk]
    rw [hr]
  have hpow :
      HomogeneousLocalization.Away.mk (ReesAlgebra.Grading.grade I)
          (ReesAlgebra.Grading.degreeOne_mem I a) n
          (ReesAlgebra.Grading.linear I n r)
          (by simpa [ReesAlgebra.Grading.linear, ReesAlgebra.Grading.linearToFun] using
            ReesAlgebra.Grading.grade_monomial I n r) =
        AffineBlowupChart.powerFraction I a n r := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, AffineBlowupChart.powerFraction]
    congr 1
  obtain ⟨q, hq⟩ := presentation_powerFraction_preimage a x hI n r
  refine ⟨Ideal.Quotient.mk (relationIdeal a x) q, ?_⟩
  rw [map_mk, hq]
  exact hpow.symm.trans (hmk.symm.trans hz)

/-- Membership in the kernel of the presentation map is annihilation by a power of the
distinguished parameter. -/
@[stacks 0G8S "affine blowup chart presentation kernel power criterion"]
theorem map_ker_iff {I : Ideal R} (a : I) (x : ι → I) (z : Quotient a x) :
    z ∈ RingHom.ker (map a x).toRingHom ↔
      ∃ n : ℕ, (algebraMap R (Quotient a x) a.1) ^ n * z = 0 := sorry

/-- The kernel of the presentation map is the primary component of the principal parameter
ideal. -/
@[stacks 0G8S "affine blowup chart presentation primary-component kernel"]
theorem map_ker_eq_primaryComponent {I : Ideal R} (a : I) (x : ι → I) :
    RingHom.ker (map a x).toRingHom =
      (Ideal.span ({algebraMap R (Quotient a x) a.1} : Set (Quotient a x))).primaryComponent
        (Quotient a x) := by
  ext z
  rw [Ideal.primaryComponent_mem]
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := (map_ker_iff a x z).1 hz
    refine ⟨n, (Submodule.mem_torsionBySet_iff _ _).2 ?_⟩
    intro b
    have hbspan : (b : Quotient a x) ∈
        Ideal.span ({(algebraMap R (Quotient a x) a.1) ^ n} : Set (Quotient a x)) := by
      have hbpow : (b : Quotient a x) ∈
          (Ideal.span ({algebraMap R (Quotient a x) a.1} : Set (Quotient a x))) ^ n := b.2
      simpa only [Ideal.span_singleton_pow] using hbpow
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hbspan
    change (b : Quotient a x) * z = 0
    rw [hd, mul_comm ((algebraMap R (Quotient a x) a.1) ^ n) d, mul_assoc, hn, mul_zero]
  · rintro ⟨n, hn⟩
    apply (map_ker_iff a x z).2
    refine ⟨n, ?_⟩
    have hkill := (Submodule.mem_torsionBySet_iff _ _).1 hn
    simpa [Algebra.smul_def] using hkill
      ⟨algebraMap R (Quotient a x) a.1 ^ n,
        Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n⟩

/-! ## The finite tuple specialization -/

namespace Tuple

variable {r : ℕ} (f : Fin (r + 1) → R)

/-- The tail of a finite family, viewed in the ideal generated by the whole family. -/
@[stacks 0G8S "tail generators of a tuple affine blowup presentation"]
def tail : Fin r → Ideal.span (Set.range f) :=
  fun i ↦ ⟨f i.succ, Ideal.subset_span ⟨i.succ, rfl⟩⟩

/-- Coercing a tuple-tail generator recovers the corresponding successor entry. -/
@[stacks 0G8S "tuple affine blowup presentation tail coercion", simp]
theorem coe_tail (i : Fin r) : (tail f i : R) = f i.succ := rfl

/-- The quotient presentation attached to a finite family with its first entry distinguished. -/
@[stacks 0G8S "tuple affine blowup presentation quotient"]
abbrev Quotient :=
  AffineBlowupChart.Presentation.Quotient (Ideal.spanRangeFirst f) (tail f)

/-- The canonical map from the tuple presentation to its affine blowup chart. -/
@[stacks 0G8S "tuple affine blowup presentation map"]
noncomputable abbrev map : Quotient f →ₐ[R]
    @affineBlowupChart R _ (Ideal.span (Set.range f)) (Ideal.spanRangeFirst f) :=
  AffineBlowupChart.Presentation.map (Ideal.spanRangeFirst f) (tail f)

/-- The tuple presentation map is surjective because the first entry together with the tail is
the original family of generators. -/
@[stacks 0G8S "tuple affine blowup presentation map surjective"]
theorem map_surjective : Function.Surjective (map f) := by
  apply AffineBlowupChart.Presentation.map_surjective
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- Membership in the kernel of the tuple presentation map is annihilation by a power of its
first entry. -/
@[stacks 0G8S "tuple affine blowup presentation kernel power criterion"]
theorem map_ker_iff (z : Quotient f) :
    z ∈ RingHom.ker (map f).toRingHom ↔
      ∃ n : ℕ, (algebraMap R (Quotient f) (f 0)) ^ n * z = 0 := by
  exact AffineBlowupChart.Presentation.map_ker_iff (Ideal.spanRangeFirst f) (tail f) z

/-- The kernel of the tuple presentation map is the primary component of its first parameter. -/
@[stacks 0G8S "tuple affine blowup presentation primary-component kernel"]
theorem map_ker_eq_primaryComponent :
    RingHom.ker (map f).toRingHom =
      (Ideal.span ({algebraMap R (Quotient f) (f 0)} : Set (Quotient f))).primaryComponent
        (Quotient f) := by
  exact AffineBlowupChart.Presentation.map_ker_eq_primaryComponent
    (Ideal.spanRangeFirst f) (tail f)

end Tuple

end AffineBlowupChart.Presentation
