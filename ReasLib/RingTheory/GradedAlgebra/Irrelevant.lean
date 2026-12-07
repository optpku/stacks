module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import ReasLib.RingTheory.GradedAlgebra.DegreeZero
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The irrelevant ideal of a nonnegatively graded algebra

This file owns the reusable algebra around the irrelevant ideal.  Minimal-prime
homogeneity is stated independently of any base field.  Maximality and the
closed point are then exposed first from a field structure on the degree-zero
piece and second through the source-facing degree-zero equivalence.
-/

open scoped HomogeneousIdeal

universe u v w

namespace Ideal.IsHomogeneous

variable {S : Type v} {σ : Type w}
variable [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Lemma 10.57.8 (2), Stacks 00JU: a minimal prime over a homogeneous ideal is
homogeneous. -/
@[stacks 00JU "minimal primes over a homogeneous ideal"]
theorem minimalPrime {I p : Ideal S} (hI : I.IsHomogeneous 𝒜)
    (hp : p ∈ I.minimalPrimes) :
    p.IsHomogeneous 𝒜 := by
  have hle : I ≤ (p.homogeneousCore 𝒜).toIdeal := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono 𝒜 hp.le
  have heq : (p.homogeneousCore 𝒜).toIdeal = p :=
    le_antisymm (p.toIdeal_homogeneousCore_le 𝒜)
      (hp.2 ⟨hp.isPrime.homogeneousCore, hle⟩ (p.toIdeal_homogeneousCore_le 𝒜))
  rw [← heq]
  exact (p.homogeneousCore 𝒜).isHomogeneous

end Ideal.IsHomogeneous

namespace Ideal

variable {S : Type v} {σ : Type w}
variable [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Lemma 10.57.8 (1), Stacks 00JU: every minimal prime of a nonnegatively
graded commutative ring is homogeneous. -/
@[stacks 00JU "minimal primes of a graded ring"]
theorem isHomogeneous_of_mem_minimalPrimes {p : Ideal S}
    (hp : p ∈ minimalPrimes S) :
    p.IsHomogeneous 𝒜 :=
  (Ideal.IsHomogeneous.bot 𝒜).minimalPrime hp

end Ideal

namespace HomogeneousIdeal

section PositiveGenerators

variable {S : Type v} {σ : Type w}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {s : Set S}

/-- Positive-degree homogeneous elements span an ideal contained in the
irrelevant ideal. -/
@[stacks 07Z4 "positive homogeneous generators span inside the irrelevant ideal"]
theorem span_le_irrelevant
    (hs : ∀ ⦃x⦄, x ∈ s → ∃ n > 0, x ∈ 𝒜 n) :
    Ideal.span s ≤ 𝒜₊.toIdeal := by
  refine Ideal.span_le.mpr ?_
  intro x hx
  obtain ⟨n, hn, hxn⟩ := hs hx
  exact mem_irrelevant_of_mem 𝒜 hn hxn

/-- Positive-degree homogeneous elements generate the graded semiring over
its degree-zero part exactly when their ideal contains the irrelevant ideal. -/
@[stacks 07Z4 "algebra generators and containment of the irrelevant ideal"]
theorem adjoin_eq_top_iff_irrelevant_le_span
    (hs : ∀ ⦃x⦄, x ∈ s → ∃ n > 0, x ∈ 𝒜 n) :
    Algebra.adjoin (𝒜 0) s = ⊤ ↔ 𝒜₊.toIdeal ≤ Ideal.span s := by
  classical
  let B := Algebra.adjoin (𝒜 0) s
  constructor
  · intro htop x hx
    have hex : ∀ a ∈ Algebra.adjoin (𝒜 0) s,
        ∃ c : 𝒜 0, ∃ y ∈ Ideal.span s, a = (c : S) + y := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem a ha => exact ⟨0, a, Ideal.subset_span ha, by simp⟩
      | algebraMap c => exact ⟨c, 0, Ideal.zero_mem _, by simp⟩
      | add a b ha hb ia ib =>
        obtain ⟨c, y, hy, rfl⟩ := ia
        obtain ⟨d, z, hz, rfl⟩ := ib
        refine ⟨c + d, y + z, Ideal.add_mem _ hy hz, ?_⟩
        simp only [AddMemClass.coe_add]
        ac_rfl
      | mul a b ha hb ia ib =>
        obtain ⟨c, y, hy, rfl⟩ := ia
        obtain ⟨d, z, hz, rfl⟩ := ib
        refine ⟨c * d, (c : S) * z + y * (d : S) + y * z, ?_, ?_⟩
        · exact Ideal.add_mem _
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_right _ _ hy))
            (Ideal.mul_mem_left _ _ hz)
        · simp only [SetLike.GradeZero.coe_mul, add_mul, mul_add]
          ac_rfl
    obtain ⟨c, y, hy, heq⟩ := hex x (by rw [htop]; trivial)
    have hx0 : GradedRing.projZeroRingHom 𝒜 x = 0 := hx
    have hy0 : GradedRing.projZeroRingHom 𝒜 y = 0 := span_le_irrelevant hs hy
    have hc0 : (c : S) = 0 := by
      have h := congrArg (GradedRing.projZeroRingHom 𝒜) heq
      rw [map_add, hy0, add_zero, hx0] at h
      simpa only [GradedRing.projZeroRingHom_apply,
        DirectSum.decompose_of_mem_same 𝒜 c.2] using h.symm
    rw [heq, hc0, zero_add]
    exact hy
  · intro hgen
    have hhom : ∀ d (x : S), x ∈ 𝒜 d → x ∈ B := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro x hx
        by_cases hd : d = 0
        · subst d
          exact B.algebraMap_mem ⟨x, hx⟩
        have hxs : x ∈ Ideal.span s := hgen (mem_irrelevant_of_mem 𝒜 (Nat.pos_of_ne_zero hd) hx)
        have hproj : ∀ y ∈ Ideal.span s, ∀ b : S,
            (DirectSum.decompose 𝒜 (b * y) d : S) ∈ B := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            intro b
            obtain ⟨n, hn, hyn⟩ := hs hy
            by_cases hnd : n ≤ d
            · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hyn hnd]
              exact B.mul_mem
                (ih (d - n) (Nat.sub_lt (Nat.pos_of_ne_zero hd) hn) _ (SetLike.coe_mem _))
                (Algebra.subset_adjoin hy)
            · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hyn hnd]
              exact B.zero_mem
          | zero =>
            intro b
            simpa using B.zero_mem
          | add y z hy hz iy iz =>
            intro b
            simpa only [mul_add, DirectSum.decompose_add, DirectSum.add_apply,
              AddMemClass.coe_add] using B.add_mem (iy b) (iz b)
          | smul a y hy iy =>
            intro b
            simpa only [smul_eq_mul, mul_assoc] using iy (b * a)
        simpa only [one_mul, DirectSum.decompose_of_mem_same 𝒜 hx] using hproj x hxs 1
    apply top_unique
    intro x hx
    change x ∈ B
    exact DirectSum.Decomposition.inductionOn 𝒜 B.zero_mem
      (fun x => hhom _ x x.2) (fun _ _ hx hy => B.add_mem hx hy) x


/-- Positive-degree homogeneous elements generate the graded semiring over
its degree-zero part exactly when they generate the irrelevant ideal. -/
@[stacks 07Z4 "positive homogeneous generators of a graded semiring"]
theorem adjoin_eq_top_iff_span_eq_irrelevant
    (hs : ∀ ⦃x⦄, x ∈ s → ∃ n > 0, x ∈ 𝒜 n) :
    Algebra.adjoin (𝒜 0) s = ⊤ ↔ Ideal.span s = 𝒜₊.toIdeal := by
  rw [adjoin_eq_top_iff_irrelevant_le_span hs]
  exact ⟨fun h => le_antisymm (span_le_irrelevant hs) h, fun h => h.ge⟩

end PositiveGenerators

section IrrelevantBot

variable {S : Type v} {σ : Type w}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A positive-degree homogeneous element is zero when the irrelevant ideal is zero. -/
@[stacks 00K1 "positive graded piece vanishes with zero irrelevant ideal"]
theorem eq_zero_of_mem_of_irrelevant_eq_bot
    {d : ℕ} (hd : 0 < d) {x : S} (hx : x ∈ 𝒜 d)
    (hbot : 𝒜₊.toIdeal = ⊥) :
    x = 0 := by
  have hmem : x ∈ 𝒜₊.toIdeal := mem_irrelevant_of_mem 𝒜 hd hx
  rw [hbot] at hmem
  exact Ideal.mem_bot.mp hmem

end IrrelevantBot

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

/-- The irrelevant ideal is maximal when the degree-zero piece is a field. -/
@[stacks 00P6 "(1), irrelevant ideal maximality"]
theorem irrelevant_isMaximal (hzero : IsField (𝒜 0)) :
    𝒜₊.toIdeal.IsMaximal := by
  letI := hzero.toField
  have hker : 𝒜₊.toIdeal = RingHom.ker (GradedRing.projZeroRingHom' 𝒜) := by
    ext x
    change (GradedRing.projZeroRingHom 𝒜 x = 0) ↔
      GradedRing.projZeroRingHom' 𝒜 x = 0
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _ (GradedRing.projZeroRingHom'_surjective 𝒜)

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

/-- The source-facing maximality criterion obtained from an identification of
the degree-zero piece with the base field. -/
@[stacks 00P6 "(1), irrelevant ideal maximality"]
theorem irrelevant_isMaximal_of_degreeZeroEquiv
    (zeroEquiv : k ≃ₐ[k] 𝒜 0) :
    𝒜₊.toIdeal.IsMaximal :=
  irrelevant_isMaximal 𝒜 (zeroEquiv.symm.toMulEquiv.isField (Field.toIsField k))

/-- The closed point of `Spec(S)` defined by the irrelevant ideal.  Its ideal
is explicit; only the proof of maximality is deferred. -/
@[stacks 00P6 "irrelevant closed point"]
def irrelevantMaximalSpectrum (zeroEquiv : k ≃ₐ[k] 𝒜 0) :
    MaximalSpectrum S :=
  ⟨𝒜₊.toIdeal, irrelevant_isMaximal_of_degreeZeroEquiv 𝒜 zeroEquiv⟩

end DegreeZeroEquiv

end HomogeneousIdeal

namespace Ideal.IsHomogeneous

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {𝒜 : ℕ → Submodule R S} [GradedAlgebra 𝒜]

/-- Every proper homogeneous ideal is contained in the irrelevant ideal when
the degree-zero piece is a field. -/
@[stacks 00P6 "homogeneous ideals lie in the irrelevant ideal"]
theorem le_irrelevant {I : Ideal S} (hzero : IsField (𝒜 0))
    (hI : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤) :
    I ≤ 𝒜₊.toIdeal := by
  intro x hx
  rw [show (x ∈ 𝒜₊.toIdeal) ↔ (x ∈ 𝒜₊) from Iff.rfl, HomogeneousIdeal.mem_irrelevant_iff]
  by_contra hnonzero
  have hzmem : (DirectSum.decompose 𝒜 x 0 : S) ∈ I := hI 0 hx
  obtain ⟨y, hy⟩ := hzero.mul_inv_cancel
    (show DirectSum.decompose 𝒜 x 0 ≠ 0 from fun h => hnonzero (congrArg Subtype.val h))
  apply hne
  apply Ideal.eq_top_of_unit_mem I _ (y : S) hzmem
  simpa [mul_comm] using congrArg Subtype.val hy

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable {𝒜 : ℕ → Submodule k S} [GradedAlgebra 𝒜]

/-- A degree-zero equivalence gives the source-facing containment of every
proper homogeneous ideal in the irrelevant ideal. -/
@[stacks 00P6 "homogeneous ideals lie in the irrelevant ideal"]
theorem le_irrelevant_of_degreeZeroEquiv {I : Ideal S}
    (hI : I.IsHomogeneous 𝒜) (zeroEquiv : k ≃ₐ[k] 𝒜 0)
    (hne : I ≠ ⊤) :
    I ≤ 𝒜₊.toIdeal :=
  hI.le_irrelevant (zeroEquiv.symm.toMulEquiv.isField (Field.toIsField k)) hne

end DegreeZeroEquiv

end Ideal.IsHomogeneous

namespace HomogeneousIdeal

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

/-- Every minimal prime lies below the irrelevant ideal when the degree-zero
piece is a field. -/
@[stacks 00P6 "(2), minimal primes lie below the irrelevant ideal"]
theorem minimalPrime_le_irrelevant (hzero : IsField (𝒜 0))
    (p : minimalPrimes S) :
    p.1 ≤ 𝒜₊.toIdeal :=
  (Ideal.isHomogeneous_of_mem_minimalPrimes 𝒜 p.2).le_irrelevant hzero p.2.isPrime.ne_top

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

/-- Every minimal prime lies below the irrelevant ideal after identifying the
degree-zero piece with the base field. -/
@[stacks 00P6 "(2), minimal primes lie below the irrelevant ideal"]
theorem minimalPrime_le_irrelevant_of_degreeZeroEquiv
    (zeroEquiv : k ≃ₐ[k] 𝒜 0) (p : minimalPrimes S) :
    p.1 ≤ 𝒜₊.toIdeal :=
  minimalPrime_le_irrelevant 𝒜
    (zeroEquiv.symm.toMulEquiv.isField (Field.toIsField k)) p

end DegreeZeroEquiv

end HomogeneousIdeal
