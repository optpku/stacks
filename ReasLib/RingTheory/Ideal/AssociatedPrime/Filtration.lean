module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.Ideal.AssociatedPrime.ExactSequence
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Quotient
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Support
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Prime Filtrations of Modules

A prime filtration is a finite relation series of submodules whose successive quotients are
linearly equivalent to prime quotients `R ⧸ p`.  The API below exposes its factors, support,
multiplicities, and associated-prime consequences without choosing an enumeration of the primes.
-/

universe u v w

open PrimeSpectrum RelSeries Submodule
open scoped BigOperators

namespace Module

section

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Lemma 10.62.1 (Tag 00L0): a prime filtration is a finite submodule series whose successive
quotients are prime quotients of the base ring. -/
@[stacks 00L0]
abbrev PrimeFiltration :=
  RelSeries {(N₁, N₂) : Submodule R M × Submodule R M |
    N₁.IsQuotientEquivQuotientPrime N₂}

end

/-- A module linearly equivalent to `R ⧸ p` has support `V(p)`. -/
theorem support_eq_zeroLocus_of_quotient_equiv
    {R : Type u} [CommRing R] {Q : Type w} [AddCommGroup Q] [Module R Q]
    {p : PrimeSpectrum R} (hQ : Nonempty (Q ≃ₗ[R] R ⧸ p.asIdeal)) :
    support R Q = zeroLocus p.asIdeal := by
  obtain ⟨e⟩ := hQ
  rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

namespace PrimeFiltration

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The `i`-th successive quotient of a prime filtration. -/
abbrev successiveQuotient (s : PrimeFiltration R M) (i : Fin s.length) :=
  (s i.succ) ⧸ (s i.castSucc).submoduleOf (s i.succ)

/-- The prime points occurring as successive quotients of a prime filtration. -/
def primeFactors (s : PrimeFiltration R M) : Set (PrimeSpectrum R) :=
  {p | ∃ i : Fin s.length,
      Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)}

/-- The number of stages of `s` whose quotient is linearly equivalent to `R ⧸ p`. -/
noncomputable def multiplicity (s : PrimeFiltration R M) (p : PrimeSpectrum R) : ℕ :=
  Set.ncard {i : Fin s.length |
    Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)}

/-- A module cannot be linearly equivalent to quotients by two distinct prime ideals. -/
theorem quotientPrime_unique {Q : Type w} [AddCommGroup Q] [Module R Q]
    {p q : PrimeSpectrum R}
    (hp : Nonempty (Q ≃ₗ[R] R ⧸ p.asIdeal))
    (hq : Nonempty (Q ≃ₗ[R] R ⧸ q.asIdeal)) :
    p = q := by
  obtain ⟨ep⟩ := hp
  obtain ⟨eq⟩ := hq
  apply PrimeSpectrum.ext
  calc
    p.asIdeal = Module.annihilator R (R ⧸ p.asIdeal) := by
      rw [Ideal.annihilator_quotient]
    _ = Module.annihilator R Q := ep.annihilator_eq.symm
    _ = Module.annihilator R (R ⧸ q.asIdeal) := eq.annihilator_eq
    _ = q.asIdeal := by rw [Ideal.annihilator_quotient]

/-- The stage after an old index of `s.snoc N` is the corresponding stage of `s`. -/
@[simp]
theorem snoc_castSucc_succ
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length) :
    s.snoc N hrel i.castSucc.succ = s i.succ :=
  (congrArg (s.snoc N hrel) (Fin.succ_castSucc i)).trans (RelSeries.snoc_castSucc _ _ _ _)

/-- The transport of a quotient `B ⧸ A` of submodules of `M` along equalities `A = A'` and
`B = B'`. -/
def _root_.Submodule.submoduleOfQuotEquivOfEq {A A' B B' : Submodule R M}
    (hA : A = A') (hB : B = B') :
    (B ⧸ A.submoduleOf B) ≃ₗ[R] (B' ⧸ A'.submoduleOf B') :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq B B' hB) (by subst hA hB; ext; simp)

/-- The transport `Submodule.submoduleOfQuotEquivOfEq` sends the class of `x` to the class of
`x`. -/
@[simp]
theorem _root_.Submodule.submoduleOfQuotEquivOfEq_mk {A A' B B' : Submodule R M}
    (hA : A = A') (hB : B = B') (x : B) :
    Submodule.submoduleOfQuotEquivOfEq hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq B B' hB x) := rfl

/-- Lemma 10.62.1 (Tag 00L0), filtration extension: earlier successive quotients are unchanged
when a final prime-quotient step is adjoined.  The equivalence is the identity transport along
the stage equalities of `RelSeries.snoc`. -/
def successiveQuotientSnocCastSuccEquiv
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length) :
    successiveQuotient (s.snoc N hrel) i.castSucc ≃ₗ[R] s.successiveQuotient i :=
  Submodule.submoduleOfQuotEquivOfEq (RelSeries.snoc_castSucc s N hrel i.castSucc)
    (snoc_castSucc_succ s hrel i)

/-- The earlier-stage transport of `s.snoc N` sends the class of `x` to the class of `x`. -/
@[simp]
theorem successiveQuotientSnocCastSuccEquiv_mk
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) (i : Fin s.length)
    (x : s.snoc N hrel i.castSucc.succ) :
    successiveQuotientSnocCastSuccEquiv s hrel i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (snoc_castSucc_succ s hrel i) x) := rfl

/-- The last successive quotient of `s.snoc N` is the newly adjoined quotient `N / s.last`,
via the identity transport along the stage equalities of `RelSeries.snoc`. -/
def successiveQuotientSnocLastEquiv
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) :
    successiveQuotient (s.snoc N hrel) (Fin.last s.length) ≃ₗ[R]
      (N ⧸ s.last.submoduleOf N) :=
  Submodule.submoduleOfQuotEquivOfEq (RelSeries.snoc_castSucc s N hrel (Fin.last _))
    (RelSeries.last_snoc' s N hrel)

/-- The last-stage transport of `s.snoc N` sends the class of `x` to the class of `x`. -/
@[simp]
theorem successiveQuotientSnocLastEquiv_mk
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N)
    (x : s.snoc N hrel (Fin.last s.length).succ) :
    successiveQuotientSnocLastEquiv s hrel (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (RelSeries.last_snoc' s N hrel) x) := rfl

/-- Prime factors already present in a filtration remain after adjoining one final step. -/
theorem primeFactors_subset_snoc
    (s : PrimeFiltration R M) {N : Submodule R M}
    (hrel : s.last.IsQuotientEquivQuotientPrime N) :
    s.primeFactors ⊆ primeFactors (s.snoc N hrel) := by
  rintro p ⟨i, hi⟩
  refine ⟨i.castSucc, ?_⟩
  obtain ⟨e⟩ := hi
  exact ⟨(successiveQuotientSnocCastSuccEquiv s hrel i).trans e⟩

/-- The prime quotient in the final `snoc` step is a factor of the extended filtration. -/
theorem mem_primeFactors_snoc_last
    (s : PrimeFiltration R M) {N : Submodule R M} {p : PrimeSpectrum R}
    (hle : s.last ≤ N)
    (hp : Nonempty ((N ⧸ s.last.submoduleOf N) ≃ₗ[R] R ⧸ p.asIdeal)) :
    p ∈ primeFactors (s.snoc N ⟨hle, p, hp⟩) := by
  refine ⟨Fin.last s.length, ?_⟩
  obtain ⟨e⟩ := hp
  exact ⟨(successiveQuotientSnocLastEquiv s ⟨hle, p, ⟨e⟩⟩).trans e⟩

/-- A prime occurs among the factors exactly when it has positive multiplicity. -/
@[simp]
theorem mem_primeFactors_iff_multiplicity_pos
    (s : PrimeFiltration R M) (p : PrimeSpectrum R) :
    p ∈ s.primeFactors ↔ 0 < s.multiplicity p := by
  unfold primeFactors multiplicity
  constructor
  · rintro ⟨i, hi⟩
    apply (Set.ncard_pos (s := {i : Fin s.length |
      Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)})).mpr
    exact ⟨i, hi⟩
  · intro h
    obtain ⟨i, hi⟩ :=
      (Set.ncard_pos (s := {i : Fin s.length |
        Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal)})).mp h
    exact ⟨i, hi⟩

/-- The final stage of a prime filtration starting at zero is finitely generated. -/
theorem fg_last (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) : s.last.FG := by
  revert hs₀
  induction s using RelSeries.inductionOn' with
  | singleton N =>
      intro hs₀
      have hN : N = ⊥ := by simpa using hs₀
      simpa only [RelSeries.last_singleton, hN] using (fg_bot : (⊥ : Submodule R M).FG)
  | snoc s N hrel ih =>
      intro hs₀
      rw [RelSeries.last_snoc]
      obtain ⟨x, _, hN⟩ := Submodule.isQuotientEquivQuotientPrime_iff.mp hrel
      rw [hN]
      exact (ih (by simpa using hs₀)).sup (fg_span_singleton x)

/-- A prime filtration starting at zero admits an enumeration of its factors whose zero loci
cover the support of its final stage. -/
theorem exists_factorPrimes (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) :
    ∃ p : Fin s.length → PrimeSpectrum R,
      (∀ i, Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ (p i).asIdeal)) ∧
      support R s.last = ⋃ i, zeroLocus (p i).asIdeal := by
  revert hs₀
  induction s using RelSeries.inductionOn' with
  | singleton N =>
      intro hs₀
      have hN : N = ⊥ := by simpa using hs₀
      subst N
      refine ⟨Fin.elim0, (fun i ↦ Fin.elim0 i), ?_⟩
      change support R (⊥ : Submodule R M) =
        ⋃ i : Fin 0, zeroLocus ((Fin.elim0 i : PrimeSpectrum R).asIdeal)
      simp [Module.support_eq_empty]
  | snoc s N hrel ih =>
      intro hs₀
      obtain ⟨p, hp, hs⟩ := ih (by simpa using hs₀)
      obtain ⟨hle, q, hq⟩ := hrel
      let p' : Fin (s.length + 1) → PrimeSpectrum R :=
        Fin.snoc (α := fun _ ↦ PrimeSpectrum R) p q
      have hp'_last : p' (Fin.last s.length) = q := Fin.snoc_last _ _
      have hp'_castSucc (i : Fin s.length) : p' i.castSucc = p i :=
        Fin.snoc_castSucc _ _ _
      refine ⟨p', ?_, ?_⟩
      · intro i
        refine Fin.lastCases (n := s.length)
          (motive := fun i ↦ Nonempty
            (successiveQuotient (s.snoc N ⟨hle, q, hq⟩) i ≃ₗ[R] R ⧸ (p' i).asIdeal))
          ?_ (fun j ↦ ?_) i
        · rw [hp'_last]
          exact hq.map (fun e ↦ (successiveQuotientSnocLastEquiv s ⟨hle, q, hq⟩).trans e)
        · rw [hp'_castSucc]
          exact (hp j).map (fun e ↦
              (successiveQuotientSnocCastSuccEquiv s ⟨hle, q, hq⟩ j).trans e)
      · have hsup : support R N = support R s.last ∪
            support R (N ⧸ s.last.submoduleOf N) := by
          rw [Module.support_of_exact
            (LinearMap.exact_subtype_mkQ (s.last.submoduleOf N))
            (Submodule.injective_subtype (s.last.submoduleOf N))
            (Submodule.mkQ_surjective (s.last.submoduleOf N)),
            (Submodule.submoduleOfEquivOfLe hle).support_eq]
        rw [RelSeries.last_snoc, hsup, hs,
          support_eq_zeroLocus_of_quotient_equiv hq]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | hi)
          · exact ⟨i.castSucc, by simpa only [hp'_castSucc, hp'_last] using hi⟩
          · exact ⟨Fin.last s.length, by simpa only [hp'_last] using hi⟩
        · rintro ⟨i, hi⟩
          refine Fin.lastCases (n := s.length)
            (fun hi ↦ Or.inr ?_) (fun j hi ↦ Or.inl ?_) i hi
          · simpa only [hp'_last] using hi
          · exact ⟨j, by simpa only [hp'_castSucc, hp'_last] using hi⟩

/-- Lemma 10.62.2: the support of a module is the union of the zero loci of the prime factors in
any prime filtration from `0` to the whole module. -/
@[stacks 00L4]
theorem support_eq_iUnion_zeroLocus
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤) :
    support R M = ⋃ p : s.primeFactors, zeroLocus p.1.asIdeal := by
  obtain ⟨p, hp, hs⟩ := s.exists_factorPrimes hs₀
  have hlast : support R s.last = support R M := by
    rw [hs_top]
    exact Submodule.topEquiv.support_eq
  rw [← hlast, hs]
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨p i, i, hp i⟩, hi⟩
  · rintro ⟨⟨r, i, hi⟩, hq⟩
    have hr : r = p i := quotientPrime_unique hi (hp i)
    exact ⟨i, hr ▸ hq⟩

/-- Every factor in a prime filtration from `0` to `M` belongs to `support R M`. -/
theorem primeFactors_subset_support
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤) :
    s.primeFactors ⊆ support R M := by
  intro p hp
  rw [s.support_eq_iUnion_zeroLocus hs₀ hs_top]
  exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, fun _ hx ↦ hx⟩

/-- Any enumeration realizing the successive quotients has range equal to the intrinsic factor
set. -/
theorem primeFactors_eq_range
    (s : PrimeFiltration R M) (p : Fin s.length → PrimeSpectrum R)
    (hp : ∀ i, Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ (p i).asIdeal)) :
    s.primeFactors = Set.range p := by
  ext q
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (quotientPrime_unique hi (hp i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, hp i⟩

/-- Lemma 10.62.5 (1): the minimal prime factors of a filtration are exactly the minimal points
of the module support. -/
@[stacks 00L7 "(1)"]
theorem minimal_primeFactor_iff_minimal_support
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤)
    (p : PrimeSpectrum R) :
    Minimal (· ∈ s.primeFactors) p ↔ Minimal (· ∈ support R M) p := by
  have hsubset := s.primeFactors_subset_support hs₀ hs_top
  have hcover : ∀ q ∈ support R M, ∃ r ∈ s.primeFactors, r ≤ q := by
    intro q hq
    rw [s.support_eq_iUnion_zeroLocus hs₀ hs_top] at hq
    obtain ⟨⟨r, hr⟩, hrq⟩ := Set.mem_iUnion.mp hq
    exact ⟨r, hr, hrq⟩
  constructor
  · intro hp
    refine ⟨hsubset hp.prop, ?_⟩
    intro q hq hqp
    obtain ⟨r, hr, hrq⟩ := hcover q hq
    exact (hp.le_of_le hr (hrq.trans hqp)).trans hrq
  · intro hp
    obtain ⟨r, hr, hrp⟩ := hcover p hp.prop
    have hr_eq : r = p := le_antisymm hrp (hp.le_of_le (hsubset hr) hrp)
    exact ⟨hr_eq ▸ hr, fun q hq hqp ↦ hp.le_of_le (hsubset hq) hqp⟩

/-- Stacks `02CE`: for a prime filtration of a module over a Noetherian ring, its minimal prime
factors are exactly the minimal associated-prime points. -/
@[stacks 02CE "minimal filtration factors and associated-prime points"]
theorem minimal_primeFactor_iff_minimal_associatedPrimePoints [IsNoetherianRing R]
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤)
    (p : PrimeSpectrum R) :
    Minimal (· ∈ s.primeFactors) p ↔
      Minimal (· ∈ PrimeSpectrum.asIdeal ⁻¹' associatedPrimes R M) p := by
  have hfg : (⊤ : Submodule R M).FG := hs_top ▸ s.fg_last hs₀
  letI : Module.Finite R M := Module.Finite.of_fg_top hfg
  rw [s.minimal_primeFactor_iff_minimal_support hs₀ hs_top p]
  have hmin (q : PrimeSpectrum R) :
      Minimal (· ∈ support R M) q ↔
        q.asIdeal ∈ (Module.annihilator R M).minimalPrimes := by
    constructor
    · intro hq
      refine ⟨⟨q.isPrime, Module.annihilator_le_of_mem_support hq.prop⟩, ?_⟩
      intro r hr hrq
      exact hq.le_of_le
        (show (⟨r, hr.1⟩ : PrimeSpectrum R) ∈ support R M from
          Module.mem_support_iff_of_finite.mpr hr.2) hrq
    · intro hq
      refine ⟨Module.mem_support_iff_of_finite.mpr hq.le, ?_⟩
      intro r hr hrq
      exact hq.2 ⟨r.isPrime, Module.annihilator_le_of_mem_support hr⟩ hrq
  constructor
  · intro hp
    refine ⟨Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M
      ((hmin p).mp hp), ?_⟩
    intro q hq hqp
    exact hp.le_of_le (associatedPrimes.subset_support R M hq) hqp
  · intro hp
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
      (Module.annihilator_le_of_mem_support (associatedPrimes.subset_support R M hp.prop))
    let q' : PrimeSpectrum R := ⟨q, hq.isPrime⟩
    have hqAss : q' ∈ PrimeSpectrum.asIdeal ⁻¹' associatedPrimes R M :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M hq
    have heq : q' = p := le_antisymm hqp (hp.le_of_le hqAss hqp)
    exact heq ▸ (hmin q').mpr hq

/-- Stacks `02CE`: the minimal factors of a prime filtration are equivalently the minimal
exact-associated-prime points. -/
@[stacks 02CE "minimal filtration factors and exact-associated-prime points"]
theorem minimal_primeFactor_iff_minimal_exactAssociatedPrimePoints [IsNoetherianRing R]
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤)
    (p : PrimeSpectrum R) :
    Minimal (· ∈ s.primeFactors) p ↔
      Minimal (· ∈ PrimeSpectrum.asIdeal ⁻¹' associatedPrimesOfModule R M) p := by
  rw [associatedPrimesOfModule_eq_associatedPrimes]
  exact s.minimal_primeFactor_iff_minimal_associatedPrimePoints hs₀ hs_top p

/-- A linear equivalence preserves length after localization at any submonoid. -/
theorem length_localized_eq_of_equiv {Q : Type w} [AddCommGroup Q] [Module R Q]
    (S : Submonoid R) (e : M ≃ₗ[R] Q) :
    Module.length (Localization S) (LocalizedModule S M) =
      Module.length (Localization S) (LocalizedModule S Q) :=
  (IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S M)
    (LocalizedModule.mkLinearMap S Q) (Localization S) e).length_eq

/-- Localizing `R / p` at `p` gives the simple residue-field module, of length one. -/
theorem localized_prime_quotient_length (p : PrimeSpectrum R) :
    Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal (R ⧸ p.asIdeal)) = 1 := by
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  let f := p.asIdeal.toLocalizedQuotient' Rₚ S (Algebra.linearMap R Rₚ)
  let e := (IsLocalizedModule.iso S f).extendScalarsOfIsLocalization S Rₚ
  rw [e.length_eq]
  have hmap : p.asIdeal.localized' Rₚ S (Algebra.linearMap R Rₚ) =
      IsLocalRing.maximalIdeal Rₚ := by
    rw [Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal]
  rw [hmap]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_isCoatom.mpr (inferInstance :
    (IsLocalRing.maximalIdeal Rₚ).IsMaximal).out

/-- The length of the localized final stage is the sum of the localized successive-quotient
lengths. -/
theorem length_localized_last_eq_sum (s : Module.PrimeFiltration R M) (hs₀ : s.head = ⊥)
    (p : PrimeSpectrum R) :
    Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal s.last) =
      ∑ i : Fin s.length, Module.length (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal (s.successiveQuotient i)) := by
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  revert hs₀
  induction s using RelSeries.inductionOn' with
  | singleton N =>
      intro hs₀
      have hN : N = ⊥ := by simpa using hs₀
      subst N
      change Module.length Rₚ (LocalizedModule S (⊥ : Submodule R M)) =
        ∑ i : Fin 0, _
      simp [Module.length_eq_zero]
  | snoc s N hrel ih =>
      intro hs₀
      let A := s.last.submoduleOf N
      have hadd := Module.length_eq_add_of_exact
        (LocalizedModule.map S A.subtype) (LocalizedModule.map S A.mkQ)
        (LocalizedModule.map_injective S _ (Submodule.injective_subtype A))
        (LocalizedModule.map_surjective S _ (Submodule.mkQ_surjective A))
        (LocalizedModule.map_exact S A.subtype A.mkQ (LinearMap.exact_subtype_mkQ A))
      rw [RelSeries.last_snoc]
      change Module.length Rₚ (LocalizedModule S N) = _
      rw [hadd, length_localized_eq_of_equiv S (Submodule.submoduleOfEquivOfLe hrel.1),
        ih (by simpa using hs₀)]
      change _ = ∑ i : Fin (s.length + 1), _
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact (length_localized_eq_of_equiv S
          (successiveQuotientSnocCastSuccEquiv s hrel i)).symm
      · exact (length_localized_eq_of_equiv S
          (successiveQuotientSnocLastEquiv s hrel)).symm


/-- Lemma 10.62.5 (2): the multiplicity of a minimal factor equals the length of the localized
module at that prime. -/
@[stacks 00L7 "(2)"]
theorem multiplicity_eq_length
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤)
    (p : PrimeSpectrum R) (hp : Minimal (· ∈ s.primeFactors) p) :
    (s.multiplicity p : ℕ∞) =
      Module.length (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal M) := by
  classical
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  have hfactor (i : Fin s.length) :
      Module.length Rₚ (LocalizedModule S (s.successiveQuotient i)) =
        if Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal) then 1 else 0 := by
    obtain ⟨_, q, hq⟩ := s.step i
    have hqfactor : q ∈ s.primeFactors := ⟨i, hq⟩
    by_cases hqp : q = p
    · subst q
      rw [if_pos hq]
      obtain ⟨e⟩ := hq
      exact (length_localized_eq_of_equiv S e).trans (localized_prime_quotient_length p)
    · have hnot : ¬Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ p.asIdeal) :=
        fun h ↦ hqp (quotientPrime_unique hq h)
      rw [if_neg hnot]
      have hnotSupp : p ∉ Module.support R (s.successiveQuotient i) := by
        rw [Module.support_eq_zeroLocus_of_quotient_equiv hq]
        intro hle
        exact hqp (le_antisymm hle (hp.le_of_le hqfactor hle))
      letI := Module.notMem_support_iff.mp hnotSupp
      exact Module.length_eq_zero
  let e : s.last ≃ₗ[R] M :=
    (LinearEquiv.ofEq s.last ⊤ hs_top).trans Submodule.topEquiv
  rw [← length_localized_eq_of_equiv S e, length_localized_last_eq_sum s hs₀ p]
  unfold multiplicity
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_congr rfl (fun i _ ↦ (hfactor i).symm)

/-- Exact associated primes of the final stage of a prime filtration come from its prime
factors. -/
theorem associatedPrimesOfLast_subset_primeFactors
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) :
    associatedPrimesOfModule R s.last ⊆
      PrimeSpectrum.asIdeal '' s.primeFactors := by
  revert hs₀
  induction s using RelSeries.inductionOn' with
  | singleton N =>
      intro hs₀ q hq
      have hN : N = ⊥ := by simpa using hs₀
      subst N
      change Ideal.IsAssociatedToModule R (⊥ : Submodule R M) q at hq
      obtain ⟨hqPrime, x, hx⟩ := hq
      have hx_zero : x = 0 := Subsingleton.elim _ _
      exact (hqPrime.ne_top (by rw [hx, hx_zero, Ideal.torsionOf_zero])).elim
  | snoc s N hrel ih =>
      intro hs₀ q hq
      obtain ⟨hle, p, ⟨e⟩⟩ := hrel
      rw [RelSeries.last_snoc] at hq
      have hsubset := associatedPrimesOfModule.subset_union_of_exact
        (Submodule.injective_subtype (s.last.submoduleOf N))
        (LinearMap.exact_subtype_mkQ (s.last.submoduleOf N))
      rcases hsubset hq with hq | hq
      · rw [(Submodule.submoduleOfEquivOfLe hle).associatedPrimesOfModule_eq] at hq
        obtain ⟨r, hr, rfl⟩ := ih (by simpa using hs₀) hq
        exact ⟨r, primeFactors_subset_snoc s ⟨hle, p, ⟨e⟩⟩ hr, rfl⟩
      · rw [e.associatedPrimesOfModule_eq,
          associatedPrimesOfModule.quotient_prime_eq_singleton, Set.mem_singleton_iff] at hq
        subst q
        exact ⟨p, mem_primeFactors_snoc_last s hle ⟨e⟩, rfl⟩

/-- Exact associated-prime points of `M` lie among the factors of any prime filtration from
`0` to `M`. -/
theorem associatedPrimePoints_subset_primeFactors
    (s : PrimeFiltration R M) (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤) :
    PrimeSpectrum.asIdeal ⁻¹' associatedPrimesOfModule R M ⊆
      s.primeFactors := by
  intro p hp
  have hlast : associatedPrimesOfModule R M = associatedPrimesOfModule R s.last := by
    rw [hs_top]
    exact Submodule.topEquiv.associatedPrimesOfModule_eq.symm
  rw [Set.mem_preimage, hlast] at hp
  obtain ⟨q, hq, hpq⟩ := s.associatedPrimesOfLast_subset_primeFactors hs₀ hp
  exact PrimeSpectrum.ext hpq ▸ hq

/-- Lemma 10.63.4: exact associated primes of `M` occur in every chosen enumeration of the
factors of a prime filtration from `0` to `M`. -/
@[stacks 00LB]
theorem associatedPrimesOfModule_subset_range
    (s : PrimeFiltration R M) (p : Fin s.length → PrimeSpectrum R)
    (hp : ∀ i, Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ (p i).asIdeal))
    (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤) :
    associatedPrimesOfModule R M ⊆ PrimeSpectrum.asIdeal '' Set.range p := by
  intro q hq
  have hqPrime : q.IsPrime := hq.1
  have hmem := s.associatedPrimePoints_subset_primeFactors hs₀ hs_top
    (show (⟨q, hqPrime⟩ : PrimeSpectrum R) ∈
      PrimeSpectrum.asIdeal ⁻¹' associatedPrimesOfModule R M from hq)
  rw [s.primeFactors_eq_range p hp] at hmem
  exact ⟨⟨q, hqPrime⟩, hmem, rfl⟩

/-- Over a Noetherian ring, mathlib's associated primes occur in every enumeration of the factors
of a prime filtration from `0` to `M`. -/
theorem associatedPrimes_subset_range [IsNoetherianRing R]
    (s : PrimeFiltration R M) (p : Fin s.length → PrimeSpectrum R)
    (hp : ∀ i, Nonempty (s.successiveQuotient i ≃ₗ[R] R ⧸ (p i).asIdeal))
    (hs₀ : s.head = ⊥) (hs_top : s.last = ⊤) :
    associatedPrimes R M ⊆ PrimeSpectrum.asIdeal '' Set.range p := by
  rw [← associatedPrimesOfModule_eq_associatedPrimes]
  exact s.associatedPrimesOfModule_subset_range p hp hs₀ hs_top

end

end PrimeFiltration

end Module
