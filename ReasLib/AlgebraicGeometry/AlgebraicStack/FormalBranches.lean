module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing.Existence
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Formal branches of an algebraic stack through a finite type point

The formal branches of an algebraic stack `X` through a finite type field-valued
point `x0` are the irreducible components of `Spec(ξ.base)` for any versal
formal object `ξ` of `X` at `x0`, identified across choices of `ξ` by the
homotopy-unique power-series object comparison of minimal primes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- A morphism of complete local `S`-algebras extends the minimal prime of an
irreducible component of `Spec(A)` to that of an irreducible component of
`Spec(A')` when the image of the corresponding minimal prime is the
corresponding minimal prime. -/
def ExtendsMinimalPrime {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier))
    (W : irreducibleComponents (PrimeSpectrum A'.carrier)) : Prop :=
  ∃ p : PrimeSpectrum A.carrier,
    p.asIdeal ∈ minimalPrimes A.carrier ∧
      closure ({p} : Set (PrimeSpectrum A.carrier)) = (Z : Set _) ∧
        ∃ q : PrimeSpectrum A'.carrier,
          q.asIdeal = Ideal.map φ.hom p.asIdeal ∧
            q.asIdeal ∈ minimalPrimes A'.carrier ∧
              closure ({q} : Set (PrimeSpectrum A'.carrier)) = (W : Set _)

/-- Extending a minimal prime unpacks to a pair of minimal primes, one the
image of the other, whose closures are the given irreducible components. -/
theorem extendsMinimalPrime_iff {A A' : CompleteLocalSAlgebra S}
    (φ : CompleteLocalSAlgebra.Hom A' A)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier))
    (W : irreducibleComponents (PrimeSpectrum A'.carrier)) :
    ExtendsMinimalPrime φ Z W ↔
      ∃ p : PrimeSpectrum A.carrier,
        p.asIdeal ∈ minimalPrimes A.carrier ∧
          closure ({p} : Set (PrimeSpectrum A.carrier)) = (Z : Set _) ∧
            ∃ q : PrimeSpectrum A'.carrier,
              q.asIdeal = Ideal.map φ.hom p.asIdeal ∧
                q.asIdeal ∈ minimalPrimes A'.carrier ∧
                  closure ({q} : Set (PrimeSpectrum A'.carrier)) =
                    (W : Set _) := Iff.rfl

/-- Morphisms of complete local `S`-algebras are formally homotopic when they
factor through a common power-series cylinder in the sense of formal homotopy. -/
def FormallyHomotopic {A B : CompleteLocalSAlgebra S}
    (φ ψ : CompleteLocalSAlgebra.Hom B A) : Prop :=
  ∃ (r : ℕ) (h : A.carrier →+* MvPowerSeries (Fin r) A.carrier)
    (k : MvPowerSeries (Fin r) A.carrier →+* B.carrier),
    IsLocalHom h ∧ IsLocalHom k ∧
      k.comp MvPowerSeries.C = φ.hom ∧
      k.comp h = ψ.hom ∧
        MvPowerSeries.constantCoeff.comp h = RingHom.id A.carrier

/-- Formal homotopy unpacks to a cylinder factorization through a finite-variable
power series ring. -/
theorem formallyHomotopic_iff {A B : CompleteLocalSAlgebra S}
    (φ ψ : CompleteLocalSAlgebra.Hom B A) :
    FormallyHomotopic φ ψ ↔
      ∃ (r : ℕ) (h : A.carrier →+* MvPowerSeries (Fin r) A.carrier)
        (k : MvPowerSeries (Fin r) A.carrier →+* B.carrier),
        IsLocalHom h ∧ IsLocalHom k ∧
          k.comp MvPowerSeries.C = φ.hom ∧
          k.comp h = ψ.hom ∧
            MvPowerSeries.constantCoeff.comp h = RingHom.id A.carrier := Iff.rfl

open MvPowerSeries in
/-- For a finitely generated coefficient ideal, extension consists of series vanishing modulo it. -/
private theorem map_C_eq_ker {R σ : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    Ideal.map (C : R →+* MvPowerSeries σ R) I =
      RingHom.ker (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk I)) := by
  classical
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change MvPowerSeries.map (Ideal.Quotient.mk I) (C a) = 0
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro f hf
    have hc : ∀ d, coeff d f ∈ I := by
      intro d
      have h := congrArg (coeff d) hf
      simpa only [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem] using h
    obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg R).mp inferInstance I
    have hspan : Ideal.span (Set.range (fun i : s => (i : R))) = I := by
      simpa only [Subtype.range_coe_subtype, Finset.setOf_mem] using hs
    have hc' (d) : ∃ c : s → R, ∑ i, c i * (i : R) = coeff d f := by
      apply Ideal.mem_span_range_iff_exists_fun.mp
      rw [hspan]
      exact hc d
    choose c hcs using hc'
    let g : s → MvPowerSeries σ R := fun i d => c d i
    have hf' : f = ∑ i : s, (i : R) • g i := by
      apply MvPowerSeries.ext
      intro d
      rw [map_sum]
      calc
        coeff d f = ∑ i : s, c d i * (i : R) := (hcs d).symm
        _ = ∑ i : s, coeff d ((i : R) • g i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_smul, coeff_apply]
          change c d i * (i : R) = (i : R) * c d i
          exact mul_comm _ _
    rw [hf']
    apply Ideal.sum_mem
    intro i hi
    rw [MvPowerSeries.smul_eq_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span i.property))

open MvPowerSeries in
/-- Extending a prime coefficient ideal yields the kernel of a map to a power-series domain. -/
private theorem map_C_prime {R σ : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [I.IsPrime] :
    (Ideal.map (C : R →+* MvPowerSeries σ R) I).IsPrime := by
  rw [map_C_eq_ker]
  letI : IsDomain (MvPowerSeries σ (R ⧸ I)) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _

/-- An extension of components is exactly extension of their vanishing ideals. -/
private theorem extends_iff {S : Scheme.{u}}
    {A A' : CompleteLocalSAlgebra S} (φ : CompleteLocalSAlgebra.Hom A' A)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier))
    (W : irreducibleComponents (PrimeSpectrum A'.carrier)) :
    ExtendsMinimalPrime φ Z W ↔
      PrimeSpectrum.vanishingIdeal (W : Set _) =
        (PrimeSpectrum.vanishingIdeal (Z : Set _)).map φ.hom := by
  have hclosure {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
      PrimeSpectrum.vanishingIdeal (closure ({p} : Set _)) = p.asIdeal := by
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      p.isPrime.isRadical.radical]
  constructor
  · rintro ⟨p, hp, hpZ, q, hq, hqmin, hqW⟩
    rw [← hpZ, ← hqW, hclosure p, hclosure q, hq]
  · intro h
    have hZ : PrimeSpectrum.vanishingIdeal (Z : Set (PrimeSpectrum A.carrier)) ∈
        minimalPrimes A.carrier := by
      apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
      simpa only [(isClosed_of_mem_irreducibleComponents _ Z.property).closure_eq]
        using Z.property
    have hW : PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum A'.carrier)) ∈
        minimalPrimes A'.carrier := by
      apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
      simpa only [(isClosed_of_mem_irreducibleComponents _ W.property).closure_eq]
        using W.property
    let p : PrimeSpectrum A.carrier :=
      ⟨PrimeSpectrum.vanishingIdeal (Z : Set (PrimeSpectrum A.carrier)), hZ.isPrime⟩
    let q : PrimeSpectrum A'.carrier :=
      ⟨PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum A'.carrier)), hW.isPrime⟩
    refine ⟨p, hZ, ?_, q, h, hW, ?_⟩
    · rw [PrimeSpectrum.closure_singleton]
      exact (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure
        (Z : Set (PrimeSpectrum A.carrier))).trans
          (isClosed_of_mem_irreducibleComponents _ Z.property).closure_eq
    · rw [PrimeSpectrum.closure_singleton]
      exact (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure
        (W : Set (PrimeSpectrum A'.carrier))).trans
          (isClosed_of_mem_irreducibleComponents _ W.property).closure_eq

open MvPowerSeries in
/-- A section of the constant term map sends a minimal prime into its coefficient extension. -/
private theorem map_section_le {R σ : Type*} [CommRing R] [IsNoetherianRing R]
    (h : R →+* MvPowerSeries σ R)
    (he : constantCoeff.comp h = RingHom.id R)
    (I : Ideal R) (hI : I ∈ minimalPrimes R) :
    I.map h ≤ I.map (C : R →+* MvPowerSeries σ R) := by
  have hc : constantCoeff.comp (C : R →+* MvPowerSeries σ R) = RingHom.id R := by
    ext a
    simp
  have hmap : (I.map (C : R →+* MvPowerSeries σ R)).map constantCoeff = I := by
    rw [Ideal.map_map, hc, Ideal.map_id]
  letI := hI.isPrime
  letI := map_C_prime (σ := σ) I
  apply Ideal.map_le_iff_le_comap.mpr
  apply hI.2 ⟨inferInstance, bot_le⟩
  intro a ha
  have ha' := Ideal.mem_map_of_mem constantCoeff
    (show h a ∈ I.map (C : R →+* MvPowerSeries σ R) from ha)
  rw [hmap] at ha'
  have haeq : constantCoeff (h a) = a := RingHom.congr_fun he a
  rw [haeq] at ha'
  exact ha'

/-- Formally homotopic maps extend a given minimal prime to the same ideal. -/
theorem FormallyHomotopic.extendsMinimalPrime_eq {A B : CompleteLocalSAlgebra S}
    {φ ψ : CompleteLocalSAlgebra.Hom B A} (h : FormallyHomotopic φ ψ)
    {Z : irreducibleComponents (PrimeSpectrum A.carrier)}
    {W W' : irreducibleComponents (PrimeSpectrum B.carrier)} :
    ExtendsMinimalPrime φ Z W → ExtendsMinimalPrime ψ Z W' → W = W' := by
  intro hφ hψ
  obtain ⟨r, h, k, _, _, hkC, hkh, he⟩ := h
  have hZ : PrimeSpectrum.vanishingIdeal (Z : Set (PrimeSpectrum A.carrier)) ∈ minimalPrimes A.carrier := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    simpa only [(isClosed_of_mem_irreducibleComponents _ Z.property).closure_eq]
      using Z.property
  have hW : PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum B.carrier)) ∈ minimalPrimes B.carrier := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    simpa only [(isClosed_of_mem_irreducibleComponents _ W.property).closure_eq]
      using W.property
  have hW' : PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum B.carrier)) ∈ minimalPrimes B.carrier := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    simpa only [(isClosed_of_mem_irreducibleComponents _ W'.property).closure_eq]
      using W'.property
  have hle : PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum B.carrier)) ≤
      PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum B.carrier)) := by
    rw [(extends_iff ψ Z W').mp hψ, (extends_iff φ Z W).mp hφ,
      ← hkh, ← hkC, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.map_mono (map_section_le h he _ hZ)
  have heq := le_antisymm (hW.2 ⟨hW'.isPrime, bot_le⟩ hle) hle
  apply Subtype.ext
  have heq := congrArg (fun I : Ideal B.carrier => PrimeSpectrum.zeroLocus (I : Set B.carrier)) heq
  simpa only [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    (isClosed_of_mem_irreducibleComponents _ W.property).closure_eq,
    (isClosed_of_mem_irreducibleComponents _ W'.property).closure_eq] using heq


variable {X : GroupoidsOver S} [hX : AlgebraicStack X] [hft : IsLocallyOfFiniteType X]

/-- A power-series morphism of complete local `S`-algebras is an object
comparison from `ξ` to `η` when it is the base of a morphism of formal
objects exhibiting `η` as the pushforward of this `ξ`. -/
def IsObjectComparison (ξ η : GroupoidsOver.FormalObject X)
    (φ : CompleteLocalSAlgebra.Hom η.base ξ.base) : Prop :=
  IsPowerSeriesExtension φ ∧
    ∃ f : GroupoidsOver.FormalObject.Hom η ξ, f.base.hom = φ.hom

/-- An object comparison is a power-series extension that is the base of a
morphism of formal objects from the pushforward to the original object. -/
theorem isObjectComparison_iff (ξ η : GroupoidsOver.FormalObject X)
    (φ : CompleteLocalSAlgebra.Hom η.base ξ.base) :
    IsObjectComparison ξ η φ ↔
      IsPowerSeriesExtension φ ∧
        ∃ f : GroupoidsOver.FormalObject.Hom η ξ, f.base.hom = φ.hom := Iff.rfl

/-- Irreducible components of the spectra of two formal objects are identified
when an object comparison in one direction or the other carries one minimal
prime onto the other. -/
def Identified (ξ η : GroupoidsOver.FormalObject X)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier))
    (W : irreducibleComponents (PrimeSpectrum η.base.carrier)) : Prop :=
  (∃ φ : CompleteLocalSAlgebra.Hom η.base ξ.base,
      IsObjectComparison ξ η φ ∧ ExtendsMinimalPrime φ Z W) ∨
    ∃ φ : CompleteLocalSAlgebra.Hom ξ.base η.base,
      IsObjectComparison η ξ φ ∧ ExtendsMinimalPrime φ W Z

/-- Identification of components is an object comparison in one direction or
the other carrying one minimal prime onto the other. -/
theorem identified_iff (ξ η : GroupoidsOver.FormalObject X)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier))
    (W : irreducibleComponents (PrimeSpectrum η.base.carrier)) :
    Identified ξ η Z W ↔
      (∃ φ : CompleteLocalSAlgebra.Hom η.base ξ.base,
          IsObjectComparison ξ η φ ∧ ExtendsMinimalPrime φ Z W) ∨
        ∃ φ : CompleteLocalSAlgebra.Hom ξ.base η.base,
          IsObjectComparison η ξ φ ∧ ExtendsMinimalPrime φ W Z := Iff.rfl

/-- The identity ring map is the coefficient inclusion for zero variables. -/
private theorem isPowerSeriesExtension_id (A : CompleteLocalSAlgebra S) :
    IsPowerSeriesExtension (CompleteLocalSAlgebra.Hom.id A) := by
  let e : A.carrier ≃+* MvPowerSeries (Fin 0) A.carrier :=
    RingEquiv.ofBijective MvPowerSeries.C
      ⟨MvPowerSeries.C_injective, MvPowerSeries.C_surjective⟩
  exact ⟨0, e, rfl⟩

/-- The identity comparison preserves every minimal-prime component. -/
private theorem extendsMinimalPrime_id (A : CompleteLocalSAlgebra S)
    (Z : irreducibleComponents (PrimeSpectrum A.carrier)) :
    ExtendsMinimalPrime (CompleteLocalSAlgebra.Hom.id A) Z Z := by
  have hZmem := (Set.ext_iff.mp
    (PrimeSpectrum.zeroLocus_minimalPrimes (R := A.carrier)) (Z : Set _)).mpr Z.property
  obtain ⟨p, hp, hZ⟩ := hZmem
  let q : PrimeSpectrum A.carrier := ⟨p, hp.1.1⟩
  have hq : closure ({q} : Set (PrimeSpectrum A.carrier)) = (Z : Set _) :=
    (PrimeSpectrum.closure_singleton q).trans hZ
  exact ⟨q, hp, hq, q, (Ideal.map_id p).symm, hp, hq⟩

/-- Identification of irreducible components is reflexive. -/
theorem Identified.refl (ξ : GroupoidsOver.FormalObject X)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) :
    Identified ξ ξ Z Z := by
  refine Or.inl ⟨CompleteLocalSAlgebra.Hom.id ξ.base, ?_, extendsMinimalPrime_id ξ.base Z⟩
  exact ⟨isPowerSeriesExtension_id ξ.base,
    GroupoidsOver.FormalObject.Hom.id ξ,
    congrArg CompleteLocalSAlgebra.Hom.hom (GroupoidsOver.FormalObject.Hom.id_base ξ)⟩

/-- Identification of irreducible components is symmetric. -/
theorem Identified.symm {ξ η : GroupoidsOver.FormalObject X}
    {Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)}
    {W : irreducibleComponents (PrimeSpectrum η.base.carrier)} :
    Identified ξ η Z W → Identified η ξ W Z := fun h => h.elim Or.inr Or.inl

variable (x0 : FieldValuedPoint X) [hx0 : AlgebraicGeometry.LocallyOfFiniteType x0.structureHom]

/-- A power-series comparison of marked formal objects preserves the specified residue isomorphisms. -/
def IsPointedObjectComparison (ξ η : GroupoidsOver.FormalObject X)
    (mξ : StageOneMarking x0 ξ) (mη : StageOneMarking x0 η)
    (φ : CompleteLocalSAlgebra.Hom η.base ξ.base) : Prop :=
  IsPowerSeriesExtension φ ∧
    ∃ f : GroupoidsOver.FormalObject.Hom η ξ,
      f.base.hom = φ.hom ∧ mη.iso.hom ≫ f.app 0 = mξ.iso.hom

/-- Two marked components are identified by a marking-preserving power-series comparison
in either direction that extends their minimal primes. -/
def PointedIdentified (ξ η : GroupoidsOver.FormalObject X)
    (mξ : StageOneMarking x0 ξ) (mη : StageOneMarking x0 η)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier))
    (W : irreducibleComponents (PrimeSpectrum η.base.carrier)) : Prop :=
  (∃ φ : CompleteLocalSAlgebra.Hom η.base ξ.base,
    IsPointedObjectComparison x0 ξ η mξ mη φ ∧ ExtendsMinimalPrime φ Z W) ∨
  ∃ φ : CompleteLocalSAlgebra.Hom ξ.base η.base,
    IsPointedObjectComparison x0 η ξ mη mξ φ ∧ ExtendsMinimalPrime φ W Z

include hX hft hx0 in
/-- Marked component identification is reflexive. -/
theorem PointedIdentified.refl (ξ : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) :
    PointedIdentified x0 ξ ξ mξ mξ Z Z := by
  refine Or.inl ⟨CompleteLocalSAlgebra.Hom.id ξ.base, ?_, extendsMinimalPrime_id ξ.base Z⟩
  exact ⟨isPowerSeriesExtension_id ξ.base,
    GroupoidsOver.FormalObject.Hom.id ξ,
    congrArg CompleteLocalSAlgebra.Hom.hom (GroupoidsOver.FormalObject.Hom.id_base ξ),
    Category.comp_id _⟩

/-- Marked component identification is symmetric. -/
theorem PointedIdentified.symm {ξ η : GroupoidsOver.FormalObject X}
    {mξ : StageOneMarking x0 ξ} {mη : StageOneMarking x0 η}
    {Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)}
    {W : irreducibleComponents (PrimeSpectrum η.base.carrier)} :
    PointedIdentified x0 ξ η mξ mη Z W → PointedIdentified x0 η ξ mη mξ W Z :=
  fun h => h.elim Or.inr Or.inl

/-- A prime-preserving extension with exact contraction bijects minimal primes. -/
private theorem minimalPrimes_map_of_prime {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T)
    (hc : ∀ I : Ideal R, (I.map f).comap f = I)
    (hp : ∀ I : Ideal R, I.IsPrime → (I.map f).IsPrime) :
    (∀ I ∈ minimalPrimes R, I.map f ∈ minimalPrimes T) ∧
    (∀ J ∈ minimalPrimes T,
      J.comap f ∈ minimalPrimes R ∧ (J.comap f).map f = J) := by
  have hmin (I : Ideal R) (hI : I ∈ minimalPrimes R) :
      I.map f ∈ minimalPrimes T := by
    refine ⟨⟨hp I hI.isPrime, bot_le⟩, ?_⟩
    intro J hJ hJI
    have hcomap : J.comap f ≤ I := by
      simpa only [hc] using Ideal.comap_mono (f := f) hJI
    have hle : I ≤ J.comap f := hI.2 ⟨hJ.1.comap f, bot_le⟩ hcomap
    exact Ideal.map_le_iff_le_comap.mpr hle
  refine ⟨hmin, ?_⟩
  intro J hJ
  letI := hJ.isPrime
  obtain ⟨I, hI, hIJ⟩ := Ideal.exists_minimalPrimes_le
    (I := (⊥ : Ideal R)) (J := J.comap f) bot_le
  have hmap : I.map f = J := by
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr hIJ)
    exact hJ.2 ⟨hp I hI.isPrime, bot_le⟩
      (Ideal.map_le_iff_le_comap.mpr hIJ)
  have hcomap : J.comap f = I := by rw [← hmap, hc]
  exact ⟨hcomap ▸ hI, by rw [hcomap, hmap]⟩

/-- Coefficient extension and contraction describe the minimal primes of a power-series extension. -/
private theorem powerSeries_minimalPrimes {S : Scheme.{u}}
    {A A' : CompleteLocalSAlgebra S} {φ : CompleteLocalSAlgebra.Hom A' A}
    (hφ : IsPowerSeriesExtension φ) :
    (∀ I ∈ minimalPrimes A.carrier, I.map φ.hom ∈ minimalPrimes A'.carrier) ∧
    (∀ J ∈ minimalPrimes A'.carrier,
      J.comap φ.hom ∈ minimalPrimes A.carrier ∧ (J.comap φ.hom).map φ.hom = J) ∧
    Function.Injective (Ideal.map φ.hom) := by
  obtain ⟨n, e, he⟩ := hφ
  let g := MvPowerSeries.constantCoeff.comp e.toRingHom
  have hg : g.comp φ.hom = RingHom.id A.carrier := by
    rw [RingHom.comp_assoc, he]
    ext a
    simp
  have hc (I : Ideal A.carrier) : (I.map φ.hom).comap φ.hom = I := by
    apply le_antisymm
    · intro a ha
      have h := Ideal.mem_map_of_mem g (show φ.hom a ∈ I.map φ.hom from ha)
      rw [Ideal.map_map, hg, Ideal.map_id] at h
      have ha : g (φ.hom a) = a := RingHom.congr_fun hg a
      rw [ha] at h
      exact h
    · exact Ideal.le_comap_map
  have hp (I : Ideal A.carrier) (hI : I.IsPrime) : (I.map φ.hom).IsPrime := by
    letI := hI
    have hmap : (I.map φ.hom).map e.toRingHom =
        I.map (MvPowerSeries.C : A.carrier →+* MvPowerSeries (Fin n) A.carrier) := by
      rw [Ideal.map_map, he]
    have heq : I.map φ.hom =
        (I.map (MvPowerSeries.C : A.carrier →+* MvPowerSeries (Fin n) A.carrier)).comap
          e.toRingHom := by
      rw [← hmap]
      exact (Ideal.comap_map_of_bijective (I := I.map φ.hom) e.toRingHom e.bijective).symm
    rw [heq]
    letI := map_C_prime (σ := Fin n) I
    infer_instance
  have hm := minimalPrimes_map_of_prime φ.hom hc hp
  refine ⟨hm.1, hm.2, ?_⟩
  intro I J hIJ
  have h := congrArg (Ideal.comap φ.hom) hIJ
  simpa only [hc] using h

/-- A finite-variable power-series extension gives a bijective correspondence of minimal-prime components. -/
theorem IsPowerSeriesExtension.existsUnique_extendsMinimalPrime
    {A A' : CompleteLocalSAlgebra S} {φ : CompleteLocalSAlgebra.Hom A' A}
    (hφ : IsPowerSeriesExtension φ) :
    (∀ Z : irreducibleComponents (PrimeSpectrum A.carrier),
      ∃! W : irreducibleComponents (PrimeSpectrum A'.carrier), ExtendsMinimalPrime φ Z W) ∧
    (∀ W : irreducibleComponents (PrimeSpectrum A'.carrier),
      ∃! Z : irreducibleComponents (PrimeSpectrum A.carrier), ExtendsMinimalPrime φ Z W) := by
  obtain ⟨hmin, hcomap, hinj⟩ := powerSeries_minimalPrimes hφ
  have hvan {R : Type u} [CommRing R] (Z : irreducibleComponents (PrimeSpectrum R)) :
      PrimeSpectrum.vanishingIdeal (Z : Set _) ∈ minimalPrimes R := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    simpa only [(isClosed_of_mem_irreducibleComponents _ Z.property).closure_eq]
      using Z.property
  have hcomp {R : Type u} [CommRing R] (I : Ideal R) (hI : I ∈ minimalPrimes R) :
      PrimeSpectrum.zeroLocus I ∈ irreducibleComponents (PrimeSpectrum R) := by
    rw [PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents,
      hI.isPrime.isRadical.radical]
    exact hI
  have hext {R : Type u} [CommRing R] (Z W : irreducibleComponents (PrimeSpectrum R))
      (h : PrimeSpectrum.vanishingIdeal (Z : Set (PrimeSpectrum R)) =
        PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum R))) : Z = W := by
    apply Subtype.ext
    have h := congrArg (fun I : Ideal R => PrimeSpectrum.zeroLocus (I : Set R)) h
    simpa only [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      (isClosed_of_mem_irreducibleComponents _ Z.property).closure_eq,
      (isClosed_of_mem_irreducibleComponents _ W.property).closure_eq] using h
  constructor
  · intro Z
    let I := (PrimeSpectrum.vanishingIdeal (Z : Set _)).map φ.hom
    have hI := hmin _ (hvan Z)
    let W : irreducibleComponents (PrimeSpectrum A'.carrier) := ⟨_, hcomp I hI⟩
    have hW : PrimeSpectrum.vanishingIdeal (W : Set _) = I := by
      exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I).trans
        hI.isPrime.isRadical.radical
    refine ⟨W, (extends_iff φ Z W).mpr hW, ?_⟩
    intro W' hW'
    exact hext W' W (((extends_iff φ Z W').mp hW').trans hW.symm)
  · intro W
    let I := (PrimeSpectrum.vanishingIdeal (W : Set _)).comap φ.hom
    obtain ⟨hI, hmap⟩ := hcomap _ (hvan W)
    let Z : irreducibleComponents (PrimeSpectrum A.carrier) := ⟨_, hcomp I hI⟩
    have hZ : PrimeSpectrum.vanishingIdeal (Z : Set _) = I := by
      exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I).trans
        hI.isPrime.isRadical.radical
    have hZW : ExtendsMinimalPrime φ Z W := by
      apply (extends_iff φ Z W).mpr
      rw [hZ]
      exact hmap.symm
    refine ⟨Z, hZW, ?_⟩
    intro Z' hZ'
    apply hext Z' Z
    apply hinj
    exact ((extends_iff φ Z' W).mp hZ').symm.trans ((extends_iff φ Z W).mp hZW)

include hX hft hx0 in
/-- Any two marked versal formal objects at a finite type point have a pointed
power-series comparison in one of the two directions. -/
theorem exists_pointedObjectComparison_or
    (ξ η : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] [GroupoidsOver.FormalObject.IsVersal η]
    (mξ : StageOneMarking x0 ξ) (mη : StageOneMarking x0 η) :
    (∃ φ : CompleteLocalSAlgebra.Hom η.base ξ.base,
      IsPointedObjectComparison x0 ξ η mξ mη φ) ∨
    (∃ φ : CompleteLocalSAlgebra.Hom ξ.base η.base,
      IsPointedObjectComparison x0 η ξ mη mξ φ) := sorry

include hX hft hx0 in
/-- Pointed comparisons of the same marked versal formal objects are formally homotopic. -/
theorem isObjectComparison_formallyHomotopic
    {ξ η : GroupoidsOver.FormalObject X}
    [GroupoidsOver.FormalObject.IsVersal ξ] [GroupoidsOver.FormalObject.IsVersal η]
    (mξ : StageOneMarking x0 ξ) (mη : StageOneMarking x0 η)
    {φ ψ : CompleteLocalSAlgebra.Hom η.base ξ.base}
    (hφ : IsPointedObjectComparison x0 ξ η mξ mη φ)
    (hψ : IsPointedObjectComparison x0 ξ η mξ mη ψ) :
    FormallyHomotopic φ ψ := sorry

include hX hft hx0 in
/-- Components of a fixed marked versal formal object are identified exactly when equal. -/
theorem identified_self_iff (ξ : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ)
    (Z W : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) :
    PointedIdentified x0 ξ ξ mξ mξ Z W ↔ Z = W := by
  have hid : IsPointedObjectComparison x0 ξ ξ mξ mξ
      (CompleteLocalSAlgebra.Hom.id ξ.base) :=
    ⟨isPowerSeriesExtension_id ξ.base, GroupoidsOver.FormalObject.Hom.id ξ,
      congrArg CompleteLocalSAlgebra.Hom.hom (GroupoidsOver.FormalObject.Hom.id_base ξ),
      Category.comp_id _⟩
  constructor
  · rintro (⟨φ, hφ, hZW⟩ | ⟨φ, hφ, hWZ⟩)
    · exact (isObjectComparison_formallyHomotopic x0 mξ mξ hid hφ).extendsMinimalPrime_eq
        (extendsMinimalPrime_id ξ.base Z) hZW
    · exact ((isObjectComparison_formallyHomotopic x0 mξ mξ hid hφ).extendsMinimalPrime_eq
        (extendsMinimalPrime_id ξ.base W) hWZ).symm
  · rintro rfl
    exact PointedIdentified.refl x0 ξ mξ Z

include hX hft hx0 in
/-- Pointed identification of marked versal components is transitive. -/
theorem PointedIdentified.trans {ξ η ζ : GroupoidsOver.FormalObject X}
    [GroupoidsOver.FormalObject.IsVersal ξ] [GroupoidsOver.FormalObject.IsVersal η]
    [GroupoidsOver.FormalObject.IsVersal ζ]
    {mξ : StageOneMarking x0 ξ} {mη : StageOneMarking x0 η} {mζ : StageOneMarking x0 ζ}
    {Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)}
    {W : irreducibleComponents (PrimeSpectrum η.base.carrier)}
    {Y : irreducibleComponents (PrimeSpectrum ζ.base.carrier)} :
    PointedIdentified x0 ξ η mξ mη Z W → PointedIdentified x0 η ζ mη mζ W Y →
      PointedIdentified x0 ξ ζ mξ mζ Z Y := sorry

namespace FormalBranches

/-- A branch representative consists of a versal formal object, an actual residue marking,
and an irreducible component of its base spectrum. -/
abbrev BranchRep {S : Scheme.{u}} [IsLocallyNoetherian S]
    {X : GroupoidsOver S} [AlgebraicStack X] [IsLocallyOfFiniteType X]
    (x0 : FieldValuedPoint X) [AlgebraicGeometry.LocallyOfFiniteType x0.structureHom] :
    Type (u + 1) :=
  (ξ : GroupoidsOver.FormalObject X) ×
    PSigma fun _ : GroupoidsOver.FormalObject.IsVersal ξ =>
      StageOneMarking x0 ξ × irreducibleComponents (PrimeSpectrum ξ.base.carrier)

/-- Pack a marked versal component as a branch representative. -/
def BranchRep.mk (ξ : GroupoidsOver.FormalObject X)
    [hversal : GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) : BranchRep x0 :=
  ⟨ξ, ⟨hversal, ⟨mξ, Z⟩⟩⟩

/-- Packing a representative preserves its formal object. -/
theorem BranchRep.mk_fst (ξ : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) :
    (BranchRep.mk x0 ξ mξ Z).1 = ξ := rfl

end FormalBranches

/-- Formal branches through a finite type field-valued point are marked versal
components modulo marking-preserving power-series comparisons. -/
def FormalBranches {S : Scheme.{u}} [IsLocallyNoetherian S]
    {X : GroupoidsOver S} [AlgebraicStack X] [IsLocallyOfFiniteType X]
    (x0 : FieldValuedPoint X) [AlgebraicGeometry.LocallyOfFiniteType x0.structureHom] :
    Type (u + 1) :=
  Quot fun (r r' : FormalBranches.BranchRep x0) =>
    PointedIdentified x0 r.1 r'.1 r.2.2.1 r'.2.2.1 r.2.2.2 r'.2.2.2

namespace FormalBranches

/-- Construct the formal branch of a marked versal component. -/
def mk (ξ : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier)) : FormalBranches x0 :=
  Quot.mk _ (BranchRep.mk x0 ξ mξ Z)

/-- Two marked versal components define the same branch exactly when pointed comparisons identify them. -/
theorem mk_eq_mk_iff {ξ η : GroupoidsOver.FormalObject X}
    [GroupoidsOver.FormalObject.IsVersal ξ] [GroupoidsOver.FormalObject.IsVersal η]
    (mξ : StageOneMarking x0 ξ) (mη : StageOneMarking x0 η)
    (Z : irreducibleComponents (PrimeSpectrum ξ.base.carrier))
    (W : irreducibleComponents (PrimeSpectrum η.base.carrier)) :
    mk x0 ξ mξ Z = mk x0 η mη W ↔ PointedIdentified x0 ξ η mξ mη Z W := by
  let r : BranchRep x0 → BranchRep x0 → Prop := fun a b =>
    PointedIdentified x0 a.1 b.1 a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2
  have he : Equivalence r := by
    constructor
    · intro a
      letI := a.2.1
      exact PointedIdentified.refl x0 a.1 a.2.2.1 a.2.2.2
    · intro a b h
      exact PointedIdentified.symm x0 h
    · intro a b c hab hbc
      letI := a.2.1
      letI := b.2.1
      letI := c.2.1
      exact PointedIdentified.trans x0 hab hbc
  exact he.quot_mk_eq_iff (BranchRep.mk x0 ξ mξ Z) (BranchRep.mk x0 η mη W)

/-- Every fixed marked versal formal object represents each formal branch by a unique component. -/
theorem spec (ξ : GroupoidsOver.FormalObject X)
    [GroupoidsOver.FormalObject.IsVersal ξ] (mξ : StageOneMarking x0 ξ) :
    Function.Surjective (mk x0 ξ mξ) ∧
      ∀ Z W, mk x0 ξ mξ Z = mk x0 ξ mξ W ↔ Z = W := by
  constructor
  · intro b
    refine Quot.inductionOn b ?_
    intro r
    letI := r.2.1
    rcases exists_pointedObjectComparison_or x0 ξ r.1 mξ r.2.2.1 with
      ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    · obtain ⟨Z, hZ, _⟩ := hφ.1.existsUnique_extendsMinimalPrime.2 r.2.2.2
      exact ⟨Z, (mk_eq_mk_iff x0 mξ r.2.2.1 Z r.2.2.2).mpr (Or.inl ⟨φ, hφ, hZ⟩)⟩
    · obtain ⟨Z, hZ, _⟩ := hφ.1.existsUnique_extendsMinimalPrime.1 r.2.2.2
      exact ⟨Z, (mk_eq_mk_iff x0 mξ r.2.2.1 Z r.2.2.2).mpr (Or.inr ⟨φ, hφ, hZ⟩)⟩
  · intro Z W
    exact (mk_eq_mk_iff x0 mξ mξ Z W).trans (identified_self_iff x0 ξ mξ Z W)

end FormalBranches

end AlgebraicGeometry.AlgebraicStack
