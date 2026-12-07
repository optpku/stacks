module

public import ReasLib.RingTheory.RingHom.PowerImage.Integral
public import ReasLib.RingTheory.RingHom.PowerImage.BaseChange
public import ReasLib.RingTheory.RingHom.Spectrum.BaseChange
public import ReasLib.RingTheory.RingHom.Subintegral
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectral consequences of power-image generation

@stack 0EUH

This leaf owns the residue-field and prime-spectrum consequences of positive
coprime power-image conditions. It deliberately contains no chapter imports;
source entries should only package these owners with their textbook labels.
-/

@[expose] public section

open PrimeSpectrum

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace PowerImage.Pair

/-- Two positive coprime power-image generators make every induced residue-field map bijective. -/
theorem residueField_map_bijective
    {f : R →+* S} {m n : ℕ} (hgen : Pair.IsGenerated f m n)
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (q : PrimeSpectrum S) :
    Function.Bijective
      (Ideal.ResidueField.map (comap f q).asIdeal q.asIdeal f rfl) := by
  let φ := Ideal.ResidueField.map (comap f q).asIdeal q.asIdeal f rfl
  let a := algebraMap S q.asIdeal.ResidueField
  have ha : ∀ x : S, a x ∈ φ.fieldRange := by
    have hle : Subring.closure ((f.range : Set S) ∪ Pair.generators f m n) ≤
        φ.fieldRange.toSubring.comap a := by
      apply Subring.closure_le.mpr
      rintro x (hx | hx)
      · obtain ⟨r, rfl⟩ := hx
        exact ⟨algebraMap R (comap f q).asIdeal.ResidueField r,
          Ideal.ResidueField.map_algebraMap _ _ _ _ r⟩
      · obtain ⟨hxm, hxn⟩ := (Pair.mem_generators_iff f m n).mp hx
        apply PowerImage.Field.mem_fieldRange_of_coprime_powers φ hm hn hcop
        · obtain ⟨r, hr⟩ := hxm
          refine ⟨algebraMap R (comap f q).asIdeal.ResidueField r, ?_⟩
          simpa only [φ, a, Ideal.ResidueField.map_algebraMap, hr, map_pow] using
            (map_pow a x m)
        · obtain ⟨r, hr⟩ := hxn
          refine ⟨algebraMap R (comap f q).asIdeal.ResidueField r, ?_⟩
          simpa only [φ, a, Ideal.ResidueField.map_algebraMap, hr, map_pow] using
            (map_pow a x n)
    rw [hgen] at hle
    exact fun x => hle (Subring.mem_top x)
  refine ⟨φ.injective, fun z => ?_⟩
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (S ⧸ q.asIdeal) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact φ.fieldRange.div_mem (ha x) (ha y)

/-- Two positive coprime power-image generators give bijective maps on all target residue fields. -/
theorem mapsBijective
    {f : R →+* S} {m n : ℕ} (hgen : Pair.IsGenerated f m n)
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ResidueField.MapsBijective f := by
  exact fun q => residueField_map_bijective hgen hm hn hcop q

/-- Two positive coprime power-image generators make the map on prime spectra injective. -/
theorem comap_injective
    {f : R →+* S} {m n : ℕ} (hgen : Pair.IsGenerated f m n)
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Function.Injective (comap f) := by
  intro q₁ q₂ h
  let p := comap f q₁
  have hp : p.asIdeal = Ideal.comap f q₂.asIdeal := congrArg PrimeSpectrum.asIdeal h
  let φ₁ := Ideal.ResidueField.map p.asIdeal q₁.asIdeal f rfl
  let φ₂ := Ideal.ResidueField.map p.asIdeal q₂.asIdeal f hp
  have hbij (p' : PrimeSpectrum R) (hp' : p' = comap f q₂) :
      Function.Bijective (Ideal.ResidueField.map p'.asIdeal q₂.asIdeal f
        (congrArg PrimeSpectrum.asIdeal hp')) := by
    subst p'
    exact residueField_map_bijective hgen hm hn hcop q₂
  have h₂ : Function.Bijective φ₂ := hbij p h
  let e₁ := RingEquiv.ofBijective φ₁ (residueField_map_bijective hgen hm hn hcop q₁)
  let e₂ := RingEquiv.ofBijective φ₂ h₂
  let a₁ := e₁.symm.toRingHom.comp (algebraMap S q₁.asIdeal.ResidueField)
  let a₂ := e₂.symm.toRingHom.comp (algebraMap S q₂.asIdeal.ResidueField)
  have hc₁ (r : R) : a₁ (f r) = algebraMap R p.asIdeal.ResidueField r := by
    apply e₁.injective
    change e₁ (e₁.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    exact (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
  have hc₂ (r : R) : a₂ (f r) = algebraMap R p.asIdeal.ResidueField r := by
    apply e₂.injective
    change e₂ (e₂.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    exact (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
  have heq : a₁ = a₂ := by
    apply RingHom.eq_of_eqOn_set_dense hgen
    rintro x (hx | hx)
    · obtain ⟨r, rfl⟩ := hx
      exact (hc₁ r).trans (hc₂ r).symm
    · obtain ⟨hxm, hxn⟩ := (Pair.mem_generators_iff f m n).mp hx
      apply PowerImage.Field.eq_of_coprime_powers hm hn hcop
      · obtain ⟨r, hr⟩ := hxm
        rw [← map_pow, ← map_pow, ← hr, hc₁, hc₂]
      · obtain ⟨r, hr⟩ := hxn
        rw [← map_pow, ← map_pow, ← hr, hc₁, hc₂]
  apply PrimeSpectrum.ext
  ext x
  have hz₁ : a₁ x = 0 ↔ x ∈ q₁.asIdeal := by
    change e₁.symm (algebraMap S q₁.asIdeal.ResidueField x) = 0 ↔ _
    rw [e₁.symm.map_eq_zero_iff, Ideal.algebraMap_residueField_eq_zero]
  have hz₂ : a₂ x = 0 ↔ x ∈ q₂.asIdeal := by
    change e₂.symm (algebraMap S q₂.asIdeal.ResidueField x) = 0 ↔ _
    rw [e₂.symm.map_eq_zero_iff, Ideal.algebraMap_residueField_eq_zero]
  rw [← hz₁, ← hz₂, heq]

/-- A locally nilpotent-kernel two-power-image map with positive coprime exponents induces a
homeomorphism on prime spectra. -/
theorem isHomeomorph_comap
    {f : R →+* S} {m n : ℕ} (hgen : Pair.IsGenerated f m n)
    (hker : (RingHom.ker f).IsLocallyNilpotent)
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    IsHomeomorph (comap f) := by
  have hclosed := PrimeSpectrum.isClosedMap_comap_of_isIntegral f
    (Pair.isIntegral hgen (Or.inl hm))
  have hdense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr hker
  have hsurj : Function.Surjective (comap f) := by
    have hrange := hclosed.isClosed_range
    rw [← Set.range_eq_univ, ← hdense.closure_range, hrange.closure_eq]
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_comap f, hclosed, comap_injective hgen hm hn hcop, hsurj⟩

/-- A positive coprime two-power-image map with locally nilpotent kernel is subintegral. -/
theorem isSubintegral
    {f : R →+* S} {m n : ℕ} (hgen : Pair.IsGenerated f m n)
    (hker : (RingHom.ker f).IsLocallyNilpotent)
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    f.IsSubintegral := by
  exact ⟨Pair.isIntegral hgen (Or.inl hm),
    (isHomeomorph_comap hgen hker hm hn hcop).bijective,
    mapsBijective hgen hm hn hcop⟩

end PowerImage.Pair

namespace PowerImage.SquareCube

/-- Square/cube power-image generation makes every induced residue-field map bijective. -/
@[stacks 0EUH]
theorem residueField_map_bijective
    {f : R →+* S} (hgen : SquareCube.IsGenerated f)
    (q : PrimeSpectrum S) :
    Function.Bijective
      (Ideal.ResidueField.map (comap f q).asIdeal q.asIdeal f rfl) := by
  exact Pair.residueField_map_bijective hgen (by decide) (by decide) (by decide) q

/-- Square/cube power-image generation gives the bundled residue-field property. -/
@[stacks 0EUH]
theorem mapsBijective
    {f : R →+* S} (hgen : SquareCube.IsGenerated f) :
    ResidueField.MapsBijective f := by
  exact Pair.mapsBijective hgen (by decide) (by decide) (by decide)

/-- Square/cube power-image generation makes the map on prime spectra injective. -/
@[stacks 0EUH]
theorem comap_injective
    {f : R →+* S} (hgen : SquareCube.IsGenerated f) :
    Function.Injective (comap f) := by
  exact Pair.comap_injective hgen (by decide) (by decide) (by decide)

/-- A locally nilpotent-kernel square/cube power-image map induces a homeomorphism on spectra. -/
@[stacks 0EUH]
theorem isHomeomorph_comap
    {f : R →+* S} (hgen : SquareCube.IsGenerated f)
    (hker : (RingHom.ker f).IsLocallyNilpotent) :
    IsHomeomorph (comap f) := by
  exact Pair.isHomeomorph_comap hgen hker (by decide) (by decide) (by decide)

/-- A square/cube power-image map with locally nilpotent kernel is subintegral. -/
@[stacks 0EUH]
theorem isSubintegral
    {f : R →+* S} (hgen : SquareCube.IsGenerated f)
    (hker : (RingHom.ker f).IsLocallyNilpotent) :
    f.IsSubintegral := by
  exact Pair.isSubintegral hgen hker (by decide) (by decide) (by decide)

namespace BaseChange

/-- The kernel of a square/cube power-image map remains locally nilpotent after an arbitrary
tensor-product base change. -/
@[stacks 0EUH "locally nilpotent kernel after arbitrary base change"]
theorem ker_isLocallyNilpotent
    {R' : Type w} [CommRing R'] (f : R →+* S) (g : R →+* R')
    (hgen : SquareCube.IsGenerated f)
    (hker : (RingHom.ker f).IsLocallyNilpotent) :
    (RingHom.ker (f.baseChange g)).IsLocallyNilpotent := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R R' := g.toAlgebra
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f.baseChange g)).mp
  apply Function.Surjective.denseRange
  exact PrimeSpectrum.comap_surjective_baseChange
    (SquareCube.isHomeomorph_comap hgen hker).surjective

/-- A square/cube power-image map with locally nilpotent kernel remains subintegral after an
arbitrary tensor-product base change. -/
@[stacks 0EUH "subintegrality after arbitrary base change"]
theorem isSubintegral
    {R' : Type w} [CommRing R'] (f : R →+* S) (g : R →+* R')
    (hgen : SquareCube.IsGenerated f)
    (hker : (RingHom.ker f).IsLocallyNilpotent) :
    (f.baseChange g).IsSubintegral := by
  exact SquareCube.isSubintegral (BaseChange.isGenerated f g hgen)
    (ker_isLocallyNilpotent f g hgen hker)

end BaseChange

end PowerImage.SquareCube

end RingHom
