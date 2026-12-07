module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Specializing localizations of affine locally closed strata

For a commutative ring `A`, an element `f : A`, and an ideal `I`, the standard
locally closed set `D(f) ∩ V(I)` has global sections `(A ⧸ I)_f`.  The
multiplicative set of elements of `A` that become units there yields the
`A`-algebra of points specializing to that stratum.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]

/-- The standard locally closed subset `D(f) ∩ V(I)` of `PrimeSpectrum A`. -/
def basicLocallyClosed (f : A) (I : Ideal A) : Set (PrimeSpectrum A) :=
  (basicOpen f : Set (PrimeSpectrum A)) ∩ zeroLocus (I : Set A)

/-- Membership in `D(f) ∩ V(I)`: `f` is nonvanishing and `I` is contained in
the prime. -/
theorem mem_basicLocallyClosed {f : A} {I : Ideal A} {p : PrimeSpectrum A} :
    p ∈ basicLocallyClosed f I ↔ f ∉ p.asIdeal ∧ I ≤ p.asIdeal :=
  by simp [basicLocallyClosed, mem_zeroLocus]

/-- Each standard locally closed subset `D(f) ∩ V(I)` is locally closed. -/
theorem isLocallyClosed_basicLocallyClosed (f : A) (I : Ideal A) :
    IsLocallyClosed (basicLocallyClosed f I) :=
  by
    apply IsLocallyClosed.inter
    · exact (isOpen_basicOpen.isLocallyClosed)
    · exact (isClosed_zeroLocus (I : Set A)).isLocallyClosed

/-- The set of points of `PrimeSpectrum A` that specialize to a point of `Z`. -/
def specializesTo (Z : Set (PrimeSpectrum A)) : Set (PrimeSpectrum A) :=
  {p | ∃ q ∈ Z, p ⤳ q}

/-- Membership in the set of points specializing to `Z`. -/
theorem mem_specializesTo {Z : Set (PrimeSpectrum A)} {p : PrimeSpectrum A} :
    p ∈ specializesTo Z ↔ ∃ q ∈ Z, p ⤳ q :=
  by rfl

end PrimeSpectrum

namespace Localization

variable {A : Type u} [CommRing A]

/-- The canonical map `A →+* (A ⧸ I)_f` through the quotient `A ⧸ I`. -/
def toAwayQuotient (f : A) (I : Ideal A) :
    A →+* Localization.Away (Ideal.Quotient.mk I f) :=
  (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))).comp
    (Ideal.Quotient.mk I)

/-- `toAwayQuotient` evaluates as the composite of `Ideal.Quotient.mk` with the
algebra map into `(A ⧸ I)_f`. -/
theorem toAwayQuotient_apply (f : A) (I : Ideal A) (a : A) :
    toAwayQuotient f I a =
      algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))
        (Ideal.Quotient.mk I a) :=
  rfl

/-- `toAwayQuotient` is the composite of `Ideal.Quotient.mk I` with the algebra
map of `Localization.Away (Ideal.Quotient.mk I f)`. -/
theorem toAwayQuotient_comp (f : A) (I : Ideal A) :
    toAwayQuotient f I =
      (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))).comp
        (Ideal.Quotient.mk I) :=
  rfl

/-- The multiplicative set of elements of `A` that become units in
`(A ⧸ I)_f`. -/
def specializingSubmonoid (f : A) (I : Ideal A) : Submonoid A :=
  Submonoid.comap (toAwayQuotient f I)
    (IsUnit.submonoid (Localization.Away (Ideal.Quotient.mk I f)))

/-- Membership in the specializing multiplicative set is invertibility on
`(A ⧸ I)_f`. -/
theorem mem_specializingSubmonoid_iff (f : A) (I : Ideal A) {a : A} :
    a ∈ specializingSubmonoid f I ↔ IsUnit (toAwayQuotient f I a) :=
  Iff.rfl

/-- An element of `A` lies in the specializing multiplicative set if and only
if `D(f) ∩ V(I)` is contained in `D(a)`. -/
theorem mem_specializingSubmonoid_iff_subset_basicOpen (f : A) (I : Ideal A)
    {a : A} :
    a ∈ specializingSubmonoid f I ↔
      PrimeSpectrum.basicLocallyClosed f I ⊆ PrimeSpectrum.basicOpen a :=
  by
    rw [mem_specializingSubmonoid_iff]
    change IsUnit ((algebraMap (A ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I f))) (Ideal.Quotient.mk I a)) ↔ _
    rw [← PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
      (R := A ⧸ I) (S := Localization.Away (Ideal.Quotient.mk I f))
      (f := Ideal.Quotient.mk I f) (g := Ideal.Quotient.mk I a)]
    symm
    let e := Ideal.primeSpectrumQuotientOrderIsoZeroLocus I
    have mem_iff (q : PrimeSpectrum (A ⧸ I)) (x : A) :
        x ∉ (e q).1.asIdeal ↔ Ideal.Quotient.mk I x ∉ q.asIdeal := by
      rfl
    constructor
    · intro h (q : PrimeSpectrum (A ⧸ I)) hq
      let pz := e q
      have hp : (pz : PrimeSpectrum A) ∈ PrimeSpectrum.basicLocallyClosed f I := by
        refine ⟨?_, pz.property⟩
        exact (mem_iff q f).2 hq
      have ha := h hp
      exact (mem_iff q a).1 ha
    · intro h (p : PrimeSpectrum A) hp
      let q := e.symm ⟨p, hp.2⟩
      have hqf : q ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I f) := by
        apply (mem_iff q f).1
        rw [show e q = ⟨p, hp.2⟩ by simp [q]]
        exact hp.1
      have hqa := h hqf
      change a ∉ p.asIdeal
      have hmem : a ∉ (e q).1.asIdeal := (mem_iff q a).2 hqa
      simpa [q] using hmem

/-- The `A`-algebra of points specializing to `D(f) ∩ V(I)`, as the
localization of `A` at `specializingSubmonoid f I`. -/
abbrev specializing (f : A) (I : Ideal A) : Type u :=
  Localization (specializingSubmonoid f I)

/-- The specializing multiplicative set, and hence `specializing f I`, depends
only on the underlying locally closed subset `D(f) ∩ V(I)`. -/
theorem specializingSubmonoid_eq_of_basicLocallyClosed_eq {f g : A}
    {I J : Ideal A} (h : PrimeSpectrum.basicLocallyClosed f I =
      PrimeSpectrum.basicLocallyClosed g J) :
    specializingSubmonoid f I = specializingSubmonoid g J :=
  by
    ext a
    rw [mem_specializingSubmonoid_iff_subset_basicOpen,
      mem_specializingSubmonoid_iff_subset_basicOpen, h]

namespace Specializing

/-- The canonical surjection `specializing f I →+* (A ⧸ I)_f` induced by
`toAwayQuotient`. -/
noncomputable def toAwayQuotient (f : A) (I : Ideal A) :
    specializing f I →+* Localization.Away (Ideal.Quotient.mk I f) :=
  IsLocalization.lift (M := specializingSubmonoid f I)
    (g := Localization.toAwayQuotient f I) fun y ↦
      (IsUnit.mem_submonoid_iff _).mp (Submonoid.mem_comap.mp y.property)

/-- The canonical surjection from `specializing f I` extends
`Localization.toAwayQuotient`. -/
theorem toAwayQuotient_comp (f : A) (I : Ideal A) :
    (toAwayQuotient f I).comp (algebraMap A (specializing f I)) =
      Localization.toAwayQuotient f I :=
  by
    apply IsLocalization.lift_comp

/-- The canonical map `specializing f I →+* (A ⧸ I)_f` is surjective. -/
theorem toAwayQuotient_surjective (f : A) (I : Ideal A) :
    Function.Surjective (toAwayQuotient f I) :=
  by
    change Function.Surjective (IsLocalization.lift (M := specializingSubmonoid f I)
      (g := Localization.toAwayQuotient f I) _)
    rw [IsLocalization.lift_surjective_iff]
    intro v
    obtain ⟨a, m, hv⟩ := IsLocalization.exists_mk'_eq
      (Submonoid.powers (Ideal.Quotient.mk I f)) v
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨n, hn⟩ := m.property
    let m' : Submonoid.powers (Ideal.Quotient.mk I f) :=
      ⟨(Ideal.Quotient.mk I f) ^ n, ⟨n, rfl⟩⟩
    have hm : m = m' := Subtype.ext hn.symm
    let y : specializingSubmonoid f I := ⟨f ^ n, by
      rw [mem_specializingSubmonoid_iff]
      simpa [Localization.toAwayQuotient_apply, map_pow] using
        (IsLocalization.Away.algebraMap_pow_isUnit (R := A ⧸ I)
          (S := Localization.Away (Ideal.Quotient.mk I f)) (Ideal.Quotient.mk I f) n)⟩
    refine ⟨(a₀, y), ?_⟩
    rw [← hv, hm, ← ha₀]
    simp only [y, Subtype.coe_mk, Localization.toAwayQuotient_apply]
    change IsLocalization.mk' (Localization.Away (Ideal.Quotient.mk I f))
      ((Ideal.Quotient.mk I) a₀) m' *
      algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))
        ((Ideal.Quotient.mk I f) ^ n) =
      algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))
        ((Ideal.Quotient.mk I) a₀)
    rw [← map_pow]
    exact IsLocalization.mk'_spec _ _ _

/-- The image of `Spec(specializing f I) → Spec(A)` is the set of points
specializing to `D(f) ∩ V(I)`. Combined with
`PrimeSpectrum.localization_comap_isEmbedding`, this map is a homeomorphism
onto that set. -/
theorem comap_range (f : A) (I : Ideal A) :
    Set.range (PrimeSpectrum.comap (algebraMap A (specializing f I))) =
      PrimeSpectrum.specializesTo (PrimeSpectrum.basicLocallyClosed f I) :=
  by
    rw [PrimeSpectrum.localization_comap_range _ (specializingSubmonoid f I)]
    ext p
    change Disjoint (specializingSubmonoid f I : Set A) (p.asIdeal : Set A) ↔
      ∃ q ∈ PrimeSpectrum.basicLocallyClosed f I, p ⤳ q
    constructor
    · intro hp
      have hd : Disjoint ((p.asIdeal ⊔ I : Ideal A) : Set A) (Submonoid.powers f) := by
        apply Set.disjoint_left.mpr
        intro x hx hxf
        obtain ⟨n, rfl⟩ := hxf
        obtain ⟨g, hg, h, hh, he⟩ := Submodule.mem_sup.mp hx
        have hgS : g ∈ specializingSubmonoid f I := by
          rw [mem_specializingSubmonoid_iff, Localization.toAwayQuotient_apply]
          have he' : Ideal.Quotient.mk I g = Ideal.Quotient.mk I f ^ n := by
            simpa only [map_add, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hh, add_zero]
              using congrArg (Ideal.Quotient.mk I) he
          rw [he', map_pow]
          exact IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit _)
        exact Set.disjoint_left.mp hp hgS hg
      obtain ⟨q, hq, hpq, hdq⟩ := Ideal.exists_le_prime_disjoint (p.asIdeal ⊔ I)
        (Submonoid.powers f) hd
      refine ⟨⟨q, hq⟩, PrimeSpectrum.mem_basicLocallyClosed.mpr ⟨?_, ?_⟩, ?_⟩
      · exact fun hfq ↦ Set.disjoint_left.mp hdq hfq (Submonoid.mem_powers f)
      · exact le_trans le_sup_right hpq
      · exact (PrimeSpectrum.le_iff_specializes p ⟨q, hq⟩).mp
          ((PrimeSpectrum.asIdeal_le_asIdeal p ⟨q, hq⟩).mp
            (le_trans le_sup_left hpq))
    · rintro ⟨q, hq, hpq⟩
      apply Set.disjoint_left.mpr
      intro a ha hpa
      have haq := (mem_specializingSubmonoid_iff_subset_basicOpen f I).mp ha hq
      exact haq ((PrimeSpectrum.le_iff_specializes _ _).mpr hpq hpa)

/-- If a ring homomorphism sends the specializing multiplicative set into a
target specializing multiplicative set, it induces a map of localizations. -/
theorem le_comap_of_mapsTo {A' : Type u} [CommRing A'] (φ : A →+* A')
    (f : A) (I : Ideal A) (f' : A') (I' : Ideal A')
    (hZ : Set.MapsTo (PrimeSpectrum.comap φ)
      (PrimeSpectrum.basicLocallyClosed f' I')
      (PrimeSpectrum.basicLocallyClosed f I)) :
    specializingSubmonoid f I ≤
      Submonoid.comap φ (specializingSubmonoid f' I') :=
  by
    intro a ha
    rw [Submonoid.mem_comap]
    rw [mem_specializingSubmonoid_iff_subset_basicOpen] at ha ⊢
    intro p' hp'
    have hp := hZ hp'
    have hpa := ha hp
    change a ∉ (PrimeSpectrum.comap φ p').asIdeal at hpa
    change φ a ∉ p'.asIdeal
    exact hpa

/-- A ring map sending `D(f') ∩ V(I')` into `D(f) ∩ V(I)` induces a unique
`A`-algebra map of specializing localizations. -/
theorem existsUnique_map {A' : Type u} [CommRing A'] (φ : A →+* A')
    (f : A) (I : Ideal A) (f' : A') (I' : Ideal A')
    (hZ : Set.MapsTo (PrimeSpectrum.comap φ)
      (PrimeSpectrum.basicLocallyClosed f' I')
      (PrimeSpectrum.basicLocallyClosed f I)) :
    ∃! ψ : specializing f I →+* specializing f' I',
      ψ.comp (algebraMap A (specializing f I)) =
        (algebraMap A' (specializing f' I')).comp φ :=
  by
    let ψ : specializing f I →+* specializing f' I' :=
      IsLocalization.lift (M := specializingSubmonoid f I)
        (g := (algebraMap A' (specializing f' I')).comp φ) (fun y ↦
          IsLocalization.map_units (specializing f' I')
            ⟨φ y, Submonoid.mem_comap.mp
              ((le_comap_of_mapsTo φ f I f' I' hZ) y.property)⟩)
    refine ⟨ψ, ?_, ?_⟩
    · dsimp [ψ]
      apply IsLocalization.lift_comp
    intro ψ' hψ'
    apply IsLocalization.ringHom_ext (M := specializingSubmonoid f I)
    rw [IsLocalization.lift_comp, hψ']

end Specializing

end Localization
