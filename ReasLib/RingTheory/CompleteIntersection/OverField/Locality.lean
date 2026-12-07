module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import ReasLib.RingTheory.CompleteIntersection.Localization
public import ReasLib.RingTheory.CompleteIntersection.OverField.Comparison
public import ReasLib.RingTheory.CompleteIntersection.OverField

@[expose] public section

/-!
# Locality for Complete Intersections over a Field

This leaf records the elementary transport and finite principal-open gluing
principles for `IsLocalCompleteIntersection`.  They belong to the owner
predicate rather than to a later application such as syntomicity.
-/

universe u v w

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {A : Type v} [CommRing A] [Algebra k A]

section FiniteType

variable {S : Type w} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]

/-- Lemma 10.135.9 (00SH): a finite-type algebra over a field is a local complete
intersection exactly when all of its prime localizations are complete intersections over the
base field. -/
@[stacks 00SH "local complete intersections detected at prime localizations"]
theorem iff_forall_prime :
    IsLocalCompleteIntersection k S ↔
      ∀ q : PrimeSpectrum S,
        Algebra.IsCompleteIntersectionOver k (Localization.AtPrime q.asIdeal) := by
  rw [iff_isLocalCompleteIntersectionRing]
  constructor
  · intro h q
    exact (Algebra.IsCompleteIntersectionOver.atPrime_iff_completeIntersectionLocalRing q).mpr
      (h.completeIntersection_atPrime q)
  · intro h
    letI := Algebra.FiniteType.isNoetherianRing k S
    exact IsLocalCompleteIntersectionRing.of_localizationAtPrime fun q =>
      (Algebra.IsCompleteIntersectionOver.atPrime_iff_completeIntersectionLocalRing q).mp (h q)

/-- Lemma 10.135.9 (00SH): a finite-type algebra over a field is a local complete
intersection exactly when all of its maximal localizations are complete intersections over the
base field. -/
@[stacks 00SH "local complete intersections detected at maximal localizations"]
theorem iff_forall_maximal :
    IsLocalCompleteIntersection k S ↔
      ∀ m : MaximalSpectrum S,
        Algebra.IsCompleteIntersectionOver k (Localization.AtPrime m.asIdeal) := sorry

end FiniteType

/-- Lemma 10.136.4: local complete intersections are invariant under
equivalences of `k`-algebras. -/
@[stacks 00SO "local complete intersections and algebra equivalences"]
theorem of_algEquiv {B : Type w} [CommRing B] [Algebra k B]
    (hA : IsLocalCompleteIntersection k A) (e : A ≃ₐ[k] B) :
    IsLocalCompleteIntersection k B := by
  classical
  obtain ⟨s, hs, hloc⟩ := hA.exists_basicOpen_cover
  refine ⟨⟨s.image e, ?_, ?_⟩⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs, Ideal.map_top]
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    exact IsGlobalCompleteIntersection.of_algEquiv (hloc a ha)
      (IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers a)
        (T := Submonoid.powers (e a)) (Localization.Away a) (Localization.Away (e a)) e
        (by simp [Submonoid.map_powers]))

/-- Lemma 10.136.4: a finite principal-open cover by local complete
intersections makes the target a local complete intersection. -/
@[stacks 00SO "local complete intersections glue on principal opens"]
theorem of_span_eq_top (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (hloc : ∀ g : s, IsLocalCompleteIntersection k (Localization.Away (g : A))) :
    IsLocalCompleteIntersection k A := sorry

end IsLocalCompleteIntersection

namespace Algebra.IsCompleteIntersectionOver
/-- Complete intersections over a field are preserved by algebra equivalences. -/
theorem of_algEquiv {k : Type u} {A B : Type v} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (h : IsCompleteIntersectionOver k A) (e : A ≃ₐ[k] B) :
    IsCompleteIntersectionOver k B := by
  obtain ⟨P, cP, aP, fP, rP, pi, hpi, hker⟩ := h.exists_presentation
  refine ⟨⟨P, cP, aP, fP, rP, e.toAlgHom.comp pi, e.surjective.comp hpi, ?_⟩⟩
  change (RingHom.ker (e.toRingHom.comp pi.toRingHom)).IsGeneratedByRegularSequence
  rw [RingHom.ker_comp_of_injective pi.toRingHom e.injective]
  exact hker
end Algebra.IsCompleteIntersectionOver

/-- A principal complete-intersection neighbourhood gives a complete-intersection
prime localization, without a finite-type assumption on the unlocalized algebra. -/
theorem IsLocalCompleteIntersection.atPrime_of_localizationAway {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (q : PrimeSpectrum A) (g : A) (hg : g ∉ q.asIdeal)
    (h : IsLocalCompleteIntersection k (Localization.Away g)) :
    Algebra.IsCompleteIntersectionOver k (Localization.AtPrime q.asIdeal) := by
  let hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := q.asIdeal) g).mpr hg
  let qg : PrimeSpectrum (Localization.Away g) :=
    ⟨q.asIdeal.map (algebraMap A (Localization.Away g)),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g)
        q.asIdeal q.isPrime hd⟩
  have hqg : qg.asIdeal.comap (algebraMap A (Localization.Away g)) = q.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g)
      q.isPrime hd
  letI := h
  letI : qg.asIdeal.IsPrime := qg.isPrime
  have hc := (IsLocalCompleteIntersection.iff_forall_prime (k := k)).mp h qg
  letI : IsLocalization.AtPrime (Localization.AtPrime qg.asIdeal) q.asIdeal := by
    simpa only [hqg] using
      (inferInstance : IsLocalization.AtPrime (Localization.AtPrime qg.asIdeal)
        (qg.asIdeal.comap (algebraMap A (Localization.Away g))))
  letI : IsScalarTower k A (Localization.AtPrime qg.asIdeal) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact hc.of_algEquiv
    ((IsLocalization.algEquiv q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) (Localization.AtPrime qg.asIdeal)).restrictScalars k).symm

