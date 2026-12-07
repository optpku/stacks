module

public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import ReasLib.RingTheory.Unramified.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closure properties of unramified algebras

Mathlib owns the finite-type predicate `Algebra.Unramified`.  This leaf adds
the closure and local-to-global API for ReasLib's finite-presentation
refinement `Algebra.GUnramified`.  The source-facing basic-open predicates
remain in `ReasLib.RingTheory.Unramified.Basic`.

@stack 00UV
-/

universe u v w x

open scoped TensorProduct

namespace Algebra

namespace Unramified

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Lemma 10.151.3 (7), tag `00UV`: a quotient of a commutative ring is
unramified over that ring. -/
@[stacks 00UV "quotients are unramified"]
theorem quotient (I : Ideal R) :
    Unramified R (R ⧸ I) := by
  exact { formallyUnramified := inferInstance, finiteType := inferInstance }

/-- Lemma 10.151.3 (19), tag `00UV`: unramifiedness descends from a finite
cover by principal localizations. -/
@[stacks 00UV "unramifiedness from a principal-open cover"]
theorem of_awayCover (s : Finset S)
    (hs : Ideal.span (↑s : Set S) = ⊤)
    (hlocal : ∀ f : s, Unramified R (Localization.Away f.1)) :
    Unramified R S := by
  letI : FiniteType R S :=
    Algebra.FiniteType.of_span_eq_top_target (s : Set S) hs
      (fun f hf => (hlocal ⟨f, hf⟩).finiteType)
  exact Algebra.unramified_iff_forall.mpr (fun q => by
    apply (UnramifiedAt.iff_isUnramifiedAt (R := R) (S := S) q).mp
    apply (UnramifiedAt.iff_exists_away (R := R) (S := S) q).mpr
    have hnot : ¬ (↑s : Set S) ⊆ q.asIdeal := by
      intro hsub
      exact q.2.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.2 hsub))
    obtain ⟨g, hgs, hgq⟩ := Set.not_subset.mp hnot
    exact ⟨g, hgq, hlocal ⟨g, hgs⟩⟩)

/-- Lemma 10.151.3 (21), tag `00UV`: unramifiedness is local for the
basic-open predicate `UnramifiedAt`. -/
@[stacks 00UV "unramifiedness from all basic-open neighborhoods"]
theorem of_at (hlocal : ∀ q : PrimeSpectrum S, UnramifiedAt R S q) :
    Unramified R S := by
  let t : Set S := {f | Unramified R (Localization.Away f)}
  have ht : Ideal.span t = ⊤ := by
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span t) htop
    let q : PrimeSpectrum S := PrimeSpectrum.mk m hm.isPrime
    obtain ⟨g, hg, hgu⟩ :=
      (UnramifiedAt.iff_exists_away (R := R) (S := S) q).mp (hlocal q)
    have hgt : g ∈ t := hgu
    apply hg
    simpa [q] using hle (Ideal.subset_span hgt)
  letI : FiniteType R S :=
    Algebra.FiniteType.of_span_eq_top_target t ht (fun f hf => hf.finiteType)
  exact Algebra.unramified_iff_forall.mpr (fun q =>
    (UnramifiedAt.iff_isUnramifiedAt (R := R) (S := S) q).mp (hlocal q))

/-- Unramifiedness is equivalent to unramifiedness on a principal-open
neighborhood of every target prime. -/
@[stacks 00UV "unramifiedness is local at target primes"]
theorem iff_forall_at :
    Unramified R S ↔ ∀ q : PrimeSpectrum S, UnramifiedAt R S q := by
  constructor
  · intro h q
    letI : FiniteType R S := h.finiteType
    exact (UnramifiedAt.iff_isUnramifiedAt (R := R) (S := S) q).mpr
      ((Algebra.unramified_iff_forall.mp h) q)
  · exact of_at

/-- Pointwise Mathlib unramifiedness implies global unramifiedness for a
finite-type algebra. -/
@[stacks 00UV "unramifiedness from pointwise unramifiedness"]
theorem of_isUnramifiedAt [FiniteType R S]
    (hlocal : ∀ q : PrimeSpectrum S, IsUnramifiedAt R q.asIdeal) :
    Unramified R S :=
  (Algebra.unramified_iff_forall.mpr hlocal)

end Unramified

namespace GUnramified

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Lemma 10.151.3 (2), tag `00UV`: G-unramifiedness is stable under arbitrary
base change. -/
@[stacks 00UV "G-unramified base change"]
theorem baseChange {R' : Type w} [CommRing R'] [Algebra R R'] [GUnramified R S] :
    GUnramified R' (R' ⊗[R] S) := by
  let hU : Algebra.Unramified R' (R' ⊗[R] S) := inferInstance
  let hF : Algebra.FinitePresentation R' (R' ⊗[R] S) := inferInstance
  exact { toUnramified := hU, toFinitePresentation := hF }

/-- Lemma 10.151.3 (4), tag `00UV`: G-unramifiedness is stable under
composition of algebra maps. -/
@[stacks 00UV "composition of G-unramified algebras"]
theorem comp {T : Type x} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [GUnramified R S] [GUnramified S T] :
    GUnramified R T := by
  let hU : Algebra.Unramified R T := Algebra.Unramified.comp R S T
  let hF : Algebra.FinitePresentation R T := Algebra.FinitePresentation.trans R S T
  exact { toUnramified := hU, toFinitePresentation := hF }

/-- Lemma 10.151.3 (6), tag `00UV`: a principal localization is
G-unramified over its base ring. -/
@[stacks 00UV "principal localizations are G-unramified"]
theorem of_localizationAway (f : R) :
    GUnramified R (Localization.Away f) := by
  let hU : Algebra.Unramified R (Localization.Away f) :=
    Algebra.Unramified.of_isLocalization_Away f
  let hF : Algebra.FinitePresentation R (Localization.Away f) :=
    IsLocalization.Away.finitePresentation f
  exact { toUnramified := hU, toFinitePresentation := hF }

/-- Lemma 10.151.3 (8), tag `00UV`: a quotient by a finitely generated ideal
is G-unramified. -/
@[stacks 00UV "finitely generated quotients are G-unramified"]
theorem quotient_of_fg (I : Ideal R) (hI : I.FG) :
    GUnramified R (R ⧸ I) := by
  let hU : Algebra.Unramified R (R ⧸ I) := Algebra.Unramified.quotient I
  let hF : Algebra.FinitePresentation R (R ⧸ I) := Algebra.FinitePresentation.quotient hI
  exact { toUnramified := hU, toFinitePresentation := hF }

/-- Lemma 10.151.3 (10), tag `00UV`: every etale algebra is G-unramified. -/
@[stacks 00UV "etale algebras are G-unramified"]
theorem of_etale [Etale R S] :
    GUnramified R S := by
  let hU : Algebra.Unramified R S := inferInstance
  let hF : Algebra.FinitePresentation R S := inferInstance
  exact { toUnramified := hU, toFinitePresentation := hF }

/-- Lemma 10.151.3 (20), tag `00UV`: G-unramifiedness descends from a finite
cover by principal localizations. -/
@[stacks 00UV "G-unramifiedness from a principal-open cover"]
theorem of_awayCover (s : Finset S)
    (hs : Ideal.span (↑s : Set S) = ⊤)
    (hlocal : ∀ f : s, GUnramified R (Localization.Away f.1)) :
    GUnramified R S := by
  letI : FinitePresentation R S :=
    Algebra.FinitePresentation.of_span_eq_top_target (s : Set S) hs
      (fun f hf => (hlocal ⟨f, hf⟩).toFinitePresentation)
  let hU : Algebra.Unramified R S := Unramified.of_awayCover s hs (fun f =>
      (hlocal f).toUnramified)
  exact { toUnramified := hU, toFinitePresentation := inferInstance }

/-- Lemma 10.151.3 (22), tag `00UV`: G-unramifiedness is local for the
basic-open predicate `GUnramifiedAt`. -/
@[stacks 00UV "G-unramifiedness from all basic-open neighborhoods"]
theorem of_at (hlocal : ∀ q : PrimeSpectrum S, GUnramifiedAt R S q) :
    GUnramified R S := by
  have hU : Unramified R S := Unramified.of_at (fun q => by
    apply (UnramifiedAt.iff_exists_away (R := R) (S := S) q).mpr
    obtain ⟨g, hg, hG⟩ :=
      (GUnramifiedAt.iff_exists_away (R := R) (S := S) q).mp (hlocal q)
    exact ⟨g, hg, hG.toUnramified⟩)
  let t : Set S := {f | GUnramified R (Localization.Away f)}
  have ht : Ideal.span t = ⊤ := by
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span t) htop
    let q : PrimeSpectrum S := PrimeSpectrum.mk m hm.isPrime
    obtain ⟨g, hg, hgu⟩ :=
      (GUnramifiedAt.iff_exists_away (R := R) (S := S) q).mp (hlocal q)
    have hgt : g ∈ t := hgu
    apply hg
    simpa [q] using hle (Ideal.subset_span hgt)
  letI : FinitePresentation R S :=
    Algebra.FinitePresentation.of_span_eq_top_target t ht (fun f hf =>
      hf.toFinitePresentation)
  exact { toUnramified := hU, toFinitePresentation := inferInstance }

/-- G-unramifiedness is equivalent to G-unramifiedness on a principal-open
neighborhood of every target prime. -/
@[stacks 00UV "G-unramifiedness is local at target primes"]
theorem iff_forall_at :
    GUnramified R S ↔ ∀ q : PrimeSpectrum S, GUnramifiedAt R S q := by
  constructor
  · intro h q
    letI : FiniteType R S := h.toUnramified.finiteType
    letI : FinitePresentation R S := h.toFinitePresentation
    exact (GUnramifiedAt.iff_isUnramifiedAt (R := R) (S := S) q).mpr
      ((Algebra.unramified_iff_forall.mp h.toUnramified) q)
  · exact of_at

/-- Pointwise Mathlib unramifiedness implies global G-unramifiedness for a
finitely presented algebra. -/
@[stacks 00UV "G-unramifiedness from pointwise unramifiedness"]
theorem of_isUnramifiedAt [FinitePresentation R S]
    (hlocal : ∀ q : PrimeSpectrum S, IsUnramifiedAt R q.asIdeal) :
    GUnramified R S := by
  let hU : Algebra.Unramified R S := Unramified.of_isUnramifiedAt hlocal
  exact { toUnramified := hU, toFinitePresentation := inferInstance }

end GUnramified

end Algebra
