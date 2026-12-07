module

public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite-type quasi-finite algebras

Mathlib's `Algebra.QuasiFinite` deliberately records finite fibers without a
finite-type hypothesis. This module defines the conjunction of finite type
and finite-fibre quasi-finiteness, together with its primewise version.
-/

universe u v

namespace Algebra.FiniteType

section

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra is finite-type quasi-finite at a prime of `S` when it is of
finite type and its localization at that prime is quasi-finite over `R`. -/
@[stacks 00PL]
def QuasiFiniteAt (q : Ideal S) [q.IsPrime] : Prop :=
  Algebra.FiniteType R S ∧ Algebra.QuasiFiniteAt R q

namespace QuasiFiniteAt

variable {R S}
variable {q : Ideal S} [q.IsPrime]

/-- The finite-type component of a finite-type quasi-finite-at-prime algebra. -/
theorem finiteType (h : Algebra.FiniteType.QuasiFiniteAt R S q) :
    Algebra.FiniteType R S := h.1

/-- The canonical Mathlib quasi-finite-at-prime component. -/
theorem toQuasiFiniteAt (h : Algebra.FiniteType.QuasiFiniteAt R S q) :
    Algebra.QuasiFiniteAt R q := h.2

/-- An ambient finite-type algebra together with quasi-finiteness at a prime
gives finite-type quasi-finiteness at that prime. -/
theorem of_quasiFiniteAt [Algebra.FiniteType R S] (h : Algebra.QuasiFiniteAt R q) :
    Algebra.FiniteType.QuasiFiniteAt R S q := ⟨inferInstance, h⟩

/-- Under a finite-type hypothesis, the finite-type and underlying primewise
quasi-finite predicates are equivalent. -/
theorem iff_quasiFiniteAt [Algebra.FiniteType R S] :
    Algebra.FiniteType.QuasiFiniteAt R S q ↔ Algebra.QuasiFiniteAt R q :=
  ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

end QuasiFiniteAt

/-- An `R`-algebra is finite-type quasi-finite when it is of finite type and
has finite fibres. -/
@[stacks 00PL]
def QuasiFinite : Prop :=
  Algebra.FiniteType R S ∧ Algebra.QuasiFinite R S

namespace QuasiFinite

variable {R S}

/-- The finite-type component of a finite-type quasi-finite algebra. -/
theorem finiteType (h : Algebra.FiniteType.QuasiFinite R S) :
    Algebra.FiniteType R S := h.1

/-- The canonical Mathlib quasi-finite component. -/
theorem toQuasiFinite (h : Algebra.FiniteType.QuasiFinite R S) :
    Algebra.QuasiFinite R S := h.2

/-- An ambient finite-type algebra together with the quasi-finite condition
gives finite-type quasi-finiteness. -/
theorem of_quasiFinite [Algebra.FiniteType R S] (h : Algebra.QuasiFinite R S) :
    Algebra.FiniteType.QuasiFinite R S := ⟨inferInstance, h⟩

/-- A module-finite algebra is finite type and quasi-finite. -/
theorem of_moduleFinite [Module.Finite R S] : Algebra.FiniteType.QuasiFinite R S :=
  ⟨inferInstance, inferInstance⟩

/-- Under a finite-type hypothesis, finite-type quasi-finiteness is equivalent
to the underlying quasi-finite predicate. -/
theorem iff_quasiFinite [Algebra.FiniteType R S] :
    Algebra.FiniteType.QuasiFinite R S ↔ Algebra.QuasiFinite R S :=
  ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

section Composition

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- Composition preserves finite-type quasi-finiteness. -/
@[stacks 00PO "finite-type quasi-finite composition"]
theorem comp (hRS : Algebra.FiniteType.QuasiFinite R S)
    (hST : Algebra.FiniteType.QuasiFinite S T) :
    Algebra.FiniteType.QuasiFinite R T := by
  letI : Algebra.QuasiFinite R S := hRS.2
  letI : Algebra.QuasiFinite S T := hST.2
  exact ⟨Algebra.FiniteType.trans hRS.1 hST.1, Algebra.QuasiFinite.trans R S T⟩

end Composition

end QuasiFinite

/-- For a finite-type algebra, quasi-finiteness at every target prime is equivalent
to module-finiteness of every residue-field fiber. This uses the primewise
quasi-finite condition of Stacks Definition 10.122.3. -/
@[stacks 00PM]
theorem forall_quasiFiniteAt_iff_finite_fibers [Algebra.FiniteType R S] :
    (∀ (q : Ideal S) [q.IsPrime], Algebra.FiniteType.QuasiFiniteAt R S q) ↔
      ∀ (p : Ideal R) [p.IsPrime], Module.Finite p.ResidueField (p.Fiber S) := by
  constructor
  · intro h
    apply (Algebra.quasiFinite_iff R S).mp
    apply Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr
    intro p
    let e := PrimeSpectrum.preimageHomeomorphFiber R S p
    have hdisc : DiscreteTopology (PrimeSpectrum (p.asIdeal.Fiber S)) := by
      rw [← e.discreteTopology_iff, discreteTopology_iff_isOpen_singleton]
      rintro ⟨q, hq⟩
      change PrimeSpectrum.comap (algebraMap R S) q = p at hq
      subst p
      exact (Algebra.quasiFiniteAt_iff_isOpen_singleton_fiber q).mp (h q.asIdeal).2
    letI := hdisc
    exact (PrimeSpectrum.preimageEquivFiber R S p).finite_iff.mpr
      finite_of_compact_of_discrete
  · intro h q _
    letI : Algebra.QuasiFinite R S := (Algebra.quasiFinite_iff R S).mpr h
    exact ⟨inferInstance, Algebra.QuasiFinite.of_isLocalization q.primeCompl⟩

end

end Algebra.FiniteType

namespace Algebra.QuasiFiniteAt

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- For a finite-type algebra over an Artinian ring, the quasi-finite locus in its prime
spectrum is finite. -/
@[stacks 00UK "finite quasi-finite locus"]
theorem finite_locus [IsArtinianRing R] [Algebra.FiniteType R S] :
    Set.Finite {q : PrimeSpectrum S | Algebra.QuasiFiniteAt R q.asIdeal} := by
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let X : Set (PrimeSpectrum S) := {q | Algebra.QuasiFiniteAt R q.asIdeal}
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    letI hqf : Algebra.QuasiFiniteAt R q.1.asIdeal := q.2
    have hq := (Algebra.QuasiFiniteAt.isClopen_singleton (R := R) q.1).isOpen
    have hp : IsOpen ((fun x : X => x.1) ⁻¹' ({q.1} : Set (PrimeSpectrum S))) :=
      hq.preimage continuous_subtype_val
    have heq : (fun x : X => x.1) ⁻¹' ({q.1} : Set (PrimeSpectrum S)) =
        ({q} : Set X) := by
      ext x
      constructor
      · intro hx
        exact Subtype.ext hx
      · intro hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        rfl
    rw [← heq]
    exact hp
  have hcompact : IsCompact X :=
    (TopologicalSpace.noetherianSpace_iff_isCompact (α := PrimeSpectrum S)).mp
      (inferInstance : TopologicalSpace.NoetherianSpace (PrimeSpectrum S)) X
  exact hcompact.finite (isDiscrete_iff_discreteTopology.mpr hdisc)

/-- In a finite-type algebra, only finitely many primes over a fixed base prime are
quasi-finite. -/
@[stacks 00UK "finite quasi-finite fiber"]
theorem finite_primesOver [Algebra.FiniteType R S] (p : Ideal R) [p.IsPrime] :
    Set.Finite {q : p.primesOver S | Algebra.QuasiFiniteAt R q.1} := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  have hfin := finite_locus (R := p.ResidueField) (S := p.Fiber S)
  apply Set.Finite.of_finite_image (f := e)
  · apply hfin.subset
    rintro x ⟨q, hq, rfl⟩
    letI hqf : Algebra.QuasiFiniteAt R q.1 := hq
    have hq' : q.1 = (e q).asIdeal.comap
        Algebra.TensorProduct.includeRight.toRingHom :=
      congr($(e.symm_apply_apply q).1).symm
    exact Algebra.QuasiFiniteAt.baseChange q.1 (e q).asIdeal hq'
  · intro q hq r hr h
    exact e.injective h

end

end Algebra.QuasiFiniteAt
