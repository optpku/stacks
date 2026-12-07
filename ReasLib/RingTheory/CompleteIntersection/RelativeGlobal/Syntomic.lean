module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Syntomicity of Relative Global Complete Intersections

This leaf records the bridge from the intrinsic relative-global-complete-
intersection algebra predicate to the ring-hom syntomic predicate.

@stack 00SW
-/

universe u v

namespace Algebra

namespace IsRelativeGlobalCompleteIntersection

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A relative global complete intersection is flat over its base. -/
theorem flat {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsRelativeGlobalCompleteIntersection R S) : Module.Flat R S := by
  obtain ⟨n, c, P, hP⟩ := hS.exists_presentation
  apply Module.flat_of_isLocalized_maximal S S (fun p => Localization.AtPrime p)
    (fun p => Algebra.linearMap S _)
  intro p hp
  let q : PrimeSpectrum S := ⟨p, hp.isPrime⟩
  let e : P.localQuotientAt q ≃ₐ[R] Localization.AtPrime q.asIdeal :=
    { __ := Presentation.localQuotientAt.ringEquiv P q
      commutes' r := by
        change (P.localRingHomAt q)
          (algebraMap P.Ring (P.sourceLocalRingAt q) (algebraMap R P.Ring r)) = _
        dsimp only [Presentation.localRingHomAt, RingHom.localRingHomAt]
        rw [Localization.localRingHom_to_map]
        exact congrArg (algebraMap S (Localization.AtPrime q.asIdeal))
          (IsScalarTower.algebraMap_apply R P.Ring S r).symm }
  haveI : Module.Flat R (P.localQuotientAt q) := by
    cases c with
    | zero =>
      have hker : P.localKernelIdealAt q = ⊥ := by
        rw [← Presentation.relationsAtPrime.ofList_eq_localKernel P q]
        simp [Presentation.relationsAtPrime]
      haveI : Module.Flat R (P.sourceLocalRingAt q) := inferInstance
      change Module.Flat R (P.sourceLocalRingAt q ⧸ P.localKernelIdealAt q)
      rw [hker]
      exact Module.Flat.of_linearEquiv
        (AlgEquiv.quotientBot R (P.sourceLocalRingAt q)).toLinearEquiv
    | succ c =>
      have heq : Presentation.relationsAtPrime.prefixIdeal P q (Fin.last c) =
          P.localKernelIdealAt q := by
        have htake : (P.relationsAtPrime q).take (c + 1) = P.relationsAtPrime q :=
          List.take_of_length_le (by simp [Presentation.relationsAtPrime])
        change Ideal.ofList ((P.relationsAtPrime q).take (c + 1)) = _
        rw [htake]
        exact Presentation.relationsAtPrime.ofList_eq_localKernel P q
      have hflat := hP.relationPrefixQuotient_flat_atPrime q (Fin.last c)
      rw [heq] at hflat
      exact hflat
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

/-- Every residue-field fiber of a relative global complete intersection is a
global complete intersection, with the empty fiber handled by the subsingleton convention. -/
theorem fiber_isGlobalCompleteIntersection {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsRelativeGlobalCompleteIntersection R S) (p : PrimeSpectrum R) :
    IsGlobalCompleteIntersection p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
  classical
  by_cases hF : Subsingleton (p.asIdeal.Fiber S)
  · letI := hF
    infer_instance
  · haveI : Nontrivial (p.asIdeal.Fiber S) := not_subsingleton_iff_nontrivial.mp hF
    obtain ⟨n, c, P, hP⟩ := hS.exists_presentation
    obtain ⟨hcn, hdim⟩ := hP p inferInstance
    refine ⟨Or.inr ⟨n, c, P.baseChange p.asIdeal.ResidueField, hcn, ?_⟩⟩
    simpa [Presentation.dimension] using hdim


/-- Lemma 10.136.13: a relative global complete-intersection `R`-algebra is
syntomic over `R`. -/
@[stacks 00SW "relative global complete intersections are syntomic"]
theorem syntomic (hS : IsRelativeGlobalCompleteIntersection R S) :
    (algebraMap R S).Syntomic := by
  letI := hS
  refine ⟨RingHom.flat_algebraMap_iff.mpr hS.flat, ?_, ?_⟩
  · rw [RingHom.FinitePresentation, toAlgebra_algebraMap]
    infer_instance
  · intro p
    have h : IsLocalCompleteIntersection p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
      letI := hS.fiber_isGlobalCompleteIntersection p
      infer_instance
    unfold RingHom.Fiber.IsLocalCompleteIntersection RingHom.Fiber
      RingHom.Fiber.residueFieldAlgebra
    rw [toAlgebra_algebraMap]
    exact h

end IsRelativeGlobalCompleteIntersection

end Algebra
