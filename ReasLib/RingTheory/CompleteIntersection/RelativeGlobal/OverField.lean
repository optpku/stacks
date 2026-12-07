module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic

@[expose] public section

/-!
# Relative Global Complete Intersections over a Field

@stack 00T5

This leaf records the specialization from the fiberwise relative-global
complete-intersection condition to the absolute global condition when the
base is a field.  It belongs to the relative-global owner and is independent
of the smoothness application where it first occurs.
-/

universe u v

namespace Algebra

namespace IsRelativeGlobalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

/-- Lemma 10.137.4, tag `00T5`: over a field, a relative global complete
intersection is a global complete intersection. -/
@[stacks 00T5 "relative global complete intersection over a field"]
theorem isGlobalCompleteIntersection (hS : IsRelativeGlobalCompleteIntersection k S) :
    IsGlobalCompleteIntersection k S := by
  classical
  rcases subsingleton_or_nontrivial S with hS₀ | hS₀
  · exact ⟨Or.inl hS₀⟩
  · letI := hS₀
    obtain ⟨n, c, P, hP⟩ := hS.exists_presentation
    let p : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
    -- Over a field every prime of S lies over the unique prime of k.
    let e : PrimeSpectrum S ≃o
        (PrimeSpectrum.comap (algebraMap k S) ⁻¹' {p}) :=
      { toFun := fun q ↦ ⟨q, Subsingleton.elim _ _⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eFiber := e.trans (PrimeSpectrum.preimageOrderIsoFiber k S p)
    have hp : Nonempty (PrimeSpectrum (p.asIdeal.Fiber S)) :=
      Nonempty.map eFiber inferInstance
    obtain ⟨hcn, hdim⟩ := hP p hp
    refine ⟨Or.inr ⟨n, c, P, hcn, ?_⟩⟩
    exact (Order.krullDim_eq_of_orderIso eFiber).trans hdim

end IsRelativeGlobalCompleteIntersection

end Algebra
