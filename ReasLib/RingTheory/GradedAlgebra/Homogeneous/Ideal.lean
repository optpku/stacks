module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

namespace Ideal

/-- Compatibility adapter for `Ideal.IsHomogeneous.iff_exists`, expressing its set of
homogeneous generators as a subset of the ambient semiring. -/
theorem isHomogeneous_iff_exists_homogeneous_span {ι σ R : Type*} [Semiring R]
    [SetLike σ R] [AddSubmonoidClass σ R] [DecidableEq ι] [AddMonoid ι] (grading : ι → σ)
    [GradedRing grading] (ideal : Ideal R) :
    ideal.IsHomogeneous grading ↔
      ∃ generators : Set R,
        (∀ element ∈ generators, SetLike.IsHomogeneousElem grading element) ∧
          Ideal.span generators = ideal := by
  constructor
  · intro h
    obtain ⟨generators, hspan⟩ := (Ideal.IsHomogeneous.iff_exists grading ideal).mp h
    refine ⟨Subtype.val '' generators, ?_, hspan.symm⟩
    rintro _ ⟨element, _, rfl⟩
    exact element.property
  · rintro ⟨generators, hgenerators, rfl⟩
    exact Ideal.homogeneous_span grading generators hgenerators

end Ideal
