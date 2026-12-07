module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace WeilCohomology.MotivicRealization.ClassicalCore

/-- A normalized motivic realization admits a full classical core exactly when its
realized cohomology is concentrated in the classical range and its degree-zero part
has dimension one.  The existential formulation is the bridge between the two
presentations: the right-hand base Tate isomorphism is coherently extended by
`TateNormalization.exists_coherent` and then fed to `ClassicalCore.ofNormalization`,
while the two sides add respectively the full and the reduced classical Weil axioms. -/
theorem fullAxioms_iff
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [CharZero F]
    {G : Idempotents.Karoubi (Correspondence.GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F)}
    [G.Linear ℚ] [G.Monoidal] :
    (∃ C : ClassicalCore G,
      ((∀ (X : SchemeOverField k) [Variety X] [Smooth X.hom] [Projective X.hom]
        [EquidimensionalSpace X.left] (d : ℕ),
        topologicalKrullDim X.left = (d : WithBot ℕ∞) →
          ∀ i : ℤ, i < 0 ∨ 2 * (d : ℤ) < i →
            IsZero ((G.obj (ChowMotive.h X)) i)) ∧
        ∀ (X : SchemeOverField k) [Variety X] [Smooth X.hom] [Projective X.hom]
          [EquidimensionalSpace X.left] (d : ℕ)
          (hXdim : topologicalKrullDim X.left = (d : WithBot ℕ∞)),
          Function.Bijective (C.integral X d hXdim).hom)) ↔
    (∃ e : (GradedObject.single (-2 : ℤ)).obj (ModuleCat.of F F) ≅
        G.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1),
      IsKoszulBraided G ∧
        ((∀ (X : SchemeOverField k) [Variety X] [Smooth X.hom] [Projective X.hom]
          (i : ℤ), i < 0 → IsZero ((G.obj (ChowMotive.h X)) i)) ∧
          ∀ (X : SchemeOverField k) [Variety X] [Smooth X.hom] [Projective X.hom],
            Module.finrank F ((G.obj (ChowMotive.h X)) 0) = 1)) := sorry

end WeilCohomology.MotivicRealization.ClassicalCore
