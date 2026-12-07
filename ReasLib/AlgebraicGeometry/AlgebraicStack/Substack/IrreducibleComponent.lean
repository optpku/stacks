module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Noetherian
public import Mathlib.Topology.Irreducible

/-!
# Reduced induced structures on irreducible components

An irreducible component of the point space carries its reduced induced closed
substack structure. Every point of the component lifts along its inclusion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]

/-- An irreducible component is a closed subset in the canonical topology on points. -/
def irreducibleComponentClosed {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ) :
    @Closeds (Points X) (Points.topology X) :=
  @Closeds.mk (Points X) (Points.topology X) (T : Set (Points X)) (by
    have hclosed :=
      @isClosed_of_mem_irreducibleComponents (Points X) τ (T : Set (Points X)) T.2
    exact (isPointsTopology_unique hτ (isPointsTopology_pointsTopology X)) ▸ hclosed)

/-- The canonical closed subset of a component has exactly the component's points. -/
theorem mem_irreducibleComponentClosed {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ)
    {x : Points X} :
    x ∈ (irreducibleComponentClosed hτ T : Set (Points X)) ↔ x ∈ (T : Set (Points X)) :=
  Iff.rfl

/-- The reduced induced closed substack supported on an irreducible component. -/
@[reducible]
def irreducibleComponentSubstack {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ) :
    ClosedSubstackStructure (irreducibleComponentClosed hτ T) :=
  ClosedSubstackStructure.reduced (irreducibleComponentClosed hτ T)

/-- Every point of a component is in the range of its reduced substack's inclusion. -/
theorem mem_pointsSet_irreducibleComponentSubstack {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ)
    {x : Points X} (hx : x ∈ (T : Set (Points X))) :
    x ∈ Set.range (Points.map (irreducibleComponentSubstack hτ T).ι) := by
  rw [(ClosedSubstackStructure.reduced_spec (irreducibleComponentClosed hτ T)).1]
  exact hx

/-- Lift an ambient point by restricting its field-valued representatives to
the reduced induced component and descending to their equivalence classes. -/
def irreducibleComponentSubstack.point {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ)
    (x : Points X) (hx : x ∈ (T : Set (Points X))) :
    Points (irreducibleComponentSubstack hτ T).Y :=
  Quotient.hrecOn x
    (fun p hp => Points.mk
      (ClosedSubstackStructure.liftFieldValuedPoint (irreducibleComponentSubstack hτ T) p hp))
    (fun p q hpq => Function.hfunext (by rw [Quotient.sound hpq]) fun hp hq _ =>
      heq_of_eq (by
        apply Points.map_injective_of_mono (irreducibleComponentSubstack hτ T).ι
        change Points.mk ((ClosedSubstackStructure.liftFieldValuedPoint
            (irreducibleComponentSubstack hτ T) p hp).map _) =
          Points.mk ((ClosedSubstackStructure.liftFieldValuedPoint
            (irreducibleComponentSubstack hτ T) q hq).map _)
        rw [ClosedSubstackStructure.liftFieldValuedPoint_map,
          ClosedSubstackStructure.liftFieldValuedPoint_map]
        exact Quotient.sound hpq)) hx

/-- The selected point of a reduced induced component maps to the ambient point. -/
theorem irreducibleComponentSubstack.point_map {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (T : @irreducibleComponents (Points X) τ)
    (x : Points X) (hx : x ∈ (T : Set (Points X))) :
    Points.map (irreducibleComponentSubstack hτ T).ι
      (irreducibleComponentSubstack.point hτ T x hx) = x :=
  by
    induction x using Quotient.inductionOn with
    | h p =>
      change Points.mk ((ClosedSubstackStructure.liftFieldValuedPoint
        (irreducibleComponentSubstack hτ T) p hx).map _) = Points.mk p
      rw [ClosedSubstackStructure.liftFieldValuedPoint_map]

end AlgebraicGeometry.AlgebraicStack
