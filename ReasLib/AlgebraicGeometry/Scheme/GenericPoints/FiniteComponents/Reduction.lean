module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents

/-!
# Finite irreducible components of scheme reductions

The property that quasi-compact opens have finitely many irreducible components
is preserved by passing to the reduction of a scheme.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The reduction of a scheme with finitely many irreducible components on
quasi-compact opens has the same finiteness property. -/
instance instHasFiniteIrreducibleComponentsOnCompactOpensReduction
    (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X] :
    HasFiniteIrreducibleComponentsOnCompactOpens X.reduction := by
  have hrange : Set.range X.reductionι = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι, X.support_nilradical]
    rfl
  let e : X.reduction ≃ₜ X := X.reductionι.isEmbedding.toHomeomorph |>.trans
    ((Homeomorph.setCongr hrange).trans (Homeomorph.Set.univ X))
  constructor
  intro U
  let V : CompactOpens X := ⟨⟨e '' U, U.isCompact.image e.continuous⟩,
    e.isOpenMap _ U.isOpen⟩
  let h : U ≃ₜ V := e.subtype (fun x ↦ by
    change x ∈ U ↔ e x ∈ e '' U
    simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]
    rfl)
  let c := irreducibleComponentsEquivOfIsPreirreducibleFiber h
    h.continuous h.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective
  letI : Finite (irreducibleComponents V) :=
    Scheme.HasFiniteIrreducibleComponentsOnCompactOpens.finite_irreducibleComponents V
  exact Finite.of_injective c.symm c.symm.injective

end AlgebraicGeometry.Scheme
