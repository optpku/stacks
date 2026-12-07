module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme.Thickening.Gluing

/-!
# Scheme representability under thickening

A thickening of an algebraic space representable by a scheme is representable
by a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsScheme

/-- A general thickening of a scheme is realized by the actual glued scheme.
The scheme morphism and the two comparisons recover the original thickening. -/
theorem exists_scheme_realization_of_thickening
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsThickening i] [IsScheme X] :
    ∃ (T T' : Over S) (j : T ⟶ T') (e : X ≅ ofOver T) (a : ofOver T' ≅ X'),
      e.hom ≫ ofOverMap j ≫ a.hom = i := by
  obtain ⟨T, ⟨e⟩⟩ := IsScheme.exists_scheme (X := X)
  let j : ofOver T ⟶ X' := e.inv ≫ i
  let e' : X.functorOfPoints ≅ (ofOver T).functorOfPoints :=
    { hom := e.hom, inv := e.inv,
      hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  haveI : IsClosedImmersion j := by
    constructor
    exact MorphismProperty.RespectsIso.precomp
      (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion :
        MorphismProperty Scheme.{u})).presheaf e'.inv i
      (IsClosedImmersion.presheaf (f := i))
  haveI : Surjective j := by
    dsimp only [j]
    infer_instance
  let T' := ThickeningGluing.gluedOver T j
  let a : ofOver T' ≅ X' := ThickeningGluing.realizationIso T j
  let f : T ⟶ T' := ofOverPreimage (j ≫ a.inv)
  refine ⟨T, T', f, e, a, ?_⟩
  dsimp only [f]
  rw [ofOverMap_preimage]
  simp [j]

/-- If the source of a thickening of algebraic spaces over a scheme is
representable by a scheme, then so is its target. -/
theorem of_thickening {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsThickening i] [IsScheme X] : IsScheme X' := by
  obtain ⟨T, T', j, e, a, h⟩ := exists_scheme_realization_of_thickening i
  exact IsScheme.of a.symm

end AlgebraicGeometry.AlgebraicSpace.IsScheme
