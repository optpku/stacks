module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford

/-!
# Deligne–Mumford stacks in the Hom-universe of `CohStack.toGroupoids`

A Deligne–Mumford stack in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
is an algebraic stack that admits a scheme atlas which is representable by algebraic
spaces, étale, and surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- A Deligne–Mumford stack over a scheme `S`, in the Hom-universe of
`CohStack.toGroupoids`, is an algebraic stack over `S` that admits a scheme
atlas which is representable by algebraic spaces, étale, and surjective. -/
class DeligneMumfordStack {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) : Prop
    extends AlgebraicStack X where
  /-- There is a scheme `U` over `S` and a representable étale surjective
  1-morphism `Classifying.slice U ⟶ X`. -/
  existsEtaleSurjectiveAtlas :
    ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
      Classifying.relativelyRepresentableByAlgebraicSpaces p ∧
        Hom.has (@AlgebraicSpace.Etale S) p ∧ Classifying.Surjective p

namespace DeligneMumfordStack

/-- The canonical slice fibration of a scheme over `S` is a Deligne–Mumford
stack. -/
instance slice {S : Scheme.{u}} (U : Over S) :
    DeligneMumfordStack (Classifying.slice U) :=
  sorry

/-- The groupoid fibration of an algebraic space is a Deligne–Mumford stack. -/
instance ofAlgebraicSpace {S : Scheme.{u}} (F : AlgebraicSpace S) :
    DeligneMumfordStack (Classifying.toGroupoids F) :=
  sorry

/-- An algebraic stack with a representable étale surjective scheme atlas is a
Deligne–Mumford stack. -/
theorem of_etale_atlas {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [AlgebraicStack X]
    (h : ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
      Classifying.relativelyRepresentableByAlgebraicSpaces p ∧
        Hom.has (@AlgebraicSpace.Etale S) p ∧ Classifying.Surjective p) :
    DeligneMumfordStack X where
  toAlgebraicStack := inferInstance
  existsEtaleSurjectiveAtlas := h

/-- Being a Deligne–Mumford stack is equivalent to being an algebraic stack
that admits a representable étale surjective scheme atlas. -/
theorem iff {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    DeligneMumfordStack X ↔
      AlgebraicStack X ∧
        ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
          Classifying.relativelyRepresentableByAlgebraicSpaces p ∧
            Hom.has (@AlgebraicSpace.Etale S) p ∧ Classifying.Surjective p :=
  ⟨fun h ↦ ⟨h.toAlgebraicStack, h.existsEtaleSurjectiveAtlas⟩,
    fun h ↦ { toAlgebraicStack := h.1, existsEtaleSurjectiveAtlas := h.2 }⟩

/-- A Deligne–Mumford stack admits a representable étale surjective scheme
atlas. -/
theorem exists_etale_surjective_atlas {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [DeligneMumfordStack X] :
    ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
      Classifying.relativelyRepresentableByAlgebraicSpaces p ∧
        Hom.has (@AlgebraicSpace.Etale S) p ∧ Classifying.Surjective p :=
  DeligneMumfordStack.existsEtaleSurjectiveAtlas

/-- The defining clauses of a Deligne–Mumford stack: an algebraic stack together
with a representable étale surjective scheme atlas. -/
theorem spec {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [DeligneMumfordStack X] :
    AlgebraicStack X ∧
      ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
        Classifying.relativelyRepresentableByAlgebraicSpaces p ∧
          Hom.has (@AlgebraicSpace.Etale S) p ∧ Classifying.Surjective p :=
  (iff X).mp inferInstance

/-- A specified equivalence over the original site identifies the CohStack
and shared Deligne–Mumford conditions. Both conditions use a representable,
étale, surjective scheme atlas; no atlas or quasi-inverse is selected here. -/
theorem iff_shared_of_basedEquivalence {S : Scheme.{u}} (X : GroupoidsOver S)
    (Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (hF : F.IsEquivalence) :
    DeligneMumfordStack Y ↔ AlgebraicGeometry.DeligneMumfordStack X := sorry

/-- Raising the total Hom universe preserves and reflects the shared
Deligne–Mumford condition. The lift goes from small to large Hom types. -/
theorem homULift_iff {S : Scheme.{u}} (X : GroupoidsOver S) :
    DeligneMumfordStack (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X) ↔
      AlgebraicGeometry.DeligneMumfordStack X := by
  let Y := Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X
  let F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory :=
    { toFunctor := (ULiftHom.up : X.total ⥤ ULiftHom.{u + 1} X.total), w := rfl }
  let G : Y.toBasedCategory ⥤ᵇ X.toBasedCategory :=
    { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total), w := rfl }
  have hF : F.IsEquivalence :=
    ⟨⟨{ inverse := G, unitIso := eqToIso rfl, counitIso := eqToIso rfl }⟩⟩
  exact iff_shared_of_basedEquivalence X Y F hF

/-- A shared Deligne–Mumford stack is Deligne–Mumford after the canonical
Hom-universe lift. -/
instance homULift {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicGeometry.DeligneMumfordStack X] :
    DeligneMumfordStack (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X) :=
  (homULift_iff X).mpr inferInstance

/-- For a large-Hom groupoid fibration with supplied local smallness, the
native small-Hom model carries exactly the shared Deligne–Mumford condition. -/
theorem iff_smallGroupoids {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] :
    DeligneMumfordStack X ↔ AlgebraicGeometry.DeligneMumfordStack (smallGroupoids X) :=
  iff_shared_of_basedEquivalence (smallGroupoids X) X (smallComparison X)
    (smallComparison_isEquivalence X)

end DeligneMumfordStack

end AlgebraicGeometry.AlgebraicSpace.CohStack
