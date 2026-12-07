module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Mk
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Construction.Equivalence
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections

/-!
# Separated morphisms of CohStack-sized groupoid fibrations

A 1-morphism in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
is separated when its relative 2-diagonal is representable by algebraic spaces
and proper on scheme-slice representing morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

/-- A 1-morphism of categories fibred in groupoids over `Over S`, in the
Hom-universe of `CohStack.toGroupoids`, is separated when its relative
2-diagonal is representable by algebraic spaces and proper on scheme-slice
representing morphisms. -/
class Separated {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) : Prop where
  /-- The relative 2-diagonal is representable by algebraic spaces. -/
  representable_diagonal :
    Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal f)
  /-- The relative 2-diagonal is proper. -/
  proper_diagonal : has (@AlgebraicSpace.Proper S) (diagonal f)

namespace diagonal

/-- Transport a specified representing projection across an equivalence of
its target, retaining the projection triangle and the test scheme. -/
theorem representsBaseChange_iff_of_target_equivalence {S : Scheme.{u}}
    {X Y Y' : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) (f' : X ⟶ Y') (e : Y ≌ Y') (sq : f ≫ e.hom ≅ f')
    {U : Over S} (y : Classifying.slice U ⟶ Y) (y' : Classifying.slice U ⟶ Y')
    (hy : y ≫ e.hom ≅ y') (F : AlgebraicSpace S) (p : F ⟶ AlgebraicSpace.ofOver U) :
    Classifying.RepresentsBaseChange f y F p ↔
      Classifying.RepresentsBaseChange f' y' F p := by
  let ec : (⟨_, _, _, y, f⟩ : Bicategory.Cospan _) ≌ (⟨_, _, _, y', f'⟩ : Bicategory.Cospan _) :=
    Bicategory.Cospan.equivalenceMk (Bicategory.Equivalence.id _) (Bicategory.Equivalence.id _)
      e ((λ_ y') ≪≫ hy.symm) ((λ_ f') ≪≫ sq.symm)
  let ep := CategoryTheory.TwoFibreProduct.pseudofunctor.mapEquivalence.{u + 1, u, u + 1, u + 1} ec
  have hp : ep.hom ≫ CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y' f' ≅
      CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y f := by
    dsimp only [ep]
    rw [CategoryTheory.TwoFibreProduct.pseudofunctor.mapEquivalence.hom]
    exact CategoryTheory.TwoFibreProduct.map.fstIso
      (Bicategory.Cospan.Hom.toCospanTransform ec.hom) ≪≫
        (by simpa [ec, Bicategory.Equivalence.id] using (ρ_ (CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y f)))
  constructor
  · rintro ⟨r, ⟨hr⟩⟩
    refine ⟨ep.symm.trans r, ⟨?_⟩⟩
    exact (α_ ep.inv r.hom (Classifying.toGroupoids.map p ≫ (Classifying.ofOverSliceEquiv U).hom)) ≪≫
      whiskerLeftIso ep.inv hr ≪≫ whiskerLeftIso ep.inv hp.symm ≪≫
      (α_ ep.inv ep.hom (CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y' f')).symm ≪≫
      whiskerRightIso ep.counit (CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y' f') ≪≫
      (λ_ (CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y' f'))
  · rintro ⟨r, ⟨hr⟩⟩
    refine ⟨ep.trans r, ⟨?_⟩⟩
    exact (α_ ep.hom r.hom (Classifying.toGroupoids.map p ≫ (Classifying.ofOverSliceEquiv U).hom)) ≪≫
      whiskerLeftIso ep.hom hr ≪≫ hp

/-- Relative representability is unchanged by an equivalence of the target
with a specified commuting comparison. -/
theorem representable_iff_of_target_equivalence {S : Scheme.{u}}
    {X Y Y' : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) (f' : X ⟶ Y') (e : Y ≌ Y') (sq : f ≫ e.hom ≅ f') :
    Classifying.relativelyRepresentableByAlgebraicSpaces f ↔
      Classifying.relativelyRepresentableByAlgebraicSpaces f' := by
  constructor
  · intro h U y'
    obtain ⟨F, p, hp⟩ := h (y' ≫ e.inv)
    refine ⟨F, p, (representsBaseChange_iff_of_target_equivalence f f' e sq
      (y' ≫ e.inv) y' ?_ F p).mp hp⟩
    exact (α_ y' e.inv e.hom) ≪≫ whiskerLeftIso y' e.counit ≪≫ (ρ_ y')
  · intro h U y
    obtain ⟨F, p, hp⟩ := h (y ≫ e.hom)
    exact ⟨F, p, (representsBaseChange_iff_of_target_equivalence f f' e sq
      y (y ≫ e.hom) (Iso.refl _) F p).mpr hp⟩

/-- Every actual representing projection is preserved, so no stability,
locality or representability assumption on the property is necessary. -/
theorem has_iff_of_target_equivalence {S : Scheme.{u}}
    {X Y Y' : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (P : MorphismProperty (AlgebraicSpace S))
    (f : X ⟶ Y) (f' : X ⟶ Y') (e : Y ≌ Y') (sq : f ≫ e.hom ≅ f') :
    has P f ↔ has P f' := by
  constructor
  · intro h U y' F p hp
    apply h (y' ≫ e.inv) F p
    apply (representsBaseChange_iff_of_target_equivalence f f' e sq
      (y' ≫ e.inv) y' ?_ F p).mpr hp
    exact (α_ y' e.inv e.hom) ≪≫ whiskerLeftIso y' e.counit ≪≫ (ρ_ y')
  · intro h U y F p hp
    exact h (y ≫ e.hom) F p
      ((representsBaseChange_iff_of_target_equivalence f f' e sq
        y (y ≫ e.hom) (Iso.refl _) F p).mp hp)

/-- Changing the total Hom universe commutes with representability of the
canonical relative diagonal. The comparison equivalence has the specified
componentwise forward and reverse maps and preserves both projections. -/
theorem homULiftMap_representable_iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Classifying.relativelyRepresentableByAlgebraicSpaces
        (diagonal (Classifying.homULiftMap f)) ↔
      Classifying.relativelyRepresentableByAlgebraicSpaces
        (Classifying.homULiftMap
          (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f)) := by
  exact representable_iff_of_target_equivalence _ _ (homULiftSelfProductEquiv f)
    (homULiftDiagonalComparisonIso f)

/-- Properness on representing scheme-slice morphisms of the canonical
relative diagonal is unchanged by the total Hom-universe lift. -/
theorem homULiftMap_proper_iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    has (@AlgebraicSpace.Proper S) (diagonal (Classifying.homULiftMap f)) ↔
      AlgebraicGeometry.Groupoids.Hom.has (@AlgebraicSpace.Proper S)
        (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f) := by
  exact (has_iff_of_target_equivalence (@AlgebraicSpace.Proper S) _ _
    (homULiftSelfProductEquiv f) (homULiftDiagonalComparisonIso f)).trans
      (has_homULiftMap_iff (@AlgebraicSpace.Proper S)
        (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f))

end diagonal

namespace Separated

/-- The identity 1-morphism of a category fibred in groupoids is separated. -/
instance id {S : Scheme.{u}}
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} :
    Separated (𝟙 X) :=
  sorry

/-- A 1-morphism is separated if and only if its relative 2-diagonal is
representable by algebraic spaces and proper. -/
theorem iff {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    Separated f ↔
      Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal f) ∧
        has (@AlgebraicSpace.Proper S) (diagonal f) :=
  ⟨fun h ↦ ⟨h.representable_diagonal, h.proper_diagonal⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

/-- The relative 2-diagonal of a separated 1-morphism is representable by
algebraic spaces and proper. -/
theorem spec {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [Separated f] :
    Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal f) ∧
      has (@AlgebraicSpace.Proper S) (diagonal f) :=
  ⟨Separated.representable_diagonal, Separated.proper_diagonal⟩

/-- For algebraic source and target, the CohStack-sized separatedness
condition on the canonical Hom lift is exactly the shared algebraic-stack
condition (Stacks, Tag 04YW). The arbitrary-groupoid definition above is
retained; algebraicity supplies representability of the relative diagonal. -/
theorem homULiftMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicGeometry.AlgebraicStack X] [AlgebraicGeometry.AlgebraicStack Y]
    (f : X ⟶ Y) :
    Separated (Classifying.homULiftMap f) ↔
      AlgebraicGeometry.AlgebraicStack.Separated f := by
  constructor
  · intro h
    exact ⟨(diagonal.homULiftMap_proper_iff f).mp h.proper_diagonal⟩
  · intro h
    refine ⟨?_, (diagonal.homULiftMap_proper_iff f).mpr h.proper_diagonal⟩
    apply (diagonal.homULiftMap_representable_iff f).mpr
    apply (Classifying.homULiftMap_representable_iff
      (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f)).mpr
    exact AlgebraicGeometry.AlgebraicStack.relativelyRepresentable_diagonal f

end Separated

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
