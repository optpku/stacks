module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SchemeBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.CategoryTheory.MorphismProperty.RepresentedTests
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf

/-!
# Representable morphisms of groupoid fibrations having a morphism property

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` has a
property `P` of morphisms of algebraic spaces when every scheme-slice
representing morphism has `P`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

set_option backward.isDefEq.respectTransparency false in
/-- Two space models of the same base change are isomorphic over the test
scheme. The full-faithfulness comparison retains the projection triangles. -/
theorem representsBaseChange_iso {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y}
    {U : Over S} {y : GroupoidsOver.slice U ⟶ Y}
    {F G : AlgebraicSpace S} {p : F ⟶ AlgebraicSpace.ofOver U}
    {q : G ⟶ AlgebraicSpace.ofOver U}
    (hp : RepresentsBaseChange f y F p) (hq : RepresentsBaseChange f y G q) :
    ∃ i : F ≅ G, i.hom ≫ q = p := by
  rcases hp with ⟨eF, ⟨hF⟩⟩
  rcases hq with ⟨eG, ⟨hG⟩⟩
  let T := AlgebraicSpace.toGroupoids.functor S
  let iF := Bicategory.HomotopyCategory.isoOfEquivalence eF
  let iG := Bicategory.HomotopyCategory.isoOfEquivalence eG
  let i := T.preimageIso (iF.symm ≪≫ iG)
  refine ⟨i, T.map_injective ?_⟩
  have hFp := Bicategory.HomotopyCategory.mkHom.eq_iff_isomorphic.mpr ⟨hF⟩
  have hGp := Bicategory.HomotopyCategory.mkHom.eq_iff_isomorphic.mpr ⟨hG⟩
  simp only [Bicategory.HomotopyCategory.mkHom.comp] at hFp
  change iF.hom ≫ (T.map p ≫ _) = _ at hFp
  simp only [Bicategory.HomotopyCategory.mkHom.comp] at hGp
  change iG.hom ≫ (T.map q ≫ _) = _ at hGp
  rw [T.map_comp]
  change T.map i.hom ≫ T.map q = T.map p
  have hi : T.map i.hom = iF.inv ≫ iG.hom := by
    exact T.map_preimage _
  rw [hi]
  let iU := Bicategory.HomotopyCategory.isoOfEquivalence (AlgebraicSpace.ofOverSliceEquiv U)
  letI : IsIso (Bicategory.HomotopyCategory.mkHom (AlgebraicSpace.ofOverSliceEquiv U).hom) :=
    inferInstanceAs (IsIso iU.hom)
  apply (cancel_mono (Bicategory.HomotopyCategory.mkHom
    (AlgebraicSpace.ofOverSliceEquiv U).hom)).mp
  rw [Category.assoc, Category.assoc, hGp, ← hFp]
  simp

/-- An isomorphism-invariant property is independent of the chosen space model. -/
theorem representsBaseChange_property_iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {F G : AlgebraicSpace S}
    {p : F ⟶ AlgebraicSpace.ofOver U} {q : G ⟶ AlgebraicSpace.ofOver U}
    (P : MorphismProperty (AlgebraicSpace S)) [P.RespectsIso]
    (hp : RepresentsBaseChange f y F p) (hq : RepresentsBaseChange f y G q) :
    P p ↔ P q := by
  obtain ⟨i, hi⟩ := representsBaseChange_iso hp hq
  rw [← hi, P.cancel_left_of_respectsIso]

/-- A slice base-change model includes its actual projection and the full
existing representation predicate, including the projection triangle. -/
structure RepresentedModel {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) where
  space : AlgebraicSpace S
  hom : space ⟶ AlgebraicSpace.ofOver U
  represents : RepresentsBaseChange f y space hom

/-- All scheme-slice tests and all algebraic-space representations of them.
No representing space or equivalence is selected. -/
def spaceTests (S : Scheme.{u}) :
    MorphismProperty.TestFamily (AlgebraicSpace S) (GroupoidsOver S) where
  Test := fun {_ Y} _ ↦ Σ U : Over S, GroupoidsOver.slice U ⟶ Y
  Model := fun f a ↦ RepresentedModel f a.2
  projection := fun b ↦ Arrow.mk b.hom

/-- The generic existence predicate is precisely the existing representability. -/
theorem spaceTests_representable_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    (spaceTests S).representable f ↔ relativelyRepresentableByAlgebraicSpaces f := by
  constructor
  · intro h U y
    obtain ⟨b⟩ := h ⟨U, y⟩
    exact ⟨b.space, b.hom, b.represents⟩
  · rintro h ⟨U, y⟩
    obtain ⟨F, p, hp⟩ := h y
    exact ⟨⟨F, p, hp⟩⟩

/-- A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids over `Over S`
has a morphism property `P` of algebraic spaces when every scheme-slice
representing morphism `fy : Fy ⟶ AlgebraicSpace.ofOver U` satisfies `P`. -/
def has {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) : Prop :=
  ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    RepresentsBaseChange f y Fy fy → P fy

/-- A 1-morphism has `P` if and only if every scheme-slice representing morphism
of algebraic spaces has `P`. -/
theorem has_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) :
    has P f ↔
      ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y) (Fy : AlgebraicSpace S)
        (fy : Fy ⟶ AlgebraicSpace.ofOver U),
        RepresentsBaseChange f y Fy fy → P fy := Iff.rfl

/-- A view of the original `has`, with the same vacuous behavior when a test
has no model. No base-change or locality assumptions are needed. -/
theorem has_iff_spaceTests {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) :
    has P f ↔ (spaceTests S).has P f := by
  constructor
  · rintro h ⟨U, y⟩ b
    exact h y b.space b.hom b.represents
  · intro h U y F p hp
    exact h ⟨U, y⟩ ⟨F, p, hp⟩

/-- The relative core adds precisely representability to the old property. -/
theorem spaceTests_relative_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) :
    (spaceTests S).relative P f ↔
      relativelyRepresentableByAlgebraicSpaces f ∧ has P f := by
  exact and_congr (spaceTests_representable_iff f) (has_iff_spaceTests P f).symm

namespace has

/-- A scheme-slice representing morphism of algebraic spaces for a 1-morphism
that has `P` itself has `P`. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {P : MorphismProperty (AlgebraicSpace S)} {f : X ⟶ Y} (hf : has P f)
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    P fy :=
  hf y Fy fy h

/-- A 1-morphism has `P` if every scheme-slice representing morphism of algebraic
spaces has `P`. -/
theorem of {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {P : MorphismProperty (AlgebraicSpace S)} {f : X ⟶ Y}
    (h : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y) (Fy : AlgebraicSpace S)
      (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      RepresentsBaseChange f y Fy fy → P fy) : has P f := h

end has

/-- For a morphism representable by schemes, scheme models suffice to test
any isomorphism-invariant property of space projections. No locality or
base-change stability hypothesis on the property is needed. -/
theorem has.iff_schemeBaseChanges {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {f : X ⟶ Y} (P : MorphismProperty (AlgebraicSpace S)) [P.RespectsIso]
    (hrep : FiberedCategoryOver.Groupoids.relativelyRepresentable f) :
    has P f ↔ ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
      (W : Over S) (π : W ⟶ U),
      RepresentsSchemeBaseChange f y W π → P (AlgebraicSpace.ofOverMap π) := by
  constructor
  · intro h U y W π hπ
    exact h y _ _ hπ.toSpace
  · intro h U y F p hp
    obtain ⟨W, π, hπ⟩ := relativelyRepresentable_schemeBaseChange hrep y
    exact (representsBaseChange_property_iff P hp hπ.toSpace).mpr (h y W π hπ)

/-- Having a morphism property stable under base change and fppf local on the
target is invariant under a 2-commutative square of groupoid fibrations whose
horizontal arrows are equivalences, provided the vertical morphisms are
representable by algebraic spaces. -/
theorem has.iff_of_equivalence {S : Scheme.{u}} {X' X Y' Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (AlgebraicSpace.fppfPrecoverage S)]
    (eX : X' ≌ X) (eY : Y' ≌ Y) (f : X ⟶ Y) (f' : X' ⟶ Y')
    (sq : eX.hom ≫ f ≅ f' ≫ eY.hom)
    (hf : relativelyRepresentableByAlgebraicSpaces f) :
    has P f ↔ has P f' := sorry

/-- A 1-morphism that has a morphism property `P` also has `P'` whenever `P`
implies `P'` on morphisms of algebraic spaces. -/
theorem has.of_le {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {P P' : MorphismProperty (AlgebraicSpace S)}
    {f : X ⟶ Y}
    (h : P ≤ P') (hfP : has P f) : has P' f :=
  fun _ y Fy fy hfy ↦ h fy (hfP y Fy fy hfy)

end AlgebraicGeometry.Groupoids.Hom
