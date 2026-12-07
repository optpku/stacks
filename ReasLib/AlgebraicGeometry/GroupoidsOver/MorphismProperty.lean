module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Mk
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Construction.Equivalence

/-!
# Smooth and surjective morphisms of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is smooth (resp. surjective) when every
representing morphism of algebraic spaces `Fy ⟶ ofOver U` is smooth
(resp. surjective).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

set_option backward.isDefEq.respectTransparency false in
/-- An invertible 2-cell changes neither a representing space nor its
projection. Only the equivalence to the slice base change changes. -/
theorem representsBaseChange_iff_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {f g : X ⟶ Y} (e : f ≅ g) {U : Over S} (y : GroupoidsOver.slice U ⟶ Y)
    (F : AlgebraicSpace S) (p : F ⟶ AlgebraicSpace.ofOver U) :
    RepresentsBaseChange f y F p ↔ RepresentsBaseChange g y F p := by
  suffices h : ∀ {f g : X ⟶ Y} (e : f ≅ g),
      RepresentsBaseChange g y F p → RepresentsBaseChange f y F p from
    ⟨h e.symm, h e⟩
  intro f g e hg
  rcases hg with ⟨r, ⟨hr⟩⟩
  let C₁ : Bicategory.Cospan (GroupoidsOver S) := ⟨GroupoidsOver.slice U, X, Y, y, f⟩
  let C₂ : Bicategory.Cospan (GroupoidsOver S) := ⟨GroupoidsOver.slice U, X, Y, y, g⟩
  let c : C₁ ≌ C₂ := Bicategory.Cospan.equivalenceMk
    (Bicategory.Equivalence.id (GroupoidsOver.slice U))
    (Bicategory.Equivalence.id X) (Bicategory.Equivalence.id Y)
    ((λ_ y) ≪≫ (ρ_ y).symm)
    ((λ_ g) ≪≫ e.symm ≪≫ (ρ_ f).symm)
  let a := TwoFibreProduct.pseudofunctor.mapEquivalence.{u + 1, u, u + 1, u}
    (P := BasedCategory.isFiberedInGroupoids (Over S)) c
  refine ⟨a.trans r, ⟨?_⟩⟩
  exact (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso a.hom hr ≪≫
    TwoFibreProduct.map.fstIso (Bicategory.Cospan.Hom.toCospanTransform c.hom) ≪≫
    (ρ_ _)


/-- Representability is invariant under an invertible 2-cell. This is a
proposition about all models, without selecting a model. -/
theorem representable_iff_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {f g : X ⟶ Y} (e : f ≅ g) :
    relativelyRepresentableByAlgebraicSpaces f ↔
      relativelyRepresentableByAlgebraicSpaces g := by
  constructor
  · intro h U y
    obtain ⟨F, p, hp⟩ := h y
    exact ⟨F, p, (representsBaseChange_iff_of_iso e y F p).mp hp⟩
  · intro h U y
    obtain ⟨F, p, hp⟩ := h y
    exact ⟨F, p, (representsBaseChange_iff_of_iso e y F p).mpr hp⟩

/-- All projection tests are unchanged by an invertible 2-cell. No stability
or locality hypothesis on `P` is needed. -/
theorem has.iff_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) {f g : X ⟶ Y} (e : f ≅ g) :
    has P f ↔ has P g := by
  constructor
  · intro h U y F p hp
    exact h y F p ((representsBaseChange_iff_of_iso e y F p).mpr hp)
  · intro h U y F p hp
    exact h y F p ((representsBaseChange_iff_of_iso e y F p).mp hp)


/-- A 1-morphism of categories fibred in groupoids over `Over S` is smooth when
it is representable by algebraic spaces and every representing morphism
`fy : Fy ⟶ ofOver U` is a smooth morphism of algebraic spaces. -/
abbrev Smooth {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) : Prop :=
  GroupoidsOver.Representability.HasProperty.{u, u + 1, u}
    GroupoidsOver.slice AlgebraicSpace.toGroupoids
    (fun f ↦ AlgebraicSpace.toGroupoids.map f) AlgebraicSpace.ofOverSliceEquiv
    (@AlgebraicSpace.Smooth S) f

/-- A 1-morphism of categories fibred in groupoids over `Over S` is surjective
when it is representable by algebraic spaces and every representing morphism
`fy : Fy ⟶ ofOver U` is a surjective morphism of algebraic spaces. -/
abbrev Surjective {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) : Prop :=
  GroupoidsOver.Representability.HasProperty.{u, u + 1, u}
    GroupoidsOver.slice AlgebraicSpace.toGroupoids
    (fun f ↦ AlgebraicSpace.toGroupoids.map f) AlgebraicSpace.ofOverSliceEquiv
    (@AlgebraicSpace.Surjective S) f

namespace Smooth

/-- Smoothness is invariant under an invertible 2-cell. -/
theorem iff_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {f g : X ⟶ Y} (e : f ≅ g) : Smooth f ↔ Smooth g := by
  constructor
  · intro h
    exact ⟨(representable_iff_of_iso e).mp h.representable,
      (has.iff_of_iso (@AlgebraicSpace.Smooth S) e).mp h.of_represents⟩
  · intro h
    exact ⟨(representable_iff_of_iso e).mpr h.representable,
      (has.iff_of_iso (@AlgebraicSpace.Smooth S) e).mpr h.of_represents⟩

/-- Precomposition by a smooth morphism of schemes preserves smoothness of
a represented slice morphism. No stack hypothesis is required. -/
theorem precomp_overMap {S : Scheme.{u}} {X : GroupoidsOver S} {U V : Over S}
    (f : V ⟶ U) (g : GroupoidsOver.slice U ⟶ X)
    [AlgebraicGeometry.Smooth f.left] [Smooth g] :
    Smooth (FiberedCategoryOver.Groupoids.overMap f ≫ g) := by
  sorry

/-- Compatibility constructor for the common representable-property class. -/
abbrev mk {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y}
    (hr : relativelyRepresentableByAlgebraicSpaces f)
    (hp : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
      (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      RepresentsBaseChange f y Fy fy → AlgebraicSpace.Smooth fy) :
    Smooth f := ⟨hr, hp⟩

/-- The common class retains the original representability projection. -/
theorem representable {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y} [Smooth f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  GroupoidsOver.Representability.HasProperty.representable (@AlgebraicSpace.Smooth S)

/-- The common class retains the original property projection. -/
theorem of_represents {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y} [Smooth f]
    ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U)
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Smooth fy :=
  GroupoidsOver.Representability.HasProperty.of_represents y Fy fy h

/-- For a 1-morphism representable by algebraic spaces, the named smoothness
class is equivalent to testing smoothness on every representing morphism.

Stacks, Tag 03YK:
`source/stacks-official-a04446e57ec1/additional-sources-1.md:3842-3863`.
The representability hypothesis is needed because `has` only tests existing
representations. -/
theorem iff_has {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (hf : relativelyRepresentableByAlgebraicSpaces f) :
    Smooth f ↔ has (@AlgebraicSpace.Smooth S) f := by
  constructor
  · intro h
    exact h.of_represents
  · intro h
    exact ⟨hf, h⟩

/-- The identity 1-morphism of a category fibred in groupoids is smooth. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : Smooth (𝟙 X) := sorry

/-- A representing morphism of algebraic spaces for a smooth 1-morphism is
smooth. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) [Smooth f]
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.Smooth fy := of_represents y Fy fy h

/-- A smooth 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [Smooth f] : relativelyRepresentableByAlgebraicSpaces f := representable

end Smooth

namespace Surjective

/-- Compatibility constructor for the common representable-property class. -/
abbrev mk {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y}
    (hr : relativelyRepresentableByAlgebraicSpaces f)
    (hp : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
      (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      RepresentsBaseChange f y Fy fy → AlgebraicSpace.Surjective fy) :
    Surjective f := ⟨hr, hp⟩

/-- The common class retains the original representability projection. -/
theorem representable {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y} [Surjective f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  GroupoidsOver.Representability.HasProperty.representable (@AlgebraicSpace.Surjective S)

/-- The common class retains the original property projection. -/
theorem of_represents {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y} [Surjective f]
    ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U)
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Surjective fy :=
  GroupoidsOver.Representability.HasProperty.of_represents y Fy fy h

/-- The identity 1-morphism of a category fibred in groupoids is surjective. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : Surjective (𝟙 X) := sorry

/-- A representing morphism of algebraic spaces for a surjective 1-morphism is
surjective. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) [Surjective f]
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.Surjective fy := sorry

/-- A surjective 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [Surjective f] : relativelyRepresentableByAlgebraicSpaces f :=
  sorry

end Surjective

end AlgebraicGeometry.Groupoids.Hom
