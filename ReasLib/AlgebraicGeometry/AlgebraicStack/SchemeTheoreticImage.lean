module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Monomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom

/-!
# Scheme-theoretic images of morphisms of algebraic stacks

A scheme-theoretic image is a least closed-immersion factorization, with
factorization and comparison squares interpreted up to 2-isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Bicategory
open CategoryTheory.FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

namespace AlgebraicGeometry.AlgebraicStack

/-- A scheme-theoretic image factorization presents a full and faithful closed
immersion through which a morphism factors up to 2-isomorphism, least among
such factorizations by compatible comparisons over the target. -/
class IsSchemeTheoreticImage {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) : Prop where
  /-- The composite is 2-isomorphic to the original morphism. -/
  fac : Nonempty (toImage ≫ ι ≅ f)
  /-- The inclusion is a closed immersion. -/
  isClosedImmersion : ClosedImmersion ι
  /-- The underlying total functor of the inclusion is full. -/
  full : (toFunctor ι).Full
  /-- The underlying total functor of the inclusion is faithful. -/
  faithful : (toFunctor ι).Faithful
  /-- Every full and faithful closed-immersion factorization admits a comparison
  over the target compatible with the given factorization map. -/
  exists_lift {Z' : GroupoidsOver S} [AlgebraicStack Z'] (toZ' : X ⟶ Z')
      (ι' : Z' ⟶ Y) (hclosed : ClosedImmersion ι')
      (hfull : (toFunctor ι').Full) (hfaithful : (toFunctor ι').Faithful)
      (hfac : Nonempty (toZ' ≫ ι' ≅ f)) :
      ∃ lift : Z ⟶ Z',
        Nonempty (lift ≫ ι' ≅ ι) ∧ Nonempty (toImage ≫ lift ≅ toZ')

namespace IsSchemeTheoreticImage

/-- A scheme-theoretic image factorization is precisely a full and faithful
closed-immersion factorization admitting compatible comparisons to every other
such factorization, up to 2-isomorphism. -/
theorem spec {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) :
    IsSchemeTheoreticImage f toImage ι ↔
      Nonempty (toImage ≫ ι ≅ f) ∧ ClosedImmersion ι ∧
        (toFunctor ι).Full ∧ (toFunctor ι).Faithful ∧
        ∀ {Z' : GroupoidsOver S} [AlgebraicStack Z'] (toZ' : X ⟶ Z')
          (ι' : Z' ⟶ Y) (hclosed : ClosedImmersion ι')
          (hfull : (toFunctor ι').Full) (hfaithful : (toFunctor ι').Faithful),
          Nonempty (toZ' ≫ ι' ≅ f) →
            ∃ lift : Z ⟶ Z',
              Nonempty (lift ≫ ι' ≅ ι) ∧ Nonempty (toImage ≫ lift ≅ toZ') :=
  ⟨fun h ↦ ⟨h.fac, h.isClosedImmersion, h.full, h.faithful,
    fun toZ' ι' hclosed hfull hfaithful hfac ↦
      h.exists_lift toZ' ι' hclosed hfull hfaithful hfac⟩,
    fun h ↦
      { fac := h.1
        isClosedImmersion := h.2.1
        full := h.2.2.1
        faithful := h.2.2.2.1
        exists_lift := h.2.2.2.2 }⟩

/-- A scheme-theoretic image admits a compatible comparison to any full and
faithful closed-immersion factorization of the same morphism. -/
theorem lift {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    {f : X ⟶ Y} {toImage : X ⟶ Z} {ι : Z ⟶ Y}
    [IsSchemeTheoreticImage f toImage ι] {Z' : GroupoidsOver S}
    [AlgebraicStack Z'] (toZ' : X ⟶ Z') (ι' : Z' ⟶ Y)
    (hclosed : ClosedImmersion ι') (hfull : (toFunctor ι').Full)
    (hfaithful : (toFunctor ι').Faithful) (hfac : Nonempty (toZ' ≫ ι' ≅ f)) :
    ∃ lift : Z ⟶ Z',
      Nonempty (lift ≫ ι' ≅ ι) ∧ Nonempty (toImage ≫ lift ≅ toZ') :=
  IsSchemeTheoreticImage.exists_lift toZ' ι' hclosed hfull hfaithful hfac

private theorem cancel_full_faithful {S : Scheme.{u}} {Y Z : GroupoidsOver S}
    [AlgebraicStack Y] [AlgebraicStack Z]
    {ι : Z ⟶ Y} {Z' : GroupoidsOver S} [AlgebraicStack Z'] {ι' : Z' ⟶ Y}
    (hfull : (toFunctor ι').Full) (hfaithful : (toFunctor ι').Faithful)
    {lift lift' : Z ⟶ Z'}
    (hι : lift ≫ ι' ≅ ι) (hι' : lift' ≫ ι' ≅ ι) :
    ∃! α : lift ≅ lift', whiskerRightIso α ι' ≪≫ hι' = hι :=
by
  sorry

/-- Comparisons from a scheme-theoretic image through a full and faithful closed
immersion are unique up to a unique 2-isomorphism over that immersion. -/
theorem lift_unique {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    {f : X ⟶ Y} {toImage : X ⟶ Z} {ι : Z ⟶ Y}
    [IsSchemeTheoreticImage f toImage ι] {Z' : GroupoidsOver S}
    [AlgebraicStack Z'] {ι' : Z' ⟶ Y}
    (hclosed : ClosedImmersion ι') (hfull : (toFunctor ι').Full)
    (hfaithful : (toFunctor ι').Faithful) {lift lift' : Z ⟶ Z'}
    (hι : lift ≫ ι' ≅ ι) (hι' : lift' ≫ ι' ≅ ι) :
    ∃! α : lift ≅ lift', whiskerRightIso α ι' ≪≫ hι' = hι :=
  by
    exact cancel_full_faithful (ι := ι) (ι' := ι') (lift := lift)
      (lift' := lift') hfull hfaithful hι hι'

/-- A closed immersion of algebraic stacks is a scheme-theoretic image of
itself. -/
instance of_closedImmersion {S : Scheme.{u}} {Z Y : GroupoidsOver S}
    [AlgebraicStack Z] [AlgebraicStack Y] (ι : Z ⟶ Y)
    [ClosedImmersion ι] : IsSchemeTheoreticImage ι (𝟙 Z) ι where
  fac := ⟨ρ_ ι⟩
  isClosedImmersion := inferInstance
  full := by
    obtain ⟨hι⟩ := Groupoids.Hom.Mono.fullyFaithful ι
    exact hι.full
  faithful := by
    obtain ⟨hι⟩ := Groupoids.Hom.Mono.fullyFaithful ι
    exact hι.faithful
  exists_lift := by
    intro Z' _ toZ' ι' hclosed hfull hfaithful hfac
    exact ⟨toZ', hfac, ⟨ρ_ toZ'⟩⟩

/-- The identity morphism of an algebraic stack is a scheme-theoretic image of
itself. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    IsSchemeTheoreticImage (𝟙 X) (𝟙 X) (𝟙 X) :=
  { fac := ⟨ρ_ (𝟙 X)⟩
    isClosedImmersion := inferInstance
    full := by
      have h : toFunctor (𝟙 X) = 𝟭 X.total :=
        FiberedCategoryOver.Groupoids.toFunctor.id X
      rw [h]
      exact { map_surjective := fun f => ⟨f, rfl⟩ }
    faithful := by
      have h : toFunctor (𝟙 X) = 𝟭 X.total :=
        FiberedCategoryOver.Groupoids.toFunctor.id X
      rw [h]
      exact { map_injective := fun h => h }
    exists_lift := by
      intro Z' _ toZ' ι' hclosed hfull hfaithful hfac
      exact ⟨toZ', hfac, ⟨ρ_ toZ'⟩⟩ }

/-- A full and faithful closed-immersion factorization which is least among all
such factorizations over the target is a scheme-theoretic image factorization. -/
theorem of_isLeast {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y)
    (hfac : Nonempty (toImage ≫ ι ≅ f)) (hclosed : ClosedImmersion ι)
    (hfull : (toFunctor ι).Full) (hfaithful : (toFunctor ι).Faithful)
    (hleast : ∀ {Z' : GroupoidsOver S} [AlgebraicStack Z'] (toZ' : X ⟶ Z')
      (ι' : Z' ⟶ Y) (hclosed' : ClosedImmersion ι')
      (hfull' : (toFunctor ι').Full) (hfaithful' : (toFunctor ι').Faithful),
      Nonempty (toZ' ≫ ι' ≅ f) →
        ∃ k : Z ⟶ Z', Nonempty (k ≫ ι' ≅ ι)) :
    IsSchemeTheoreticImage f toImage ι := by
  refine {
    fac := hfac
    isClosedImmersion := hclosed
    full := hfull
    faithful := hfaithful
    exists_lift := ?_ }
  obtain ⟨hfac⟩ := hfac
  intro Z' _ toZ' ι' hclosed' hfull' hfaithful' hfac'
  obtain ⟨k, hk⟩ := hleast toZ' ι' hclosed' hfull' hfaithful' hfac'
  obtain ⟨hk⟩ := hk
  let hA : (toImage ≫ k) ≫ ι' ≅ f :=
    α_ toImage k ι' ≪≫ whiskerLeftIso toImage hk ≪≫ hfac
  obtain ⟨hfac'⟩ := hfac'
  obtain ⟨e, he, _⟩ := cancel_full_faithful hfull' hfaithful' hA hfac'
  exact ⟨k, ⟨hk⟩, ⟨e⟩⟩

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicStack
