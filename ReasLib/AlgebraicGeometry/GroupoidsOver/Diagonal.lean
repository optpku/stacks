module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.HomPresheaf.Isom
public import ReasLib.CategoryTheory.Fibered.Representable.Slice
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Equivalence
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.TwoFibreProduct
import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.ObjectProperty.Congruence
import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Symmetry.Equivalence

/-!
# Representable diagonal of a category fibred in groupoids

For a category fibred in groupoids over `(Sch/S)_fppf`, representability of the
diagonal by algebraic spaces is equivalent to algebraic-space Isom sheaves,
relative representability of Yoneda slices, and the corresponding statements
for 2-fibre products and for scheme-representable or space-representable test
objects.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The isomorphism presheaf `Isom(x, y)` on `(Over U)^op`, reindexed along
`U.iteratedSliceEquiv` to a presheaf on schemes over `U.left`. -/
def isomorphismPresheaf.overLeft {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (x y : X.p.Fiber U) : (Over U.left)ᵒᵖ ⥤ Type u :=
  U.iteratedSliceEquiv.inverse.op ⋙ Functor.isomorphismPresheaf X.p x y

/-- `overLeft x y` is precomposition of `Functor.isomorphismPresheaf X.p x y`
with the opposite of the iterated-slice inverse. -/
theorem isomorphismPresheaf.overLeft_eq {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (x y : X.p.Fiber U) :
    isomorphismPresheaf.overLeft x y =
      U.iteratedSliceEquiv.inverse.op ⋙ Functor.isomorphismPresheaf X.p x y :=
  rfl

/-- The transported isomorphism presheaf at a pair of fibre objects is an
algebraic space over `U`. -/
def isomorphismPresheaf.isAlgebraicSpaceAt {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (x y : X.p.Fiber U) : Prop :=
  AlgebraicSpace.IsAlgebraicSpace (isomorphismPresheaf.overLeft x y)

/-- Being an algebraic space over `U` means some algebraic space over `U.left`
has functor of points isomorphic to `overLeft x y`. -/
theorem isomorphismPresheaf.isAlgebraicSpaceAt_iff {S : Scheme.{u}}
    {X : GroupoidsOver S} {U : Over S} (x y : X.p.Fiber U) :
    isomorphismPresheaf.isAlgebraicSpaceAt x y ↔
      ∃ F : AlgebraicSpace U.left,
        Nonempty (isomorphismPresheaf.overLeft x y ≅ F.functorOfPoints) :=
  by
    constructor
    · intro h
      letI : AlgebraicSpace.IsAlgebraicSpace
          (isomorphismPresheaf.overLeft x y) := h
      let F : AlgebraicSpace U.left :=
        AlgebraicSpace.ofIsAlgebraicSpace
          (isomorphismPresheaf.overLeft x y)
      exact ⟨F, ⟨Iso.refl _⟩⟩
    · rintro ⟨F, ⟨e⟩⟩
      letI : AlgebraicSpace.IsAlgebraicSpace F.functorOfPoints := F.isAlgebraicSpace
      exact AlgebraicSpace.IsAlgebraicSpace.of_iso e

/-- Every pair of fibre objects has an algebraic-space isomorphism presheaf over
its base. -/
def isomorphismPresheaf.isAlgebraicSpace {S : Scheme.{u}}
    (X : GroupoidsOver S) : Prop :=
  ∀ ⦃U : Over S⦄ (x y : X.p.Fiber U), isomorphismPresheaf.isAlgebraicSpaceAt x y

/-- The global algebraic-space Isom condition unfolds to
`isAlgebraicSpaceAt` at every fibre pair. -/
theorem isomorphismPresheaf.isAlgebraicSpace_iff {S : Scheme.{u}}
    (X : GroupoidsOver S) :
    isomorphismPresheaf.isAlgebraicSpace X ↔
      ∀ ⦃U : Over S⦄ (x y : X.p.Fiber U),
        isomorphismPresheaf.isAlgebraicSpaceAt x y := by
  rfl

/-- Transport a supplied algebraic-space model along an equivalence. -/
private theorem diagonal_space_of_equivalence {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (e : X ≌ Y)
    (hX : IsRepresentableByAlgebraicSpace X) :
    IsRepresentableByAlgebraicSpace Y := by
  rcases hX with ⟨F, ⟨eX⟩⟩
  exact ⟨F, ⟨e.symm.trans eX⟩⟩

/-- A scheme-representable groupoid fibration is represented by the corresponding
scheme viewed as an algebraic space. -/
private theorem diagonal_space_of_representable {S : Scheme.{u}}
    {X : GroupoidsOver S} (hX : FiberedCategoryOver.Groupoids.IsRepresentable X) :
    IsRepresentableByAlgebraicSpace X := by
  rcases hX with ⟨U, ⟨e⟩⟩
  exact ⟨AlgebraicSpace.ofOver U, ⟨e.trans (AlgebraicSpace.ofOverSliceEquiv U).symm⟩⟩

/-- Recover the required projection triangle from algebraic-space models of the
slice base-change apices. The morphism of spaces is recovered from the actual
first projection, rather than selected independently of it. -/
private theorem diagonal_relative_of_apex_tests {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (h : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y),
      IsRepresentableByAlgebraicSpace
        (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f)) :
    relativelyRepresentableByAlgebraicSpaces f := by
  intro U y
  rcases h y with ⟨F, ⟨e⟩⟩
  let eU := AlgebraicSpace.ofOverSliceEquiv U
  let fy := AlgebraicSpace.toGroupoids.recover e eU.symm (TwoFibreProduct.fst y f)
  obtain ⟨t⟩ := AlgebraicSpace.toGroupoids.InducesHom.recover
    e eU.symm (TwoFibreProduct.fst y f)
  refine ⟨F, fy, e, ⟨?_⟩⟩
  exact (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso t.symm eU.hom ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ eU.counit ≪≫
    Bicategory.rightUnitor _

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if for every scheme `U` over `S` and objects `x, y` of the
fibre `X_U`, the sheaf `Isom(x, y)` is an algebraic space over `U`. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_isom
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      isomorphismPresheaf.isAlgebraicSpace X :=
  sorry

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if for every scheme `U` over `S` and object `x` of the fibre
`X_U`, the associated 1-morphism `YonedaSlice.representative x` is representable
by algebraic spaces. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ ⦃U : Over S⦄ (x : X.p.Fiber U),
        relativelyRepresentableByAlgebraicSpaces (YonedaSlice.representative x) :=
  sorry

/-- If the diagonal of `X` is representable by algebraic spaces, then every
Yoneda slice 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentableByAlgebraicSpaces.yoneda_of_diagonal
    {S : Scheme.{u}} {X : GroupoidsOver S}
    (h : relativelyRepresentableByAlgebraicSpaces
      (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X))
    {U : Over S} (x : X.p.Fiber U) :
    relativelyRepresentableByAlgebraicSpaces (YonedaSlice.representative x) :=
  (relativelyRepresentableByAlgebraicSpaces.diagonal_iff X).mp h x

/-- If every Yoneda slice 1-morphism of `X` is representable by algebraic spaces,
then the diagonal of `X` is representable by algebraic spaces. -/
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_of_yoneda
    {S : Scheme.{u}} {X : GroupoidsOver S}
    (h : ∀ ⦃U : Over S⦄ (x : X.p.Fiber U),
      relativelyRepresentableByAlgebraicSpaces (YonedaSlice.representative x)) :
    relativelyRepresentableByAlgebraicSpaces
      (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) :=
  (relativelyRepresentableByAlgebraicSpaces.diagonal_iff X).mpr h

/-- Relative representability of the diagonal is equivalent to relative
representability of every 1-morphism out of a scheme slice. -/
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slice
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ ⦃U : Over S⦄ (G : GroupoidsOver.slice U ⟶ X),
        relativelyRepresentableByAlgebraicSpaces G := by
  rw [relativelyRepresentableByAlgebraicSpaces.diagonal_iff X]
  constructor
  · intro h U G
    let y := (fiberFunctor G U).obj (BasedCategory.Yoneda.Identity.fiberObj U)
    apply (relativelyRepresentableByAlgebraicSpaces.iff_of_equivalence
      (Bicategory.Equivalence.id _) (Bicategory.Equivalence.id _)
      (YonedaSlice.representative y) G _).mp (h y)
    exact Bicategory.leftUnitor _ ≪≫ (YonedaSlice.representative.unitIso G).symm ≪≫
      (Bicategory.rightUnitor _).symm
  · intro h U x
    exact h (YonedaSlice.representative x)

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if for every pair of schemes `T₁, T₂` over `S` and objects
`xᵢ` of `X_{Tᵢ}`, the 2-fibre product of the associated Yoneda 1-morphisms is
representable by an algebraic space. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slicePair
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ ⦃T₁ T₂ : Over S⦄ (x₁ : X.p.Fiber T₁) (x₂ : X.p.Fiber T₂),
        IsRepresentableByAlgebraicSpace
          (TwoFibreProduct.apex.{u + 1, u, u + 1, u}
            (YonedaSlice.representative x₁) (YonedaSlice.representative x₂)) := by
  constructor
  · intro h T₁ T₂ x₁ x₂
    obtain ⟨F, fy, e, t⟩ :=
      ((relativelyRepresentableByAlgebraicSpaces.diagonal_iff X).mp h x₂)
        (YonedaSlice.representative x₁)
    exact ⟨F, ⟨e⟩⟩
  · intro h
    apply (relativelyRepresentableByAlgebraicSpaces.diagonal_iff X).mpr
    intro T₂ x₂
    apply diagonal_relative_of_apex_tests
    intro T₁ G
    letI : (IsRepresentableByAlgebraicSpace (S := S)).IsClosedUnderEquivalences :=
      ⟨diagonal_space_of_equivalence⟩
    exact (TwoFibreProduct.ObjectProperty.congrLeft_iff
      (YonedaSlice.representative x₂) (YonedaSlice.representative.unitIso G)
      IsRepresentableByAlgebraicSpace).mpr (h _ x₂)

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if every 1-morphism to `X` from a representable category
fibred in groupoids over `(Sch/S)_fppf` is representable by algebraic spaces. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofRepresentable
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ {U : GroupoidsOver S} (f : U ⟶ X),
        FiberedCategoryOver.Groupoids.IsRepresentable U →
          relativelyRepresentableByAlgebraicSpaces f := by
  rw [relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slice X]
  constructor
  · intro h U f hU
    rcases hU with ⟨V, ⟨e⟩⟩
    apply (relativelyRepresentableByAlgebraicSpaces.iff_of_equivalence
      e (Bicategory.Equivalence.id _) (e.inv ≫ f) f _).mp (h (e.inv ≫ f))
    exact (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.unit.symm f ≪≫
      Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm
  · intro h U G
    exact h G ⟨U, ⟨Bicategory.Equivalence.id _⟩⟩

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if for every pair of representable categories fibred in
groupoids `T₁, T₂` and 1-morphisms `xᵢ : Tᵢ ⟶ X`, the 2-fibre product
`T₁ ×_{x₁, X, x₂} T₂` is representable by an algebraic space. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofRepresentablePair
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ {T₁ T₂ : GroupoidsOver S} (x₁ : T₁ ⟶ X) (x₂ : T₂ ⟶ X),
        FiberedCategoryOver.Groupoids.IsRepresentable T₁ →
          FiberedCategoryOver.Groupoids.IsRepresentable T₂ →
            IsRepresentableByAlgebraicSpace
              (TwoFibreProduct.apex.{u + 1, u, u + 1, u} x₁ x₂) := by
  constructor
  · intro h T₁ T₂ x₁ x₂ hT₁ hT₂
    exact IsRepresentableByAlgebraicSpace.twoFibreProduct x₂ x₁
      ((relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofRepresentable X).mp
        h x₂ hT₂)
      (diagonal_space_of_representable hT₁)
  · intro h
    apply (relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slicePair X).mpr
    intro T₁ T₂ x₁ x₂
    exact h (YonedaSlice.representative x₁) (YonedaSlice.representative x₂)
      ⟨T₁, ⟨Bicategory.Equivalence.id _⟩⟩ ⟨T₂, ⟨Bicategory.Equivalence.id _⟩⟩

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if every 1-morphism to `X` from a category fibred in
groupoids representable by an algebraic space is representable by algebraic
spaces. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofAlgebraicSpace
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ {U : GroupoidsOver S} (f : U ⟶ X),
        IsRepresentableByAlgebraicSpace U →
          relativelyRepresentableByAlgebraicSpaces f := by
  constructor
  · intro h U f hU
    apply diagonal_relative_of_apex_tests
    intro V y
    exact diagonal_space_of_equivalence (TwoFibreProduct.swap.equivalence f y)
      (IsRepresentableByAlgebraicSpace.twoFibreProduct y f
        ((relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slice X).mp h y) hU)
  · intro h
    apply (relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slice X).mpr
    intro U G
    exact h G ⟨AlgebraicSpace.ofOver U, ⟨(AlgebraicSpace.ofOverSliceEquiv U).symm⟩⟩

/-- The diagonal `X ⟶ X × X` is representable by algebraic
spaces if and only if for every pair of categories fibred in groupoids `T₁, T₂`
representable by algebraic spaces and 1-morphisms `xᵢ : Tᵢ ⟶ X`, the 2-fibre
product `T₁ ×_{x₁, X, x₂} T₂` is representable by an algebraic space. -/
@[stacks 045G]
theorem relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofAlgebraicSpacePair
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) ↔
      ∀ {T₁ T₂ : GroupoidsOver S} (x₁ : T₁ ⟶ X) (x₂ : T₂ ⟶ X),
        IsRepresentableByAlgebraicSpace T₁ →
          IsRepresentableByAlgebraicSpace T₂ →
            IsRepresentableByAlgebraicSpace
              (TwoFibreProduct.apex.{u + 1, u, u + 1, u} x₁ x₂) := by
  constructor
  · intro h T₁ T₂ x₁ x₂ hT₁ hT₂
    exact IsRepresentableByAlgebraicSpace.twoFibreProduct x₂ x₁
      ((relativelyRepresentableByAlgebraicSpaces.diagonal_iff_ofAlgebraicSpace X).mp
        h x₂ hT₂) hT₁
  · intro h
    apply (relativelyRepresentableByAlgebraicSpaces.diagonal_iff_slicePair X).mpr
    intro T₁ T₂ x₁ x₂
    exact h (YonedaSlice.representative x₁) (YonedaSlice.representative x₂)
      ⟨AlgebraicSpace.ofOver T₁, ⟨(AlgebraicSpace.ofOverSliceEquiv T₁).symm⟩⟩
      ⟨AlgebraicSpace.ofOver T₂, ⟨(AlgebraicSpace.ofOverSliceEquiv T₂).symm⟩⟩

end AlgebraicGeometry
