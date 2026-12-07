module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Size
public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.ULift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Algebraic-space representations of lifted groupoid fibrations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver BasedFunctor BasedNatIso
open scoped Bicategory

noncomputable section

universe u w v

namespace AlgebraicGeometry.GroupScheme.Classifying

variable {S : Scheme.{u}}

/-- The universe-lifted slice projection of a scheme over `S`. -/
def sliceProjection (U : Over S) : ULiftHom.{u + 1} (Over U) ⥤ Over S :=
  (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙ Over.forget U

/-- The universe-lifted slice projection is fibred in groupoids. -/
instance sliceProjection.instIsFiberedInGroupoids (U : Over S) :
    Functor.IsFibered.InGroupoids (sliceProjection U) := by
  unfold sliceProjection
  infer_instance

/-- The canonical slice of a scheme over `S` in the bicategory with Hom-universe `u + 1`. -/
def slice (U : Over S) :
    FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S) :=
  FiberedCategoryOver.Groupoids.ofFunctor (sliceProjection U)

/-- The projection of `slice U` is the universe-lifted slice projection. -/
theorem slice_p (U : Over S) : (slice U).p = sliceProjection U := rfl

/-- The universe-lifted category-of-elements projection of an algebraic space. -/
def toGroupoidsProjection (F : AlgebraicSpace S) :
    ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤ Over S :=
  (ULiftHom.down : ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤
      F.functorOfPoints.Elementsᵒᵖ) ⋙
    (CategoryOfElements.π F.functorOfPoints).leftOp

/-- The universe-lifted category-of-elements projection is fibred in groupoids. -/
instance toGroupoidsProjection.instIsFiberedInGroupoids (F : AlgebraicSpace S) :
    Functor.IsFibered.InGroupoids (toGroupoidsProjection F) := by
  unfold toGroupoidsProjection
  infer_instance

/-- The groupoid fibration of an algebraic space in the bicategory with Hom-universe `u + 1`. -/
def toGroupoids (F : AlgebraicSpace S) :
    FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S) :=
  FiberedCategoryOver.Groupoids.ofFunctor (toGroupoidsProjection F)

/-- The projection of `toGroupoids F` is the universe-lifted category-of-elements
projection. -/
theorem toGroupoids_p (F : AlgebraicSpace S) :
    (toGroupoids F).p = toGroupoidsProjection F := rfl

/-- A morphism of algebraic spaces induces a 1-morphism of the associated
groupoid fibrations. -/
def toGroupoids.map {F G : AlgebraicSpace S} (f : F ⟶ G) :
    toGroupoids F ⟶ toGroupoids G :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    { toFunctor :=
        (ULiftHom.down : ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤
            F.functorOfPoints.Elementsᵒᵖ) ⋙
          (CategoryOfElements.map f).op ⋙
          (ULiftHom.up : G.functorOfPoints.Elementsᵒᵖ ⥤
            ULiftHom.{u + 1} G.functorOfPoints.Elementsᵒᵖ)
      w := rfl }

/-- `toGroupoids.map` sends identity morphisms of algebraic spaces to identity
1-morphisms. -/
theorem toGroupoids.map_id (F : AlgebraicSpace S) :
    toGroupoids.map (𝟙 F) = 𝟙 (toGroupoids F) := rfl

/-- Morphisms of algebraic spaces preserve composition in the classifying model. -/
theorem toGroupoids.map_comp {F G H : AlgebraicSpace S} (f : F ⟶ G) (g : G ⟶ H) :
    toGroupoids.map (f ≫ g) = toGroupoids.map f ≫ toGroupoids.map g := rfl

/-- The groupoid fibration of a scheme over `S` is canonically equivalent to the
universe-lifted slice fibration. -/
def ofOverSliceEquiv (U : Over S) :
    toGroupoids (AlgebraicSpace.ofOver U) ≌ slice U :=
  let homBF :
      BasedFunctor
        (toGroupoids (AlgebraicSpace.ofOver U)).toBasedCategory
        (slice U).toBasedCategory :=
    { obj := fun x : ULiftHom.{u + 1, u + 1}
          (AlgebraicSpace.ofOver U).functorOfPoints.Elementsᵒᵖ ↦
        (ULiftHom.objUp.{u + 1, u + 1}
          (Over.mk (ULiftHom.objDown.{u + 1, u + 1} x).unop.2) :
          ULiftHom.{u + 1, u + 1} (Over U))
      map := fun f ↦ ⟨Over.homMk f.down.unop.1.unop sorry⟩
      map_id := sorry
      map_comp := sorry
      w := sorry }
  let invBF :
      BasedFunctor
        (slice U).toBasedCategory
        (toGroupoids (AlgebraicSpace.ofOver U)).toBasedCategory :=
    { obj := fun α : ULiftHom.{u + 1, u + 1} (Over U) ↦
        (ULiftHom.objUp.{u + 1, u + 1}
          (Opposite.op ⟨Opposite.op α.objDown.left, α.objDown.hom⟩) :
          ULiftHom.{u + 1, u + 1} (AlgebraicSpace.ofOver U).functorOfPoints.Elementsᵒᵖ)
      map := fun {α β} (κ : α ⟶ β) ↦
        let α' : Over U := ULiftHom.objDown.{u + 1, u + 1} α
        let β' : Over U := ULiftHom.objDown.{u + 1, u + 1} β
        ⟨Quiver.Hom.op
          (CategoryOfElements.homMk
            (⟨Opposite.op β'.left, β'.hom⟩ :
              (AlgebraicSpace.ofOver U).functorOfPoints.Elements)
            (⟨Opposite.op α'.left, α'.hom⟩ :
              (AlgebraicSpace.ofOver U).functorOfPoints.Elements)
            κ.down.left.op sorry)⟩
      map_id := sorry
      map_comp := sorry
      w := sorry }
  let qi : BasedFunctor.QuasiInverse homBF :=
    { inverse := invBF
      unitIso := BasedNatIso.ofComponents (fun x ↦ Iso.refl _) sorry sorry
      counitIso := BasedNatIso.ofComponents (fun α ↦ Iso.refl _) sorry sorry }
  Bicategory.InducedBicategory.equivalenceMk qi.toEquivalence

/-- The unit of `ofOverSliceEquiv` identifies the composite of the comparison with
its inverse. -/
theorem ofOverSliceEquiv_hom (U : Over S) :
    Nonempty
      ((ofOverSliceEquiv U).hom ≫ (ofOverSliceEquiv U).inv ≅
        𝟙 (toGroupoids (AlgebraicSpace.ofOver U))) :=
  ⟨(ofOverSliceEquiv U).unit.symm⟩

/-- A slice 2-fibre product of `f` along `y : slice U ⟶ Y` is represented by an
algebraic space `Fy` over `S` with structure morphism `fy : Fy ⟶ ofOver U`
when the apex is equivalent to `toGroupoids Fy` and the projection triangle
identifies `toGroupoids.map fy` with `TwoFibreProduct.fst` along
`ofOverSliceEquiv`. -/
def RepresentsBaseChange
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) {U : Over S} (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ AlgebraicSpace.ofOver U) : Prop :=
  GroupoidsOver.Representability.RepresentsBaseChange.{u, u + 1, u + 1}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv f y Fy fy

/-- A representing algebraic space is equivalent to the slice 2-fibre product. -/
theorem RepresentsBaseChange.apex_equivalence
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {f : X ⟶ Y} {U : Over S} {y : slice U ⟶ Y} {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    Nonempty
      (TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} y f ≌ toGroupoids Fy) :=
  by
    obtain ⟨e, _⟩ := h
    exact ⟨e⟩

/-- The structure morphism of a representing algebraic space recovers the
projection of the slice 2-fibre product along `ofOverSliceEquiv`. -/
theorem RepresentsBaseChange.projection_triangle
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {f : X ⟶ Y} {U : Over S} {y : slice U ⟶ Y} {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    ∃ e : TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} y f ≌ toGroupoids Fy,
      Nonempty
        (e.hom ≫ toGroupoids.map fy ≫ (ofOverSliceEquiv U).hom ≅
          TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} y f) :=
  h

/-- A 1-morphism in the lifted bicategory of groupoid fibrations is representable by
algebraic spaces when every slice base change is represented by an algebraic
space over `S`. -/
def relativelyRepresentableByAlgebraicSpaces :
    MorphismProperty
      (FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :=
  GroupoidsOver.Representability.relativelyRepresentableByAlgebraicSpaces.{u, u + 1, u + 1}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv

/-- Relative representability by algebraic spaces means every slice base change
is represented by an algebraic space over `S`. -/
theorem relativelyRepresentableByAlgebraicSpaces.iff
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    relativelyRepresentableByAlgebraicSpaces f ↔
      ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y),
        ∃ (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
          RepresentsBaseChange f y Fy fy := Iff.rfl

/-- A 1-morphism in the lifted bicategory of groupoid fibrations is smooth when it is
representable by algebraic spaces and every representing morphism
`fy : Fy ⟶ ofOver U` is a smooth morphism of algebraic spaces. -/
abbrev Smooth
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) : Prop :=
  GroupoidsOver.Representability.HasProperty.{u, u + 1, u + 1}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv
    (@AlgebraicSpace.Smooth S) f

/-- A 1-morphism in the lifted bicategory of groupoid fibrations is surjective when it is
representable by algebraic spaces and every representing morphism
`fy : Fy ⟶ ofOver U` is a surjective morphism of algebraic spaces. -/
abbrev Surjective
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) : Prop :=
  GroupoidsOver.Representability.HasProperty.{u, u + 1, u + 1}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv
    (@AlgebraicSpace.Surjective S) f

namespace Smooth

/-- Compatibility constructor for the common representable-property class. -/
abbrev mk {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y}
    (hr : relativelyRepresentableByAlgebraicSpaces f)
    (hp : ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y)
      (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      RepresentsBaseChange f y Fy fy → AlgebraicSpace.Smooth fy) :
    Smooth f := ⟨hr, hp⟩

/-- The common class retains the original representability projection. -/
theorem representable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y} [Smooth f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  GroupoidsOver.Representability.HasProperty.representable (@AlgebraicSpace.Smooth S)

/-- The common class retains the original property projection. -/
theorem of_represents {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y} [Smooth f]
    ⦃U : Over S⦄ (y : slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U)
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Smooth fy :=
  GroupoidsOver.Representability.HasProperty.of_represents y Fy fy h

/-- The identity 1-morphism is smooth. -/
instance id
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} :
    Smooth (𝟙 X) := sorry

/-- A representing morphism of algebraic spaces for a smooth 1-morphism is
smooth. -/
theorem spec
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [Smooth f] {U : Over S} (y : slice U ⟶ Y)
    {Fy : AlgebraicSpace S} {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Smooth fy := sorry

/-- A smooth 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentable
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [Smooth f] : relativelyRepresentableByAlgebraicSpaces f :=
  sorry

/-- Smoothness is representability by algebraic spaces together with smoothness
of every representing morphism. -/
theorem iff
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    Smooth f ↔
      relativelyRepresentableByAlgebraicSpaces f ∧
        ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
          (fy : Fy ⟶ AlgebraicSpace.ofOver U),
          RepresentsBaseChange f y Fy fy → AlgebraicSpace.Smooth fy := sorry

end Smooth

namespace Surjective

/-- Compatibility constructor for the common representable-property class. -/
abbrev mk {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y}
    (hr : relativelyRepresentableByAlgebraicSpaces f)
    (hp : ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y)
      (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      RepresentsBaseChange f y Fy fy → AlgebraicSpace.Surjective fy) :
    Surjective f := ⟨hr, hp⟩

/-- The common class retains the original representability projection. -/
theorem representable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y} [Surjective f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  GroupoidsOver.Representability.HasProperty.representable (@AlgebraicSpace.Surjective S)

/-- The common class retains the original property projection. -/
theorem of_represents {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} {f : X ⟶ Y} [Surjective f]
    ⦃U : Over S⦄ (y : slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U)
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Surjective fy :=
  GroupoidsOver.Representability.HasProperty.of_represents y Fy fy h

/-- The identity 1-morphism is surjective. -/
instance id
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} :
    Surjective (𝟙 X) := sorry

/-- A representing morphism of algebraic spaces for a surjective 1-morphism is
surjective. -/
theorem spec
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [Surjective f] {U : Over S} (y : slice U ⟶ Y)
    {Fy : AlgebraicSpace S} {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : RepresentsBaseChange f y Fy fy) : AlgebraicSpace.Surjective fy :=
  sorry

/-- A surjective 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentable
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [Surjective f] : relativelyRepresentableByAlgebraicSpaces f :=
  sorry

/-- Surjectivity is representability by algebraic spaces together with
surjectivity of every representing morphism. -/
theorem iff
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    Surjective f ↔
      relativelyRepresentableByAlgebraicSpaces f ∧
        ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
          (fy : Fy ⟶ AlgebraicSpace.ofOver U),
          RepresentsBaseChange f y Fy fy → AlgebraicSpace.Surjective fy :=
  sorry

end Surjective

/-- The universe-lifted slice-change functor induced by a morphism in `Over S`. -/
def overMapFunctor {U V : Over S} (h : U ⟶ V) :
    ULiftHom.{u + 1} (Over U) ⥤ ULiftHom.{u + 1} (Over V) :=
  (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙
    Over.map h ⋙
    (ULiftHom.up : Over V ⥤ ULiftHom.{u + 1} (Over V))

/-- `overMapFunctor` lies strictly over `Over S`. -/
theorem overMapFunctor_p {U V : Over S} (h : U ⟶ V) :
    overMapFunctor h ⋙ sliceProjection V = sliceProjection U := rfl

/-- The canonical 1-morphism `slice U ⟶ slice V` induced by `h : U ⟶ V`. -/
def overMap {U V : Over S} (h : U ⟶ V) : slice U ⟶ slice V :=
  Groupoids.ofBasedFunctor (BasedFunctor.ofFunctor (overMapFunctor h) (overMapFunctor_p h))

/-- The total functor of `overMap h` is `overMapFunctor h`. -/
theorem overMap_toFunctor {U V : Over S} (h : U ⟶ V) :
    FiberedCategoryOver.Groupoids.toFunctor (overMap h) = overMapFunctor h := rfl

/-- The slice morphism induced by an identity is the identity. -/
theorem overMap_id (U : Over S) : overMap (𝟙 U) = 𝟙 (slice U) := rfl

/-- The 1-morphism of slices induced by a morphism of schemes compatible with
the given structure morphisms over `S`. -/
def sliceHomMk {XK XL : Scheme.{u}} {σK : XK ⟶ S} {σL : XL ⟶ S}
    (g : XK ⟶ XL) (hg : g ≫ σL = σK) :
    slice (Over.mk σK) ⟶ slice (Over.mk σL) :=
  overMap (Over.homMk g hg)

/-- `sliceHomMk g hg` is `overMap` of the corresponding morphism in `Over S`. -/
theorem sliceHomMk_eq {XK XL : Scheme.{u}} {σK : XK ⟶ S} {σL : XL ⟶ S}
    (g : XK ⟶ XL) (hg : g ≫ σL = σK) :
    sliceHomMk g hg = overMap (Over.homMk g hg) := rfl


/-- The canonical Hom-universe lift of a morphism in the standard model. -/
def homULiftMap {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X ⟶
      Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y :=
  Groupoids.ofBasedFunctor
    { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total) ⋙
        Groupoids.toFunctor f ⋙ (ULiftHom.up : Y.total ⥤ ULiftHom.{u + 1} Y.total)
      w := by
        change (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total) ⋙
          (Groupoids.toFunctor f ⋙ Y.p) = ULiftHom.down ⋙ X.p
        rw [Groupoids.comm f] }

/-- Lift a morphism from a standard scheme slice to the lifted slice and target. -/
def liftFromSlice {X : GroupoidsOver S} {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) :
    slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X :=
  homULiftMap f

/-- Remove the two Hom-lift wrappers from a morphism with a scheme-slice source. -/
def lowerFromSlice {X : GroupoidsOver S} {U : Over S}
    (f : slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X) :
    GroupoidsOver.slice U ⟶ X :=
  Groupoids.ofBasedFunctor
    { toFunctor := (ULiftHom.up : Over U ⥤ ULiftHom.{u + 1} (Over U)) ⋙
        Groupoids.toFunctor f ⋙ (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total)
      w := by
        have h := congrArg
          (fun F ↦ (ULiftHom.up : Over U ⥤ ULiftHom.{u + 1} (Over U)) ⋙ F)
          (Groupoids.comm f)
        exact h }

/-- Lift an isomorphism of slice morphisms by wrapping each of its components. -/
def liftFromSliceIso {X : GroupoidsOver S} {U : Over S}
    {f g : GroupoidsOver.slice U ⟶ X} (α : f ≅ g) :
    liftFromSlice f ≅ liftFromSlice g :=
  let e : Groupoids.toFunctor f ≅ Groupoids.toFunctor g :=
    { hom := Groupoids.toNatTrans α.hom
      inv := Groupoids.toNatTrans α.inv
      hom_inv_id := congrArg (fun η : f ⟶ f ↦ Groupoids.toNatTrans η) α.hom_inv_id
      inv_hom_id := congrArg (fun η : g ⟶ g ↦ Groupoids.toNatTrans η) α.inv_hom_id }
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.mkNatIso
      (Functor.isoWhiskerLeft
        (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U)
        (Functor.isoWhiskerRight e (ULiftHom.up : X.total ⥤ ULiftHom.{u + 1} X.total)))
      (fun x ↦
        (ULiftHom.isHomLift_down_iff (Groupoids.p.{u + 1, u, u + 1, u} X)
          _ _).mpr (α.hom.hom.isHomLift' (ULiftHom.objDown.{u + 1, u + 1} x))))

/-- Lower an isomorphism of slice morphisms by unwrapping each of its components. -/
def lowerFromSliceIso {X : GroupoidsOver S} {U : Over S}
    {f g : slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X}
    (α : f ≅ g) : lowerFromSlice f ≅ lowerFromSlice g :=
  let e : Groupoids.toFunctor f ≅ Groupoids.toFunctor g :=
    { hom := Groupoids.toNatTrans α.hom
      inv := Groupoids.toNatTrans α.inv
      hom_inv_id := congrArg (fun η : f ⟶ f ↦ Groupoids.toNatTrans η) α.hom_inv_id
      inv_hom_id := congrArg (fun η : g ⟶ g ↦ Groupoids.toNatTrans η) α.inv_hom_id }
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.mkNatIso
      (Functor.isoWhiskerLeft
        (ULiftHom.up : Over U ⥤ ULiftHom.{u + 1} (Over U))
        (Functor.isoWhiskerRight e (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total)))
      (fun x ↦
        (ULiftHom.isHomLift_down_iff (Groupoids.p.{u + 1, u, u + 1, u} X)
          _ ((Groupoids.toNatTrans α.hom).app (ULiftHom.objUp.{u + 1, u + 1} x))).mp
            (α.hom.hom.isHomLift' (ULiftHom.objUp.{u + 1, u + 1} x))))

/-- Representability is invariant under the canonical change of total Hom universe. -/
theorem homULiftMap_representable_iff {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    relativelyRepresentableByAlgebraicSpaces (homULiftMap f) ↔
      AlgebraicGeometry.relativelyRepresentableByAlgebraicSpaces f := sorry

/-- Compare the classifying slice model with the two-universe capacity model. -/
def sliceFromClassifying (U : Over S) :
    (slice U).toBasedCategory ⥤ᵇ
      (GroupoidsOverOfSize.slice.{u, w, v} U).toBasedCategory :=
  { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙
      Cat.TwoULift.up (Over U)
    w := rfl }

/-- The inverse comparison retains the old Hom wrapper and removes the object wrapper. -/
def sliceToClassifying (U : Over S) :
    (GroupoidsOverOfSize.slice.{u, w, v} U).toBasedCategory ⥤ᵇ
      (slice U).toBasedCategory :=
  { toFunctor := Cat.TwoULift.down (Over U) ⋙
      (ULiftHom.up : Over U ⥤ ULiftHom.{u + 1} (Over U))
    w := rfl }

/-- Explicit inverse data for the classifying slice comparison. -/
def sliceSizeComparison (U : Over S) :
    BasedFunctor.QuasiInverse (sliceFromClassifying.{u, w, v} U) where
  inverse := sliceToClassifying U
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Compare the classifying space model with the two-universe capacity model. -/
def spaceFromClassifying (F : AlgebraicSpace S) :
    (toGroupoids F).toBasedCategory ⥤ᵇ
      (GroupoidsOverOfSize.toGroupoids.{u, w, v} F).toBasedCategory :=
  { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤
      F.functorOfPoints.Elementsᵒᵖ) ⋙ Cat.TwoULift.up F.functorOfPoints.Elementsᵒᵖ
    w := rfl }

/-- Explicit inverse of the space comparison. -/
def spaceToClassifying (F : AlgebraicSpace S) :
    (GroupoidsOverOfSize.toGroupoids.{u, w, v} F).toBasedCategory ⥤ᵇ
      (toGroupoids F).toBasedCategory :=
  { toFunctor := Cat.TwoULift.down F.functorOfPoints.Elementsᵒᵖ ⋙
      (ULiftHom.up : F.functorOfPoints.Elementsᵒᵖ ⥤ ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ)
    w := rfl }

/-- The unit and counit of the space comparison have identity components. -/
def spaceSizeComparison (F : AlgebraicSpace S) :
    BasedFunctor.QuasiInverse (spaceFromClassifying.{u, w, v} F) where
  inverse := spaceToClassifying F
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The classifying comparison commutes with morphisms of spaces. -/
theorem spaceFromClassifying_map {F G : AlgebraicSpace S} (f : F ⟶ G) :
    spaceFromClassifying.{u, w, v} F ⋙ (GroupoidsOverOfSize.toGroupoids.map.{u, w, v} f).hom =
      (toGroupoids.map f).hom ⋙ spaceFromClassifying.{u, w, v} G := rfl

/-- The inverse comparison commutes with morphisms of spaces. -/
theorem spaceToClassifying_map {F G : AlgebraicSpace S} (f : F ⟶ G) :
    (GroupoidsOverOfSize.toGroupoids.map.{u, w, v} f).hom ⋙ spaceToClassifying.{u, w, v} G =
      spaceToClassifying.{u, w, v} F ⋙ (toGroupoids.map f).hom := rfl

/-- Projection triangle for the classifying slice comparison. -/
theorem sliceFromClassifying_projection (U : Over S) :
    (sliceFromClassifying.{u, w, v} U).toFunctor ⋙
      (GroupoidsOverOfSize.slice.{u, w, v} U).p = (slice U).p := rfl

/-- Projection triangle for the classifying space comparison. -/
theorem spaceFromClassifying_projection (F : AlgebraicSpace S) :
    (spaceFromClassifying.{u, w, v} F).toFunctor ⋙
      (GroupoidsOverOfSize.toGroupoids.{u, w, v} F).p = (toGroupoids F).p := rfl


/-- The slice comparison commutes with postcomposition in the slice. -/
theorem sliceFromClassifying_map {U V : Over S} (f : U ⟶ V) :
    sliceFromClassifying.{u, w, v} U ⋙ (GroupoidsOverOfSize.slice.map.{u, w, v} f).hom =
      (overMap f).hom ⋙ sliceFromClassifying.{u, w, v} V := rfl

/-- The unit of the slice comparison is the identity isomorphism. -/
@[simp] theorem sliceSizeComparison_unit (U : Over S) :
    (sliceSizeComparison.{u, w, v} U).unitIso = Iso.refl _ := rfl

/-- The counit of the slice comparison is the identity isomorphism. -/
@[simp] theorem sliceSizeComparison_counit (U : Over S) :
    (sliceSizeComparison.{u, w, v} U).counitIso = Iso.refl _ := rfl

/-- The unit of the space comparison is the identity isomorphism. -/
@[simp] theorem spaceSizeComparison_unit (F : AlgebraicSpace S) :
    (spaceSizeComparison.{u, w, v} F).unitIso = Iso.refl _ := rfl

/-- The counit of the space comparison is the identity isomorphism. -/
@[simp] theorem spaceSizeComparison_counit (F : AlgebraicSpace S) :
    (spaceSizeComparison.{u, w, v} F).counitIso = Iso.refl _ := rfl

/-- The scheme/space comparison commutes with the classifying comparison. -/
theorem ofOverSliceEquiv_size_hom (U : Over S) :
    spaceFromClassifying.{u, w, v} (AlgebraicSpace.ofOver U) ⋙
        (GroupoidsOverOfSize.ofOverSliceEquiv.{u, w, v} U).hom.hom =
      (ofOverSliceEquiv U).hom.hom ⋙ sliceFromClassifying.{u, w, v} U := rfl

/-- The inverse scheme/space comparison commutes with the classifying comparison. -/
theorem ofOverSliceEquiv_size_inv (U : Over S) :
    sliceFromClassifying.{u, w, v} U ⋙
        (GroupoidsOverOfSize.ofOverSliceEquiv.{u, w, v} U).inv.hom =
      (ofOverSliceEquiv U).inv.hom ⋙ spaceFromClassifying.{u, w, v} (AlgebraicSpace.ofOver U) := rfl

/-- The inverse slice comparison also preserves projection to the fixed site. -/
theorem sliceToClassifying_projection (U : Over S) :
    (sliceToClassifying.{u, w, v} U).toFunctor ⋙ (slice U).p =
      (GroupoidsOverOfSize.slice.{u, w, v} U).p := rfl

/-- The inverse space comparison also preserves projection to the fixed site. -/
theorem spaceToClassifying_projection (F : AlgebraicSpace S) :
    (spaceToClassifying.{u, w, v} F).toFunctor ⋙ (toGroupoids F).p =
      (GroupoidsOverOfSize.toGroupoids.{u, w, v} F).p := rfl

/-- At the classifying capacities the heterogeneous comparison packages as an equivalence. -/
def spaceSizeEquiv (F : AlgebraicSpace S) :
    toGroupoids F ≌ GroupoidsOverOfSize.toGroupoids.{u, 0, u + 1} F :=
  GroupoidsOverOfSize.UniverseLift.equivalence (spaceSizeComparison F)

/-- The slice comparison at the classifying capacities. -/
def sliceSizeEquiv (U : Over S) :
    slice U ≌ GroupoidsOverOfSize.slice.{u, 0, u + 1} U :=
  GroupoidsOverOfSize.UniverseLift.equivalence (sliceSizeComparison U)

end AlgebraicGeometry.GroupScheme.Classifying
