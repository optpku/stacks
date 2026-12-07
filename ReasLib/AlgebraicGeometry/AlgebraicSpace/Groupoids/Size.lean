module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.UniverseLift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-!
# Size-parametric groupoid fibrations of algebraic spaces

The site is unchanged. The comparison with the ordinary model uses the actual
universe-up and universe-down functors, including on morphisms and projections.
The scheme comparison resizes the existing explicit slice comparison.
-/

@[expose] public section

open CategoryTheory
open FiberedCategoryOver
open scoped BasedFunctor Bicategory

noncomputable section

universe u w v

namespace AlgebraicGeometry

namespace AlgebraicSpace

/-- The category-of-elements groupoid fibration with independent size capacities. -/
abbrev toGroupoidsOfSize {S : Scheme.{u}} (F : AlgebraicSpace S) :
    GroupoidsOverOfSize.{u, w, v} S :=
  GroupoidsOverOfSize.toGroupoids.{u, w, v} F

/-- A morphism of spaces acts on the same canonical size-parametric category of elements. -/
def toGroupoidsOfSize.map {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    toGroupoidsOfSize.{u, w, v} F ⟶ toGroupoidsOfSize.{u, w, v} G :=
  GroupoidsOverOfSize.toGroupoids.map f

@[simp] theorem toGroupoidsOfSize.map_id {S : Scheme.{u}} (F : AlgebraicSpace S) :
    toGroupoidsOfSize.map (𝟙 F) = 𝟙 (toGroupoidsOfSize F) := rfl

@[simp] theorem toGroupoidsOfSize.map_comp {S : Scheme.{u}}
    {F G H : AlgebraicSpace S} (f : F ⟶ G) (g : G ⟶ H) :
    toGroupoidsOfSize.map (f ≫ g) = toGroupoidsOfSize.map f ≫ toGroupoidsOfSize.map g := rfl

end AlgebraicSpace

namespace GroupoidsOverOfSize

variable {S : Scheme.{u}}

/-- The object-level diagonal in the shared size-parametric owner. -/
noncomputable abbrev diagonal (X : GroupoidsOverOfSize.{u, w, v} S) :=
  FiberedCategoryOver.Groupoids.TwoULift.diagonal.{u + 1, u, w, v} X

/-- The shared relative-diagonal owner supplies the first projection comparison for a
size-parametric object. -/
noncomputable def diagonal_fstIso (X : GroupoidsOverOfSize.{u, w, v} S) :
    FiberedCategoryOver.Groupoids.TwoULift.diagonal.{u + 1, u, w, v} X ≫
        CategoryTheory.TwoFibreProduct.fst
          (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X)
          (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X) ≅
      𝟙 X :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.fstIso
    (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X)

/-- The shared relative-diagonal owner supplies the second projection comparison for a
size-parametric object. -/
noncomputable def diagonal_sndIso (X : GroupoidsOverOfSize.{u, w, v} S) :
    FiberedCategoryOver.Groupoids.TwoULift.diagonal.{u + 1, u, w, v} X ≫
        CategoryTheory.TwoFibreProduct.snd
          (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X)
          (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X) ≅
      𝟙 X :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.sndIso
    (FiberedCategoryOver.Groupoids.TwoULift.baseProjection.{u + 1, u, w, v} X)

/-- Compare the ordinary model of a space to the resized model by universe-up. -/
def spaceFromOld (F : AlgebraicSpace S) :
    F.toGroupoids.toBasedCategory ⥤ᵇ (toGroupoids.{u, w, v} F).toBasedCategory :=
  UniverseLift.up F.toGroupoids.toBasedCategory

/-- The comparison inverse is universe-down, without a choice of a small model. -/
def spaceToOld (F : AlgebraicSpace S) :
    (toGroupoids.{u, w, v} F).toBasedCategory ⥤ᵇ F.toGroupoids.toBasedCategory :=
  UniverseLift.down F.toGroupoids.toBasedCategory

/-- Explicit inverse, unit and counit for the comparison with the ordinary model. -/
def spaceComparison (F : AlgebraicSpace S) :
    BasedFunctor.QuasiInverse (spaceFromOld.{u, w, v} F) where
  inverse := spaceToOld F
  unitIso := Iso.refl _
  counitIso := Iso.refl _

@[simp]
theorem spaceComparison_unit (F : AlgebraicSpace S) :
    (spaceComparison.{u, w, v} F).unitIso = Iso.refl _ := rfl

@[simp]
theorem spaceComparison_counit (F : AlgebraicSpace S) :
    (spaceComparison.{u, w, v} F).counitIso = Iso.refl _ := rfl

/-- The forward comparison commutes with every space morphism. -/
theorem spaceFromOld_map {F G : AlgebraicSpace S} (f : F ⟶ G) :
    spaceFromOld.{u, w, v} F ⋙ (toGroupoids.map.{u, w, v} f).hom =
      (AlgebraicSpace.toGroupoids.map f).hom ⋙ spaceFromOld.{u, w, v} G := rfl

/-- The inverse comparison commutes with every space morphism. -/
theorem spaceToOld_map {F G : AlgebraicSpace S} (f : F ⟶ G) :
    (toGroupoids.map.{u, w, v} f).hom ⋙ spaceToOld.{u, w, v} G =
      spaceToOld.{u, w, v} F ⋙ (AlgebraicSpace.toGroupoids.map f).hom := rfl

/-- The forward comparison preserves the structure projection strictly. -/
theorem spaceFromOld_projection (F : AlgebraicSpace S) :
    (spaceFromOld.{u, w, v} F).toFunctor ⋙ (toGroupoids.{u, w, v} F).p =
      F.toGroupoids.p := rfl

/-- The inverse comparison preserves the structure projection strictly. -/
theorem spaceToOld_projection (F : AlgebraicSpace S) :
    (spaceToOld.{u, w, v} F).toFunctor ⋙ F.toGroupoids.p =
      (toGroupoids.{u, w, v} F).p := rfl

/-- The slice comparison also has identity unit data. -/
@[simp] theorem sliceComparison_unit (U : Over S) :
    (sliceComparison.{u, w, v} U).unitIso = Iso.refl _ := rfl

/-- The slice comparison also has identity counit data. -/
@[simp] theorem sliceComparison_counit (U : Over S) :
    (sliceComparison.{u, w, v} U).counitIso = Iso.refl _ := rfl

/-- Projection triangle for the comparison with the ordinary slice. -/
theorem sliceFromOld_projection (U : Over S) :
    (sliceFromOld.{u, w, v} U).toFunctor ⋙ (slice.{u, w, v} U).p =
      (GroupoidsOver.slice U).p := rfl

/-- Projection triangle for its explicit inverse. -/
theorem sliceToOld_projection (U : Over S) :
    (sliceToOld.{u, w, v} U).toFunctor ⋙ (GroupoidsOver.slice U).p =
      (slice.{u, w, v} U).p := rfl

/-- Both directions of the ordinary scheme/space comparison are resized explicitly. -/
def ofOverSliceComparison (U : Over S) :
    BasedFunctor.QuasiInverse
      (UniverseLift.map.{u + 1, u, u + 1, u, u + 1, u,
          max (u + 1) (max w v), max u v}
        (AlgebraicSpace.ofOverSliceEquiv U).hom.hom) :=
  UniverseLift.mapComparison
    { inverse := (AlgebraicSpace.ofOverSliceEquiv U).inv.hom
      unitIso := Bicategory.InducedBicategory.Iso.toAmbient
        (AlgebraicSpace.ofOverSliceEquiv U).unit
      counitIso := Bicategory.InducedBicategory.Iso.toAmbient
        (AlgebraicSpace.ofOverSliceEquiv U).counit }

/-- The resized scheme/space comparison as an equivalence in the canonical owner. -/
def ofOverSliceEquiv (U : Over S) :
    toGroupoids.{u, w, v} (AlgebraicSpace.ofOver U) ≌ slice.{u, w, v} U :=
  UniverseLift.equivalence (ofOverSliceComparison.{u, w, v} U)

/-- The forward arrow is down, the ordinary scheme comparison, then up. -/
theorem ofOverSliceEquiv_hom (U : Over S) :
    (ofOverSliceEquiv.{u, w, v} U).hom.hom =
      UniverseLift.map (AlgebraicSpace.ofOverSliceEquiv U).hom.hom := rfl

/-- The inverse arrow uses the supplied inverse of the ordinary comparison. -/
theorem ofOverSliceEquiv_inv (U : Over S) :
    (ofOverSliceEquiv.{u, w, v} U).inv.hom =
      UniverseLift.map (AlgebraicSpace.ofOverSliceEquiv U).inv.hom := rfl

/-- Unit data are the componentwise lift of the ordinary unit. -/
theorem ofOverSliceComparison_unit (U : Over S) :
    (ofOverSliceComparison.{u, w, v} U).unitIso =
      UniverseLift.mapIso (Bicategory.InducedBicategory.Iso.toAmbient
        (AlgebraicSpace.ofOverSliceEquiv U).unit) := rfl

/-- Counit data are the componentwise lift of the ordinary counit. -/
theorem ofOverSliceComparison_counit (U : Over S) :
    (ofOverSliceComparison.{u, w, v} U).counitIso =
      UniverseLift.mapIso (Bicategory.InducedBicategory.Iso.toAmbient
        (AlgebraicSpace.ofOverSliceEquiv U).counit) := rfl

/-- Packaging the comparison retains its explicit unit. -/
theorem ofOverSliceEquiv_unit (U : Over S) :
    (ofOverSliceEquiv.{u, w, v} U).unit =
      Bicategory.InducedBicategory.isoMk (ofOverSliceComparison.{u, w, v} U).unitIso := rfl

/-- The packaged counit is the proved adjointification of the supplied counit. -/
theorem ofOverSliceEquiv_counit (U : Over S) :
    (ofOverSliceEquiv.{u, w, v} U).counit =
      Bicategory.adjointifyCounit
        (Bicategory.InducedBicategory.isoMk (ofOverSliceComparison.{u, w, v} U).unitIso)
        (Bicategory.InducedBicategory.isoMk (ofOverSliceComparison.{u, w, v} U).counitIso) := rfl

/-- Projection triangle for the resized scheme/space comparison. -/
theorem ofOverSliceEquiv_projection (U : Over S) :
    Groupoids.toFunctor (ofOverSliceEquiv.{u, w, v} U).hom ⋙
      (slice.{u, w, v} U).p = (toGroupoids.{u, w, v} (AlgebraicSpace.ofOver U)).p :=
  Groupoids.comm _

end GroupoidsOverOfSize
end AlgebraicGeometry
