module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.FieldTheory.TensorProduct.CommonOverfield
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Field-valued points of a scheme

This file treats the field as part of a field-valued point.  This is the
correct level for comparing points whose source fields need not agree.  The
domination relation is expressed by morphisms in `Over X`, and the canonical
smallest representative is the residue-field point `Spec κ(x) ⟶ X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

set_option backward.privateInPublic true in
/-- Explicit source-field and scheme-morphism data for a field-valued point. -/
private structure FieldValuedPointObj (X : Scheme.{u}) where
  /-- The source field. -/
  K : Type u
  /-- The field structure on the source. -/
  [field : Field K]
  /-- The morphism from the field spectrum to the scheme. -/
  hom : Spec (.of K) ⟶ X

set_option backward.privateInPublic true in
/-- Construct explicit field-valued-point data from a field and a scheme morphism. -/
def FieldValuedPointObj.of {X : Scheme.{u}} (K : Type u) [Field K]
    (hom : Spec (.of K) ⟶ X) : FieldValuedPointObj X :=
  ⟨K, hom⟩

set_option backward.privateInPublic true in
/-- The slice object determined by explicit field-valued-point data. -/
private def fieldValuedPointOver {X : Scheme.{u}} (p : FieldValuedPointObj X) :
    Over X :=
  Over.mk p.hom

set_option backward.privateInPublic true in
/-- Field-valued points of `X`, with morphisms induced from the slice category `Over X`. -/
@[stacks 01J9 "field-valued points of a scheme"]
abbrev FieldValuedPoint (X : Scheme.{u}) :=
  InducedCategory (Over X) (fieldValuedPointOver (X := X))

namespace FieldValuedPoint

variable {X : Scheme.{u}}

set_option backward.privateInPublic true in
/-- The source-field carrier of a field-valued point. -/
abbrev K (p : FieldValuedPoint X) : Type u := FieldValuedPointObj.K p

set_option backward.privateInPublic true in
/-- The field structure stored in a field-valued point. -/
abbrev field (p : FieldValuedPoint X) : Field p.K := FieldValuedPointObj.field p

attribute [instance] FieldValuedPoint.field
attribute [stacks 01J9 "field-valued point field structure"] FieldValuedPoint.field
attribute [stacks 01J9 "field-valued point source field"] FieldValuedPoint.K

set_option backward.privateInPublic true in
/-- The morphism from the source-field spectrum of a field-valued point to its scheme. -/
abbrev hom (p : FieldValuedPoint X) : Spec (.of p.K) ⟶ X := FieldValuedPointObj.hom p

attribute [stacks 01J9 "field-valued point scheme morphism"] FieldValuedPoint.hom

set_option backward.privateInPublic true in
/-- Construct a field-valued point from a specified field and spectrum-to-scheme morphism. -/
abbrev of (K : Type u) [Field K] (hom : Spec (.of K) ⟶ X) : FieldValuedPoint X where
  K := K
  hom := hom

/-- A field-valued point regarded as an object of the slice category over
`X`. -/
@[stacks 01J9 "field-valued point over object"]
def over (p : FieldValuedPoint X) : Over X :=
  Over.mk p.hom

/-- The fully faithful functor from field-valued points to the slice over
`X`. -/
@[stacks 01J9 "field-valued points in the slice category"]
def toOver (X : Scheme.{u}) : FieldValuedPoint X ⥤ Over X :=
  inducedFunctor FieldValuedPoint.over

/-- The slice embedding of field-valued points is fully faithful. -/
@[stacks 01J9 "field-valued point slice embedding is fully faithful"]
def toOverFullyFaithful (X : Scheme.{u}) : (toOver X).FullyFaithful :=
  fullyFaithfulInducedFunctor FieldValuedPoint.over

/-- The object map of `toOver` is the explicit slice object. -/
@[simp, stacks 01J9 "field-valued point slice-object readout"]
theorem toOver_obj (p : FieldValuedPoint X) :
    (toOver X).obj p = p.over := rfl

/-- The morphism map of `toOver` is the underlying slice morphism. -/
@[simp, stacks 01J9 "field-valued point slice-morphism readout"]
theorem toOver_map {p q : FieldValuedPoint X} (f : p ⟶ q) :
    (toOver X).map f = f.hom := rfl

/-- Construct a morphism of field-valued points from a map of their source spectra whose
triangle over `X` commutes. -/
@[stacks 01J9 "field-valued point morphism constructor"]
def homMk {p q : FieldValuedPoint X}
    (f : Spec (.of p.K) ⟶ Spec (.of q.K)) (fac : f ≫ q.hom = p.hom) : p ⟶ q :=
  InducedCategory.homMk (Over.homMk f fac)

/-- The map between source field spectra underlying a morphism of field-valued points. -/
@[stacks 01J9 "underlying map of a field-valued point morphism"]
abbrev schemeHom {p q : FieldValuedPoint X} (f : p ⟶ q) :
    Spec (.of p.K) ⟶ Spec (.of q.K) :=
  f.hom.left

/-- The contravariant field homomorphism underlying a morphism of field-valued points. -/
@[stacks 01J9 "underlying field homomorphism of a field-valued point morphism"]
abbrev fieldHom {p q : FieldValuedPoint X} (f : p ⟶ q) :
    CommRingCat.of q.K ⟶ CommRingCat.of p.K :=
  Spec.homEquiv (schemeHom f)

namespace fieldHom

/-- Applying `Spec.map` to the underlying field homomorphism recovers the source-spectrum map. -/
@[simp, stacks 01J9 "field-valued point field-homomorphism spectrum readout"]
theorem specMap {p q : FieldValuedPoint X} (f : p ⟶ q) :
    Spec.map (fieldHom f) = schemeHom f := by
  exact Spec.map_preimage _

/-- The field homomorphism underlying an identity is the identity. -/
@[simp, stacks 01J9 "field-valued point identity field homomorphism"]
theorem id (p : FieldValuedPoint X) : fieldHom (𝟙 p) = 𝟙 (CommRingCat.of p.K) := by
  exact Spec.preimage_id

/-- Underlying field homomorphisms reverse composition of field-valued-point morphisms. -/
@[simp, stacks 01J9 "field-valued point composite field homomorphism"]
theorem comp {p q r : FieldValuedPoint X} (f : p ⟶ q) (g : q ⟶ r) :
    fieldHom (f ≫ g) = fieldHom g ≫ fieldHom f := by
  exact Spec.preimage_comp _ _

end fieldHom

/-- The morphism constructed by `homMk` has the prescribed underlying scheme map. -/
@[simp, stacks 01J9 "field-valued point morphism constructor readout"]
theorem schemeHom_homMk {p q : FieldValuedPoint X}
    (f : Spec (.of p.K) ⟶ Spec (.of q.K)) (fac : f ≫ q.hom = p.hom) :
    schemeHom (homMk f fac) = f := rfl

/-- The underlying scheme map of a field-valued point morphism commutes with the maps to `X`. -/
@[reassoc, stacks 01J9 "field-valued point morphism triangle"]
theorem schemeHom_fac {p q : FieldValuedPoint X} (f : p ⟶ q) :
    schemeHom f ≫ q.hom = p.hom := by
  exact Over.w f.hom

/-- The underlying scheme map of an identity field-valued point morphism is the identity. -/
@[simp, stacks 01J9 "field-valued point identity map"]
theorem schemeHom_id (p : FieldValuedPoint X) :
    schemeHom (𝟙 p) = 𝟙 (Spec (.of p.K)) := rfl

/-- Taking the underlying scheme map preserves composition of field-valued point morphisms. -/
@[simp, stacks 01J9 "field-valued point composition map"]
theorem schemeHom_comp {p q r : FieldValuedPoint X} (f : p ⟶ q) (g : q ⟶ r) :
    schemeHom (f ≫ g) = schemeHom f ≫ schemeHom g := rfl

/-- Transport of a field-valued point induces transport of its source spectrum. -/
@[simp]
theorem schemeHom_eqToHom {p q : FieldValuedPoint X} (h : p = q) :
    schemeHom (eqToHom h) =
      eqToHom (congrArg (fun p : FieldValuedPoint X ↦ Spec (.of p.K)) h) := by
  subst h
  rfl

/-- Morphisms of field-valued points are determined by their maps between source spectra. -/
@[ext, stacks 01J9 "field-valued point morphism extensionality"]
theorem hom_ext {p q : FieldValuedPoint X} {f g : p ⟶ q}
    (h : schemeHom f = schemeHom g) : f = g := by
  apply InducedCategory.hom_ext
  exact Over.OverMorphism.ext h

/-- A factorization from `p` to `q` is a morphism between their field spectra
over `X`.  Existence of such a factorization says that `p` dominates `q`. -/
@[stacks 01J9 "field-valued point factorization"]
abbrev Factorization (p q : FieldValuedPoint X) :=
  p ⟶ q

/-- Postcompose a field-valued point with a morphism of schemes. -/
@[stacks 01J9 "postcomposition of a field-valued point"]
def map {Y : Scheme.{u}} (p : FieldValuedPoint X) (g : X ⟶ Y) :
    FieldValuedPoint Y :=
  of p.K (p.hom ≫ g)

/-- Postcomposition by an identity scheme morphism leaves a field-valued point unchanged. -/
@[simp, stacks 01J9 "field-valued point map identity"]
theorem map_id (p : FieldValuedPoint X) :
    p.map (𝟙 X) = p := by
  cases p
  simp [map, of, Category.comp_id]

/-- Postcomposition of a field-valued point is associative. -/
@[simp, stacks 01J9 "field-valued point map composition"]
theorem map_comp {Y Z : Scheme.{u}} (p : FieldValuedPoint X)
    (g : X ⟶ Y) (h : Y ⟶ Z) :
    p.map (g ≫ h) = (p.map g).map h := by
  change of p.K (p.hom ≫ (g ≫ h)) = of p.K ((p.hom ≫ g) ≫ h)
  rw [Category.assoc]

/-- The scheme morphism of a postcomposed field-valued point is the evident composite. -/
@[simp, stacks 01J9 "postcomposed field-valued point scheme-map readout"]
theorem map_hom {Y : Scheme.{u}} (p : FieldValuedPoint X) (g : X ⟶ Y) :
    (p.map g).hom = p.hom ≫ g := rfl

/-- The explicit slice object of a postcomposed point agrees with `Over.map`. -/
@[simp, stacks 01J9 "postcomposed field-valued point slice readout"]
theorem map_over {Y : Scheme.{u}} (p : FieldValuedPoint X) (g : X ⟶ Y) :
    (p.map g).over = (Over.map g).obj p.over := rfl

/-- Postcompose a morphism of field-valued points with a scheme morphism. -/
@[reassoc, stacks 01J9 "postcomposed field-valued point morphism triangle"]
theorem mapHom_fac {Y : Scheme.{u}} (g : X ⟶ Y) {p q : FieldValuedPoint X}
    (f : p ⟶ q) :
    schemeHom f ≫ (q.map g).hom = (p.map g).hom := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ g) (schemeHom_fac f))

/-- Postcompose a morphism of field-valued points with a scheme morphism. -/
@[stacks 01J9 "postcomposition of a field-valued point morphism"]
def mapHom {Y : Scheme.{u}} (g : X ⟶ Y) {p q : FieldValuedPoint X} (f : p ⟶ q) :
    p.map g ⟶ q.map g :=
  InducedCategory.homMk ((Over.map g).map f.hom)

/-- The slice morphism underlying `mapHom` is the canonical `Over.map` image. -/
@[simp, stacks 01J9 "postcomposed field-valued point slice-morphism readout"]
theorem mapHom_hom {Y : Scheme.{u}} (g : X ⟶ Y) {p q : FieldValuedPoint X}
    (f : p ⟶ q) :
    (mapHom g f).hom = (Over.map g).map f.hom := rfl

/-- The underlying source-spectrum map is unchanged by postcomposition. -/
@[simp, stacks 01J9 "postcomposed field-valued point morphism readout"]
theorem schemeHom_mapHom {Y : Scheme.{u}} (g : X ⟶ Y) {p q : FieldValuedPoint X}
    (f : p ⟶ q) :
    schemeHom (mapHom g f) = schemeHom f := rfl

/-- Postcompose a field-valued-point factorization with a scheme morphism. -/
@[stacks 01J9 "postcomposition of a field-valued point factorization"]
def Factorization.map {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (f : p.Factorization q) (g : X ⟶ Y) : (p.map g).Factorization (q.map g) :=
  mapHom g f

/-- The source-spectrum map of a postcomposed factorization is unchanged. -/
@[simp, stacks 01J9 "postcomposed factorization map readout"]
theorem Factorization.map_hom {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (f : p.Factorization q) (g : X ⟶ Y) :
    schemeHom (f.map g) = schemeHom f := rfl

/-- Postcomposition sends identity morphisms to identity morphisms. -/
@[simp, stacks 01J9 "postcomposition identity morphism"]
theorem mapHom_id {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    mapHom g (𝟙 p) = 𝟙 (p.map g) := by
  apply hom_ext
  rfl

/-- Postcomposition preserves composition of field-valued point morphisms. -/
@[simp, stacks 01J9 "postcomposition composite morphism"]
theorem mapHom_comp {Y : Scheme.{u}} (g : X ⟶ Y) {p q r : FieldValuedPoint X}
    (f : p ⟶ q) (h : q ⟶ r) :
    mapHom g (f ≫ h) = mapHom g f ≫ mapHom g h := by
  apply hom_ext
  rfl

/-- The functor on field-valued points induced by postcomposition with a scheme morphism. -/
@[stacks 01J9 "postcomposition functor on field-valued points"]
def mapFunctor {Y : Scheme.{u}} (g : X ⟶ Y) :
    FieldValuedPoint X ⥤ FieldValuedPoint Y where
  obj p := p.map g
  map f := mapHom g f
  map_id := mapHom_id g
  map_comp := mapHom_comp g

/-- The object map of the postcomposition functor. -/
@[simp, stacks 01J9 "postcomposition functor object readout"]
theorem mapFunctor_obj {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    (mapFunctor g).obj p = p.map g := rfl

/-- The morphism map of the postcomposition functor. -/
@[simp, stacks 01J9 "postcomposition functor morphism readout"]
theorem mapFunctor_map {Y : Scheme.{u}} (g : X ⟶ Y) {p q : FieldValuedPoint X}
    (f : p ⟶ q) :
    (mapFunctor g).map f = mapHom g f := rfl

/-- Postcomposition is faithful on morphisms of field-valued points. -/
@[stacks 01J9 "postcomposition functor on field-valued points is faithful"]
instance mapFunctor_faithful {Y : Scheme.{u}} (g : X ⟶ Y) :
    (mapFunctor g).Faithful := by
  refine ⟨fun h ↦ ?_⟩
  apply hom_ext
  have hh := congrArg (schemeHom (X := Y)) h
  exact hh

namespace mapFunctor

/-- Postcomposition followed by the slice embedding is the restriction of canonical slice
postcomposition. -/
@[simp, stacks 01J9 "postcomposition functor slice comparison"]
theorem comp_toOver {Y : Scheme.{u}} (g : X ⟶ Y) :
    mapFunctor g ⋙ toOver Y = toOver X ⋙ Over.map g := rfl

/-- Postcomposition by an identity morphism is the identity functor on field-valued points. -/
@[stacks 01J9 "identity postcomposition functor"]
theorem mapId_eq (X : Scheme.{u}) :
    mapFunctor (𝟙 X) = 𝟭 (FieldValuedPoint X) := by
  refine CategoryTheory.Functor.ext (F := mapFunctor (𝟙 X))
    (G := 𝟭 (FieldValuedPoint X)) (fun p : FieldValuedPoint X ↦ FieldValuedPoint.map_id p) ?_
  intro p q f
  apply hom_ext
  change schemeHom f = schemeHom (eqToHom (FieldValuedPoint.map_id p)) ≫ schemeHom f ≫
    schemeHom (eqToHom (FieldValuedPoint.map_id q).symm)
  simp only [schemeHom_eqToHom]
  change schemeHom f = (𝟙 (Spec (.of p.K))) ≫ schemeHom f ≫ (𝟙 (Spec (.of q.K)))
  simp only [Category.id_comp, Category.comp_id]

/-- Postcomposition functors respect composition of scheme morphisms. -/
@[stacks 01J9 "composition of postcomposition functors"]
theorem mapComp_eq {Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    mapFunctor (g ≫ h) = mapFunctor g ⋙ mapFunctor h := by
  refine CategoryTheory.Functor.ext (F := mapFunctor (g ≫ h))
    (G := mapFunctor g ⋙ mapFunctor h)
    (fun p : FieldValuedPoint X ↦ FieldValuedPoint.map_comp p g h) ?_
  intro p q f
  apply hom_ext
  simp only [Functor.comp_map, mapFunctor_map, schemeHom_mapHom, schemeHom_comp,
    schemeHom_eqToHom]
  change schemeHom f = (𝟙 (Spec (.of p.K))) ≫ schemeHom f ≫ (𝟙 (Spec (.of q.K)))
  simp only [Category.id_comp, Category.comp_id]

end mapFunctor

/-- The postcomposition action of schemes on the categories of field-valued points. -/
@[stacks 01J9 "field-valued point action on schemes"]
def action : Scheme.{u} ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (FieldValuedPoint X)
  map g := (mapFunctor g).toCatHom
  map_id X := congr($(mapFunctor.mapId_eq X).toCatHom)
  map_comp g h := congr($(mapFunctor.mapComp_eq g h).toCatHom)

/-- The canonical comparison from the field-valued-point action to the slice action. -/
@[stacks 01J9 "field-valued point action in the slice action"]
def toOverNatTrans : action ⟶ Over.mapFunctor Scheme.{u} where
  app X := (toOver X).toCatHom
  naturality := fun {_ _} g => congr($(mapFunctor.comp_toOver g).toCatHom)

end FieldValuedPoint

end AlgebraicGeometry.Scheme
