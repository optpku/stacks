module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Basic

/-!
# Equivalence and residue-field representatives of field-valued points

This file defines the common-extension equivalence relation and constructs the
canonical residue-field point, terminal in the category with fixed image.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme
namespace FieldValuedPoint

variable {X : Scheme.{u}}

/-- The image in `X` of the unique point of the source field spectrum. -/
@[stacks 01J9 "field-valued point image"]
def image (p : FieldValuedPoint X) : X :=
  p.hom (IsLocalRing.closedPoint p.K)

/-- The image of a postcomposed field-valued point is the image under the scheme morphism. -/
@[simp, stacks 01J9 "image of a postcomposed field-valued point"]
theorem image_map {Y : Scheme.{u}} (p : FieldValuedPoint X) (g : X ⟶ Y) :
    (p.map g).image = g p.image := by
  exact Scheme.Hom.comp_apply _ _ _

/-- A morphism of field-valued points preserves the image in the target scheme. -/
@[stacks 01J9 "field-valued point morphisms preserve image"]
theorem image_eq_of_hom {p q : FieldValuedPoint X} (f : p ⟶ q) :
    p.image = q.image := by
  have h := congrArg (fun g : Spec (.of p.K) ⟶ X ↦
    g (IsLocalRing.closedPoint p.K)) (schemeHom_fac f)
  change q.hom (schemeHom f (IsLocalRing.closedPoint p.K)) = p.image at h
  simpa only [image, Subsingleton.elim (schemeHom f (IsLocalRing.closedPoint p.K))
    (IsLocalRing.closedPoint q.K)] using h.symm

/-- The domination relation on field-valued points. -/
@[stacks 01J9 "field-valued point domination"]
def Dominates (p q : FieldValuedPoint X) : Prop :=
  Nonempty (Factorization p q)

/-- Every field-valued point dominates itself. -/
@[refl, stacks 01J9 "field-valued point domination reflexivity"]
theorem Dominates.refl (p : FieldValuedPoint X) : Dominates p p := by
  exact ⟨𝟙 p⟩

/-- Domination of field-valued points is transitive. -/
@[trans, stacks 01J9 "field-valued point domination transitivity"]
theorem Dominates.trans {p q r : FieldValuedPoint X} :
    Dominates p q → Dominates q r → Dominates p r := by
  rintro ⟨f⟩ ⟨g⟩
  exact ⟨f ≫ g⟩

/-- Domination implies equality of the image points. -/
@[stacks 01J9 "domination preserves image"]
theorem image_eq_of_dominates {p q : FieldValuedPoint X}
    (h : Dominates p q) : p.image = q.image := by
  obtain ⟨f⟩ := h
  exact image_eq_of_hom f

/-- A common extension of `p` and `q` is a field-valued point dominating both
of them. -/
@[stacks 01J9 "common field-valued extension"]
structure CommonExtension (p q : FieldValuedPoint X) where
  /-- The common field-valued extension. -/
  point : FieldValuedPoint X
  /-- Its factorization through `p`. -/
  left : point.Factorization p
  /-- Its factorization through `q`. -/
  right : point.Factorization q

attribute [stacks 01J9 "common field-valued extension point"] CommonExtension.point
attribute [stacks 01J9 "common field-valued extension left leg"] CommonExtension.left
attribute [stacks 01J9 "common field-valued extension right leg"] CommonExtension.right

/-- Build a common extension from a single factorization. -/
@[stacks 01J9 "common extension from a factorization"]
def CommonExtension.ofFactorization {p q : FieldValuedPoint X}
    (f : p.Factorization q) : CommonExtension p q where
  point := p
  left := 𝟙 p
  right := f

/-- A field-valued point is equivalent to another when they have a common
field-valued extension over `X`. -/
@[stacks 01J9 "equivalence of field-valued points"]
def Equivalent (p q : FieldValuedPoint X) : Prop :=
  Nonempty (CommonExtension p q)

/-- A domination exhibits two field-valued points as equivalent. -/
@[stacks 01J9 "domination implies equivalence of field-valued points"]
theorem Dominates.equivalent {p q : FieldValuedPoint X}
    (h : Dominates p q) : Equivalent p q := by
  obtain ⟨f⟩ := h
  exact ⟨CommonExtension.ofFactorization f⟩

/-- The tautological common extension of a field-valued point with itself. -/
@[stacks 01J9 "reflexive common field-valued extension"]
def CommonExtension.refl (p : FieldValuedPoint X) : CommonExtension p p where
  point := p
  left := 𝟙 p
  right := 𝟙 p

/-- Reverse the two legs of a common extension. -/
@[stacks 01J9 "symmetric common field-valued extension"]
def CommonExtension.symm {p q : FieldValuedPoint X}
    (e : CommonExtension p q) : CommonExtension q p where
  point := e.point
  left := e.right
  right := e.left

/-- Postcompose both legs of a common extension with a scheme morphism. -/
@[stacks 01J9 "postcomposition of a common field-valued extension"]
def CommonExtension.map {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (e : CommonExtension p q) (g : X ⟶ Y) :
    CommonExtension (p.map g) (q.map g) where
  point := e.point.map g
  left := e.left.map g
  right := e.right.map g

/-- The common-extension point is postcomposed componentwise. -/
@[simp, stacks 01J9 "common-extension point postcomposition readout"]
theorem CommonExtension.map_point {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (e : CommonExtension p q) (g : X ⟶ Y) :
    (e.map g).point = e.point.map g := rfl

/-- The left leg of a postcomposed common extension is the postcomposed left leg. -/
@[simp, stacks 01J9 "common-extension left-leg postcomposition readout"]
theorem CommonExtension.map_left {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (e : CommonExtension p q) (g : X ⟶ Y) :
    (e.map g).left = e.left.map g := rfl

/-- The right leg of a postcomposed common extension is the postcomposed right leg. -/
@[simp, stacks 01J9 "common-extension right-leg postcomposition readout"]
theorem CommonExtension.map_right {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (e : CommonExtension p q) (g : X ⟶ Y) :
    (e.map g).right = e.right.map g := rfl

/-- Domination is preserved by postcomposition with a scheme morphism. -/
@[stacks 01J9 "postcomposition preserves field-valued point domination"]
theorem Dominates.map {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (h : Dominates p q) (g : X ⟶ Y) :
    Dominates (p.map g) (q.map g) := by
  obtain ⟨f⟩ := h
  exact ⟨f.map g⟩

/-- Equivalence is preserved by postcomposition with a scheme morphism. -/
@[stacks 01J9 "postcomposition preserves field-valued point equivalence"]
theorem Equivalent.map {Y : Scheme.{u}} {p q : FieldValuedPoint X}
    (h : Equivalent p q) (g : X ⟶ Y) :
    Equivalent (p.map g) (q.map g) := by
  obtain ⟨e⟩ := h
  exact ⟨e.map g⟩

/-- Equivalence of field-valued points is reflexive. -/
@[refl, stacks 01J9 "field-valued point equivalence reflexivity"]
theorem Equivalent.refl (p : FieldValuedPoint X) : Equivalent p p := by
  exact ⟨CommonExtension.refl p⟩

/-- Equivalence of field-valued points is symmetric. -/
@[symm, stacks 01J9 "field-valued point equivalence symmetry"]
theorem Equivalent.symm {p q : FieldValuedPoint X} :
    Equivalent p q → Equivalent q p := by
  rintro ⟨e⟩
  exact ⟨e.symm⟩

/-- Two factorizations through one field-valued point admit a common field extension. -/
theorem nonempty_commonExtension_of_homs {p q r : FieldValuedPoint X}
    (f : p ⟶ r) (g : q ⟶ r) : Nonempty (CommonExtension p q) := by
  letI : Algebra r.K p.K := (fieldHom f).hom.toAlgebra
  letI : Algebra r.K q.K := (fieldHom g).hom.toAlgebra
  obtain ⟨M, hM, hAlgebra, i, j, _, _⟩ :=
    FieldExtension.existsCommonOverfield (k := r.K) (E := p.K) (F := q.K)
  letI := hM
  letI := hAlgebra
  have hfield : fieldHom f ≫ CommRingCat.ofHom i.toRingHom =
      fieldHom g ≫ CommRingCat.ofHom j.toRingHom := by
    apply CommRingCat.hom_ext
    change i.toRingHom.comp (algebraMap r.K p.K) =
      j.toRingHom.comp (algebraMap r.K q.K)
    ext x
    exact (i.commutes x).trans (j.commutes x).symm
  let a := Spec.map (CommRingCat.ofHom i.toRingHom)
  let b := Spec.map (CommRingCat.ofHom j.toRingHom)
  have hab : a ≫ schemeHom f = b ≫ schemeHom g := by
    dsimp only [a, b]
    rw [← fieldHom.specMap f, ← fieldHom.specMap g,
      ← Spec.map_comp, ← Spec.map_comp, hfield]
  refine ⟨{ point := of M (a ≫ p.hom), left := homMk a rfl, right := homMk b ?_ }⟩
  change b ≫ q.hom = a ≫ p.hom
  rw [← schemeHom_fac g, ← Category.assoc, ← hab, Category.assoc, schemeHom_fac f]

/-- Equivalence of field-valued points is transitive. -/
@[trans, stacks 01J9 "field-valued point equivalence transitivity"]
theorem Equivalent.trans {p q r : FieldValuedPoint X} :
    Equivalent p q → Equivalent q r → Equivalent p r := by
  rintro ⟨e⟩ ⟨e'⟩
  obtain ⟨c⟩ := nonempty_commonExtension_of_homs e.right e'.left
  exact ⟨{ point := c.point, left := c.left ≫ e.left, right := c.right ≫ e'.right }⟩

/-- Common-extension equivalence is the canonical zigzag relation in the category of
field-valued points. -/
@[stacks 01J9 "field-valued point equivalence as a categorical zigzag"]
theorem equivalent_iff_zigzag (p q : FieldValuedPoint X) :
    Equivalent p q ↔ Zigzag p q := by
  constructor
  · rintro ⟨e⟩
    exact Zigzag.of_inv_hom e.left e.right
  · intro h
    induction h with
    | refl => exact Equivalent.refl _
    | tail h h' ih =>
      rcases h' with f | f
      · exact ih.trans (Dominates.equivalent f)
      · exact ih.trans (Dominates.equivalent f).symm

/-- Two field-valued points determine the same Mathlib connected component exactly when they
have a common field-valued extension. -/
@[stacks 01J9 "field-valued point connected-component criterion"]
theorem connectedComponents_mk_eq_iff (p q : FieldValuedPoint X) :
    CategoryTheory.ConnectedComponents.mk p =
      CategoryTheory.ConnectedComponents.mk q ↔ Equivalent p q := by
  exact Quotient.eq.trans (equivalent_iff_zigzag p q).symm

/-- The canonical field-valued point `Spec κ(x) ⟶ X`. -/
@[stacks 01J9 "canonical residue-field point"]
def residuePoint (x : X) : FieldValuedPoint X :=
  of (X.residueField x) (X.fromSpecResidueField x)

/-- The image of the canonical residue-field point is the original point. -/
@[simp, stacks 01J9 "residue-field point image"]
theorem image_residuePoint (x : X) : image (residuePoint x) = x := by
  exact Scheme.fromSpecResidueField_apply x _

/-- The canonical embedding `κ(p.image) ⟶ p.K`. -/
@[stacks 01J9 "residue-field embedding of a field-valued point"]
def residueFieldHom (p : FieldValuedPoint X) :
    X.residueField p.image ⟶ .of p.K :=
  (Scheme.SpecToEquivOfField p.K X p.hom).2

/-- The morphism from a field-valued point to the spectrum of the residue
field of its image. -/
@[stacks 01J9 "field-valued point residue factorization map"]
def toResiduePoint (p : FieldValuedPoint X) :
    Spec (.of p.K) ⟶ Spec (X.residueField p.image) :=
  Spec.map p.residueFieldHom

/-- The canonical residue-field factorization recovers the original
field-valued point. -/
@[reassoc, stacks 01J9 "residue-field factorization computation"]
theorem toResiduePoint_comp (p : FieldValuedPoint X) :
    p.toResiduePoint ≫ (residuePoint p.image).hom = p.hom := by
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField p.K X p.hom

/-- The canonical factorization of a field-valued point through the
residue-field point of its image. -/
@[stacks 01J9 "canonical factorization through the residue-field point"]
def factorToResiduePoint (p : FieldValuedPoint X) :
    p.Factorization (residuePoint p.image) :=
  homMk p.toResiduePoint
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField p.K X p.hom)

/-- The canonical factorization of a postcomposed residue-field point through the residue-field
point of its new image. -/
@[reassoc, stacks 01J9 "residue-field point postcomposition factorization"]
theorem residuePoint_map_fac {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    Spec.map (g.residueFieldMap x) ≫ (residuePoint (g x)).hom =
      (residuePoint x).hom ≫ g := by
  exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := g) x

/-- The induced morphism from a postcomposed residue-field point to the residue-field point of its
image. -/
@[stacks 01J9 "residue-field point postcomposition map"]
def residuePoint.mapFactor {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    (residuePoint x).map g ⟶ residuePoint (g x) :=
  homMk (Spec.map (g.residueFieldMap x))
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := g) x)

/-- The source-spectrum map of the residue-point postcomposition factorization. -/
@[simp, stacks 01J9 "residue-field point postcomposition map readout"]
theorem schemeHom_mapFactor {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    schemeHom (residuePoint.mapFactor g x) = Spec.map (g.residueFieldMap x) := rfl

namespace factorToResiduePoint

/-- The canonical factorization to a residue-field point is compatible with postcomposition. -/
@[stacks 01J9 "postcomposed residue-field factorization"]
def map {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    p.map g ⟶ residuePoint (g p.image) :=
  mapHom g p.factorToResiduePoint ≫ residuePoint.mapFactor g p.image

/-- The source-spectrum map of the postcomposed canonical residue-field factorization. -/
@[simp, stacks 01J9 "postcomposed residue-field factorization readout"]
theorem schemeHom_map {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    schemeHom (map g p) =
      schemeHom p.factorToResiduePoint ≫ Spec.map (g.residueFieldMap p.image) := by
  exact schemeHom_comp _ _

/-- The postcomposed canonical factorization agrees with the canonical factorization of the
postcomposed point, after transporting the target along `image_map`. -/
@[stacks 01J9 "postcomposed residue-field factorization coherence"]
theorem map_eq_factor {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    map g p =
      (p.map g).factorToResiduePoint ≫
        eqToHom (congrArg (residuePoint (X := Y)) (image_map p g)) := by
  apply hom_ext
  apply (cancel_mono (Y.fromSpecResidueField (g p.image))).1
  exact (schemeHom_fac _).trans (schemeHom_fac _).symm

end factorToResiduePoint

/-- The factorization through the residue-field point is unique. -/
@[stacks 01J9 "residue-field factorization uniqueness"]
theorem factorToResiduePoint_unique (p : FieldValuedPoint X)
    (f : p.Factorization (residuePoint p.image)) :
    f = p.factorToResiduePoint := by
  apply hom_ext
  apply (cancel_mono (X.fromSpecResidueField p.image)).1
  exact (schemeHom_fac _).trans (schemeHom_fac _).symm

/-- The object property of having image equal to `x`. -/
@[stacks 01J9 "fixed-image object property"]
def imageFiberProperty (x : X) : ObjectProperty (FieldValuedPoint X) :=
  fun p ↦ p.image = x

/-- The full category of field-valued points whose image is `x`. -/
@[stacks 01J9 "fixed-image category of field-valued points"]
abbrev ImageFiber (x : X) :=
  (imageFiberProperty x).FullSubcategory

/-- Postcomposition sends the image fiber over `x` into the image fiber over `g x`. -/
@[stacks 01J9 "fixed-image fiber reindexing condition"]
theorem imageFiberProperty.map {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    imageFiberProperty x ≤
      (imageFiberProperty (g x)).inverseImage (mapFunctor g) := by
  intro p hp
  exact (image_map p g).trans (congrArg g hp)

/-- Reindex the fixed-image category along a scheme morphism. -/
@[stacks 01J9 "fixed-image fiber reindexing functor"]
def ImageFiber.map {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    ImageFiber x ⥤ ImageFiber (g x) :=
  ObjectProperty.FullSubcategory.restrict (mapFunctor g) (imageFiberProperty.map g x)

/-- The object map of fixed-image fiber reindexing is postcomposition of representatives. -/
@[simp, stacks 01J9 "fixed-image fiber object reindexing readout"]
theorem ImageFiber.map_obj_obj {Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
    (p : ImageFiber x) :
    ((ImageFiber.map g x).obj p).obj = p.obj.map g := rfl

/-- The morphism map of fixed-image fiber reindexing is postcomposition of representatives. -/
@[simp, stacks 01J9 "fixed-image fiber morphism reindexing readout"]
theorem ImageFiber.map_map_hom {Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
    {p q : ImageFiber x} (f : p ⟶ q) :
    ((ImageFiber.map g x).map f).hom = mapHom g f.hom := rfl

/-- A field-valued point as an object of the full category over its own image. -/
@[stacks 01J9 "field-valued point in its image fiber"]
def inImageFiber (p : FieldValuedPoint X) : ImageFiber p.image :=
  ⟨p, rfl⟩

/-- The residue-field point as an object of the fixed-image category. -/
@[stacks 01J9 "residue-field point in the image fiber"]
def residuePointInFiber (x : X) : ImageFiber x :=
  ⟨residuePoint x,
    Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint (X.residueField x))⟩

/-- The residue-field factor gives the canonical comparison from the reindexed residue point to
the residue point of `g x`. -/
@[stacks 01J9 "fixed-image residue reindexing factor"]
def ImageFiber.mapResidueFactor {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    (ImageFiber.map g x).obj (residuePointInFiber x) ⟶ residuePointInFiber (g x) :=
  ObjectProperty.homMk (residuePoint.mapFactor g x)

/-- The underlying field-valued-point map of the reindexed residue factor. -/
@[simp, stacks 01J9 "fixed-image residue reindexing factor readout"]
theorem ImageFiber.mapResidueFactor_hom {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    (ImageFiber.mapResidueFactor g x).hom = residuePoint.mapFactor g x := rfl

/-- The canonical morphism from a field-valued point over `x` to the
residue-field point over `x`. -/
@[stacks 01J9 "field-valued point fiber factorization"]
def ImageFiber.factor {x : X} (p : ImageFiber x) :
    p ⟶ residuePointInFiber x :=
  ObjectProperty.homMk
    (p.obj.factorToResiduePoint ≫
      eqToHom (congrArg (residuePoint (X := X)) p.property))

/-- The canonical morphism to the residue-field point in a fixed-image fiber
is unique. -/
@[stacks 01J9 "fixed-image residue factorization uniqueness"]
theorem ImageFiber.factor_unique {x : X} (p : ImageFiber x)
    (f : p ⟶ residuePointInFiber x) : f = ImageFiber.factor p := by
  apply ObjectProperty.hom_ext
  apply hom_ext
  apply (cancel_mono (X.fromSpecResidueField x)).1
  exact (schemeHom_fac _).trans (schemeHom_fac _).symm

/-- The reindexed residue factor is the canonical terminal factor in the target image fiber. -/
@[simp, stacks 01J9 "fixed-image residue reindexing terminal factor"]
theorem ImageFiber.mapResidueFactor_eq_factor {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    ImageFiber.mapResidueFactor g x =
      ImageFiber.factor ((ImageFiber.map g x).obj (residuePointInFiber x)) := by
  exact ImageFiber.factor_unique _ _

/-- The residue-field point is terminal in the category of field-valued points
with fixed image. -/
@[stacks 01J9 "terminal residue-field point in a fixed-image category"]
def residuePoint_isTerminal (x : X) :
    IsTerminal (residuePointInFiber x) :=
  IsTerminal.ofUniqueHom
    (fun p ↦ ImageFiber.factor p)
    (fun p f ↦ ImageFiber.factor_unique p f)

/-- The canonical isomorphism between two terminal objects in a fixed-image
category. -/
@[stacks 01J9 "canonical isomorphism in an image fiber"]
def ImageFiber.terminalIso {x : X} {p q : ImageFiber x}
    (hp : IsTerminal p) (hq : IsTerminal q) : p ≅ q :=
  hp.uniqueUpToIso hq

/-- Every isomorphism between terminal field-valued points with fixed image is
the canonical one. -/
@[stacks 01J9 "uniqueness of the minimal field-valued representative"]
theorem ImageFiber.terminalIso_unique {x : X} {p q : ImageFiber x}
    (hp : IsTerminal p) (hq : IsTerminal q) (e : p ≅ q) :
    e = ImageFiber.terminalIso hp hq := by
  apply Iso.ext
  exact hq.hom_ext _ _

end FieldValuedPoint

end AlgebraicGeometry.Scheme
