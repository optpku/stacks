module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Equivalence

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

namespace FieldValuedPoint

variable {X : Scheme.{u}}

/-- A smallest representative is dominated by every equivalent field-valued
point. -/
@[stacks 01J9 "smallest field-valued representative"]
def IsSmallest (q : FieldValuedPoint X) : Prop :=
  ∀ p, Equivalent p q → Dominates p q

/-- A terminal representative admits a unique factorization from every field-valued point with
the same image. The data-bearing categorical owner remains the explicit term
`IsTerminal q.inImageFiber`; this predicate does not hide such a certificate. -/
@[stacks 01J9 "terminal field-valued representative"]
def IsTerminalRepresentative (q : FieldValuedPoint X) : Prop :=
  ∀ p : FieldValuedPoint X, p.image = q.image →
    Nonempty (p.Factorization q) ∧ Subsingleton (p.Factorization q)

/-- A field-valued point is a terminal representative exactly when its fixed-image object admits
a terminality certificate. This is a proposition-level characterization; concrete isomorphisms
are obtained from `ImageFiber.terminalIso` after fixing the image fiber explicitly. -/
@[stacks 01J9 "terminal-representative categorical criterion"]
theorem isTerminalRepresentative_iff (q : FieldValuedPoint X) :
    IsTerminalRepresentative q ↔ Nonempty (IsTerminal q.inImageFiber) := by
  classical
  constructor
  · intro h
    refine ⟨IsTerminal.ofUniqueHom
      (fun p ↦ ObjectProperty.homMk (h p.obj p.property).1.some) ?_⟩
    intro p f
    apply ObjectProperty.hom_ext
    exact (h p.obj p.property).2.elim _ _
  · rintro ⟨h⟩ p hp
    let p' : ImageFiber q.image := ⟨p, hp⟩
    refine ⟨⟨(h.from p').hom⟩, ⟨fun f g ↦ ?_⟩⟩
    exact congrArg InducedCategory.Hom.hom
      (h.hom_ext (ObjectProperty.homMk f : p' ⟶ q.inImageFiber)
        (ObjectProperty.homMk g))

/-- Reusable consequence: the residue-field point is a smallest representative of its
equivalence class. -/
@[stacks 01J9 "minimal residue-field representative"]
theorem residuePoint_isSmallest (x : X) : IsSmallest (residuePoint x) := by
  intro p hp
  obtain ⟨e⟩ := hp
  have h : p.image = x :=
    (image_eq_of_hom e.left).symm.trans
      ((image_eq_of_hom e.right).trans (image_residuePoint x))
  exact ⟨p.factorToResiduePoint ≫ eqToHom (congrArg residuePoint h)⟩

/-- The residue-field point is terminal among the representatives of its
equivalence class. -/
@[stacks 01J9 "source-facing terminal residue-field representative"]
theorem residuePoint_isTerminalRepresentative (x : X) :
    IsTerminalRepresentative (residuePoint x) := by
  intro p hp
  refine ⟨?_, ⟨fun f g ↦ ?_⟩⟩
  · exact ⟨p.factorToResiduePoint ≫
      eqToHom (congrArg residuePoint (hp.trans (image_residuePoint x)))⟩
  · apply hom_ext
    apply (cancel_mono (X.fromSpecResidueField x)).1
    exact (schemeHom_fac _).trans (schemeHom_fac _).symm

/-- Every terminal representative is a smallest representative. -/
@[stacks 01J9 "terminal representative is smallest"]
theorem IsTerminalRepresentative.isSmallest {q : FieldValuedPoint X}
    (hq : IsTerminalRepresentative q) : IsSmallest q := by
  intro p hp
  obtain ⟨e⟩ := hp
  exact (hq p ((image_eq_of_hom e.left).symm.trans (image_eq_of_hom e.right))).1

/-- Two field-valued points are equivalent exactly when they have the same
image in `X`. -/
@[stacks 01J9 "classification of equivalent field-valued points"]
theorem equivalent_iff_image_eq (p q : FieldValuedPoint X) :
    Equivalent p q ↔ p.image = q.image := by
  constructor
  · rintro ⟨e⟩
    exact (image_eq_of_hom e.left).symm.trans (image_eq_of_hom e.right)
  · intro h
    exact nonempty_commonExtension_of_homs p.factorToResiduePoint
      (q.factorToResiduePoint ≫ eqToHom (congrArg residuePoint h.symm))

/-- Equivalence after postcomposition is equality of the postcomposed images. -/
@[simp, stacks 01J9 "postcomposed field-valued point equivalence criterion"]
theorem equivalent_map_iff {Y : Scheme.{u}} (g : X ⟶ Y)
    (p q : FieldValuedPoint X) :
    Equivalent (p.map g) (q.map g) ↔ g p.image = g q.image := by
  rw [equivalent_iff_image_eq, image_map, image_map]

/-- The kernel-of-image presentation of equivalence classes of field-valued points. Keeping the
classification invariant as the setoid relation makes the quotient representation independent of
the particular common-extension witness used to define `Equivalent`. -/
@[stacks 01J9 "field-valued point image setoid"]
def equivalentSetoid (X : Scheme.{u}) : Setoid (FieldValuedPoint X) :=
  Setoid.ker (image : FieldValuedPoint X → X)

/-- A field-valued point is a smallest representative exactly when every point with the same
image admits a factorization to it. -/
@[stacks 01J9 "smallest-representative factorization criterion"]
theorem isSmallest_iff (q : FieldValuedPoint X) :
    IsSmallest q ↔
      ∀ p : FieldValuedPoint X, p.image = q.image →
        Nonempty (p.Factorization q) := by
  constructor
  · intro h p hp
    exact h p ((equivalent_iff_image_eq p q).2 hp)
  · intro h p hp
    exact h p ((equivalent_iff_image_eq p q).1 hp)

/-- A smallest field-valued representative is terminal in its fixed-image
category; factorization existence therefore already forces uniqueness. -/
@[stacks 01J9 "smallest representative is terminal"]
theorem IsSmallest.isTerminalRepresentative {q : FieldValuedPoint X}
    (hq : IsSmallest q) : IsTerminalRepresentative q := by
  obtain ⟨a⟩ := hq (residuePoint q.image)
    (Dominates.equivalent ⟨q.factorToResiduePoint⟩).symm
  have hab : a ≫ q.factorToResiduePoint = 𝟙 (residuePoint q.image) := by
    apply hom_ext
    apply (cancel_mono (X.fromSpecResidueField q.image)).1
    exact (schemeHom_fac _).trans (schemeHom_fac _).symm
  have hba : q.factorToResiduePoint ≫ a = 𝟙 q := by
    apply hom_ext
    apply Spec.homEquiv.injective
    change fieldHom (q.factorToResiduePoint ≫ a) = fieldHom (𝟙 q)
    rw [fieldHom.comp, fieldHom.id]
    letI : Mono (fieldHom a) :=
      ConcreteCategory.mono_of_injective _ (RingHom.injective (fieldHom a).hom)
    apply (cancel_mono (fieldHom a)).1
    have h := congrArg fieldHom hab
    rw [fieldHom.comp, fieldHom.id] at h
    simp only [Category.assoc, h, Category.comp_id, Category.id_comp]
  intro p hp
  refine ⟨(isSmallest_iff q).1 hq p hp, ⟨fun f g ↦ ?_⟩⟩
  have hfg : f ≫ q.factorToResiduePoint = g ≫ q.factorToResiduePoint := by
    apply hom_ext
    apply (cancel_mono (X.fromSpecResidueField q.image)).1
    exact (schemeHom_fac _).trans (schemeHom_fac _).symm
  calc
    f = (f ≫ q.factorToResiduePoint) ≫ a := by simp [Category.assoc, hba]
    _ = (g ≫ q.factorToResiduePoint) ≫ a := congrArg (fun t ↦ t ≫ a) hfg
    _ = g := by simp [Category.assoc, hba]

/-- Being smallest in the domination relation is equivalent to being terminal
among field-valued points with the same image. -/
@[stacks 01J9 "smallest representatives as terminal objects"]
theorem isSmallest_iff_isTerminalRepresentative (q : FieldValuedPoint X) :
    IsSmallest q ↔ IsTerminalRepresentative q := by
  exact ⟨IsSmallest.isTerminalRepresentative, IsTerminalRepresentative.isSmallest⟩

/-- Reusable companion: equivalent smallest field-valued representatives are uniquely isomorphic
over `X`. -/
@[stacks 01J9 "uniqueness of smallest field-valued representatives"]
theorem iso_unique_of_isSmallest {p q : FieldValuedPoint X}
    (hp : IsSmallest p) (hq : IsSmallest q) (hpq : Equivalent p q) :
    Nonempty (p ≅ q) ∧ Subsingleton (p ≅ q) := by
  have hp' := hp.isTerminalRepresentative
  have hq' := hq.isTerminalRepresentative
  have h := (equivalent_iff_image_eq p q).1 hpq
  obtain ⟨f⟩ := (hp' q h.symm).1
  obtain ⟨g⟩ := (hq' p h).1
  refine ⟨⟨⟨g, f, (hp' p rfl).2.elim _ _, (hq' q rfl).2.elim _ _⟩⟩, ?_⟩
  exact ⟨fun e e' ↦ Iso.ext ((hq' p h).2.elim _ _)⟩

/-- Equivalent field-valued points have the same image. -/
@[stacks 01J9 "equivalent field-valued points have equal image"]
theorem image_eq_of_equivalent {p q : FieldValuedPoint X}
    (h : Equivalent p q) : p.image = q.image := by
  obtain ⟨e⟩ := h
  exact (image_eq_of_hom e.left).symm.trans (image_eq_of_hom e.right)

/-- The kernel setoid records exactly the textbook common-extension
equivalence relation. -/
@[stacks 01J9 "field-valued point setoid specification"]
theorem equivalentSetoid_rel_iff (p q : FieldValuedPoint X) :
    equivalentSetoid X p q ↔ Equivalent p q := by
  exact (equivalent_iff_image_eq p q).symm

/-- The kernel-setoid relation is equality of the image points. -/
@[simp, stacks 01J9 "field-valued point image-setoid criterion"]
theorem equivalentSetoid_rel_iff_image_eq (p q : FieldValuedPoint X) :
    equivalentSetoid X p q ↔ p.image = q.image := Iff.rfl

/-- Equivalence classes of field-valued points of `X`, represented canonically
as the quotient by equality of images. -/
@[stacks 01J9 "field-valued point classes"]
abbrev Classes (X : Scheme.{u}) :=
  Quotient (equivalentSetoid X)

/-- Send an equivalence class of field-valued points to its image in `X`. -/
@[stacks 01J9 "field-valued point class projection"]
def classToPoint (X : Scheme.{u}) : Classes X → X :=
  Setoid.kerLift (fun p : FieldValuedPoint X ↦ p.image)

/-- Send a point to the class of its canonical residue-field point. -/
@[stacks 01J9 "point to field-valued point class"]
def pointToClass (x : X) : Classes X :=
  Quotient.mk (equivalentSetoid X) (residuePoint x)

/-- Two representatives define the same field-valued-point class exactly when they admit a
common field-valued extension. -/
@[simp, stacks 01J9 "equality of field-valued point classes"]
theorem classes_mk_eq_mk_iff (p q : FieldValuedPoint X) :
    Quotient.mk (equivalentSetoid X) p = Quotient.mk (equivalentSetoid X) q ↔
      Equivalent p q := by
  exact Quotient.eq.trans (equivalentSetoid_rel_iff p q)

/-- Postcomposition preserves the kernel-setoid relation on field-valued points. -/
@[stacks 01J9 "postcomposition preserves the field-valued point setoid"]
theorem Classes.map_congr {Y : Scheme.{u}} (g : X ⟶ Y)
    {p q : FieldValuedPoint X} (h : equivalentSetoid X p q) :
    Quotient.mk (equivalentSetoid Y) (p.map g) =
      Quotient.mk (equivalentSetoid Y) (q.map g) := by
  apply Quotient.sound
  change (p.map g).image = (q.map g).image
  exact (image_map p g).trans ((congrArg g h).trans (image_map q g).symm)

/-- The map on equivalence classes induced by postcomposition. It is defined through the canonical
image/class presentation, so it does not choose a representative or hide a well-definedness proof
inside the data. -/
@[stacks 01J9 "postcomposition on field-valued point classes"]
def Classes.map {Y : Scheme.{u}} (g : X ⟶ Y) : Classes X → Classes Y :=
  fun q => pointToClass (g (classToPoint X q))

/-- The class map sends a representative to the class of its postcomposition. -/
@[simp, stacks 01J9 "field-valued point class map representative readout"]
theorem Classes.map_mk {Y : Scheme.{u}} (g : X ⟶ Y) (p : FieldValuedPoint X) :
    Classes.map g (Quotient.mk (equivalentSetoid X) p) =
      Quotient.mk (equivalentSetoid Y) (p.map g) := by
  apply Quotient.sound
  change (residuePoint (g p.image)).image = (p.map g).image
  rw [image_residuePoint, image_map]

/-- Postcomposition by an identity scheme morphism leaves a class unchanged. -/
@[simp, stacks 01J9 "field-valued point class map identity"]
theorem Classes.map_id (q : Classes X) :
    Classes.map (𝟙 X) q = q := by
  induction q using Quotient.inductionOn with
  | h p =>
    rw [Classes.map_mk, FieldValuedPoint.map_id]

/-- The induced map on classes is associative under postcomposition. -/
@[simp, stacks 01J9 "field-valued point class map composition"]
theorem Classes.map_comp {Y Z : Scheme.{u}} (q : Classes X)
    (g : X ⟶ Y) (h : Y ⟶ Z) :
    Classes.map (g ≫ h) q = Classes.map h (Classes.map g q) := by
  induction q using Quotient.inductionOn with
  | h p =>
    rw [Classes.map_mk, Classes.map_mk, Classes.map_mk, FieldValuedPoint.map_comp]

/-- The class projection commutes with postcomposition by a scheme morphism. -/
@[simp, stacks 01J9 "field-valued class projection naturality"]
theorem classToPoint_map {Y : Scheme.{u}} (g : X ⟶ Y) (q : Classes X) :
    classToPoint Y (Classes.map g q) = g (classToPoint X q) := by
  exact image_residuePoint _

/-- The class of a residue-field point is compatible with postcomposition. -/
@[simp, stacks 01J9 "residue-field class map naturality"]
theorem pointToClass_map {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    Classes.map g (pointToClass x) = pointToClass (g x) := by
  change pointToClass (g (residuePoint x).image) = _
  rw [image_residuePoint]

/-- Passing from a point to its residue-field class and back is the identity. -/
@[simp, stacks 01J9 "field-valued class projection left inverse"]
theorem classToPoint_pointToClass (x : X) :
    classToPoint X (pointToClass x) = x := by
  exact image_residuePoint x

/-- Every class is represented by the residue-field point of its image. -/
@[simp, stacks 01J9 "field-valued class projection right inverse"]
theorem pointToClass_classToPoint (q : Classes X) :
    pointToClass (classToPoint X q) = q := by
  induction q using Quotient.inductionOn with
  | h p =>
    apply Quotient.sound
    exact image_residuePoint p.image

/-- Reusable variable-field classification: points of `X` are canonically equivalent to
equivalence classes of field-valued points of `X`. -/
@[stacks 01J9 "points as classes of field-valued points"]
def classesEquiv (X : Scheme.{u}) : Classes X ≃ X :=
  Setoid.quotientKerEquivOfRightInverse
    (f := fun p : FieldValuedPoint X ↦ p.image) residuePoint
    (fun x => Scheme.fromSpecResidueField_apply x
      (IsLocalRing.closedPoint (X.residueField x)))

/-- The forward map of `classesEquiv` sends a class to the common image of its
representatives. -/
@[simp, stacks 01J9 "field-valued point class equivalence forward map"]
theorem classesEquiv_apply (q : Classes X) :
    classesEquiv X q = classToPoint X q := rfl

/-- The inverse map of `classesEquiv` sends a point to the class of its residue-field
representative. -/
@[simp, stacks 01J9 "field-valued point class equivalence inverse map"]
theorem classesEquiv_symm_apply (x : X) :
    (classesEquiv X).symm x = pointToClass x := rfl

/-- The canonical class equivalence is natural under postcomposition. -/
@[simp, stacks 01J9 "field-valued class equivalence naturality"]
theorem classesEquiv_naturality {Y : Scheme.{u}} (g : X ⟶ Y) (q : Classes X) :
    classesEquiv Y (Classes.map g q) = g (classesEquiv X q) := by
  exact classToPoint_map g q

end FieldValuedPoint

end AlgebraicGeometry.Scheme
