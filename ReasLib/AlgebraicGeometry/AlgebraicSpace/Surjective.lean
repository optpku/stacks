module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Surjective morphisms of algebraic spaces

A morphism of algebraic spaces is surjective when the induced map of associated
point spaces is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is surjective if the induced map of associated
point spaces is surjective. -/
@[mk_iff]
class Surjective {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The induced map on points is surjective. -/
  map_surjective : Function.Surjective (Points.map f)

namespace Surjective

/-- The identity morphism of an algebraic space is surjective. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Surjective (𝟙 X) :=
  ⟨fun x => ⟨x, Points.map_id x⟩⟩

/-- An isomorphism of algebraic spaces is surjective. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    Surjective f := by
  constructor
  intro y
  refine ⟨Points.map (inv f) y, ?_⟩
  rw [← Points.map_comp, IsIso.inv_hom_id, Points.map_id]

/-- A surjective morphism of algebraic spaces induces a surjective map of associated
point spaces. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Surjective f] :
    Function.Surjective (Points.map f) := Surjective.map_surjective

/-- A morphism of algebraic spaces is surjective as soon as the induced map of
associated point spaces is surjective. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : Function.Surjective (Points.map f)) : Surjective f := ⟨hf⟩

end Surjective

/-- Surjectivity of morphisms of algebraic spaces is stable under composition. -/
instance surjective_isStableUnderComposition {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderComposition
      (@Surjective S : MorphismProperty (AlgebraicSpace S)) where
  comp_mem f g hf hg := ⟨fun z => by
    obtain ⟨y, hy⟩ := hg.map_surjective z
    obtain ⟨x, hx⟩ := hf.map_surjective y
    exact ⟨x, by rw [Points.map_comp, hx, hy]⟩⟩

/-- The composition of surjective morphisms of algebraic spaces is surjective. -/
instance surjective_comp {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [Surjective g] :
    Surjective (f ≫ g) :=
  MorphismProperty.comp_mem (@Surjective S) f g inferInstance inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- A representable morphism of algebraic spaces has surjective represented base
changes if and only if its induced map on points is surjective. -/
theorem surjective_presheaf_iff_map_surjective
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (MorphismProperty.over (@AlgebraicGeometry.Surjective :
      MorphismProperty Scheme.{u})).presheaf f ↔
      Function.Surjective (Points.map f) :=
  by
    constructor
    · intro h y
      induction y using Quotient.inductionOn with
      | h q =>
        let V := h.rep.pullback q.hom
        let t : V ⟶ q.overObj := h.rep.snd q.hom
        let a : ofOver V ⟶ X := h.rep.fst q.hom
        haveI : AlgebraicGeometry.Surjective t.left := h.property_snd q.hom
        obtain ⟨v, hv⟩ := t.left.surjective (IsLocalRing.closedPoint q.K)
        refine ⟨Points.map a (ofOver.pointsEquiv V v), ?_⟩
        rw [← Points.map_comp]
        have hw : a ≫ f = ofOverMap t ≫ q.hom := (h.rep.isPullback q.hom).w
        rw [hw, Points.map_comp, ← ofOver.pointsEquiv_naturality, hv]
        rw [ofOver.pointsEquiv_apply, Points.map_mk]
        apply (Points.mk_eq_mk_iff _ _).mpr
        let r : FieldValuedPoint (ofOver q.overObj) := FieldValuedPoint.ofScheme
          (X := q.overObj) (Scheme.FieldValuedPoint.residuePoint
            (X := Spec (.of q.K)) (IsLocalRing.closedPoint q.K))
        refine ⟨⟨r.map q.hom, FieldValuedPoint.Factorization.refl _, ?_⟩⟩
        refine ⟨(Spec (.of q.K)).fromSpecResidueField (IsLocalRing.closedPoint q.K), rfl, ?_⟩
        rfl
    · intro h
      refine ⟨hf, ?_⟩
      intro U V ξ a t sq
      change AlgebraicGeometry.Surjective t.left
      constructor
      intro x
      obtain ⟨z, hz⟩ := h (Points.map (X := ofOver U) (Y := Y) ξ (ofOver.pointsEquiv U x))
      have square : IsPullback (C := AlgebraicSpace S)
          (a : ofOver V ⟶ X) (ofOverMap t) f ξ := by
        let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
          { obj := fun Z ↦ Z.functorOfPoints, map := fun k ↦ k }
        letI : F.Full := ⟨fun k ↦ ⟨k, rfl⟩⟩
        letI : F.Faithful := ⟨fun hk ↦ hk⟩
        exact sq.of_map F sq.w
      obtain ⟨w, _, hw⟩ := Points.exists_of_map_eq (P := ofOver V) (X := X) (Y := ofOver U) (Z := Y)
        square z (ofOver.pointsEquiv U x) hz
      refine ⟨(ofOver.pointsEquiv V).symm w, ?_⟩
      apply (ofOver.pointsEquiv U).injective
      rw [ofOver.pointsEquiv_naturality, Equiv.apply_symm_apply, hw]

/-- A morphism from a scheme to an algebraic space has surjective represented base
changes if and only if its induced map on points is surjective. -/
theorem ofOver_presheaf_surjective_iff {S : Scheme.{u}} {T : Over S} {X : AlgebraicSpace S}
    (f : ofOver T ⟶ X) :
    (MorphismProperty.over (@AlgebraicGeometry.Surjective)).presheaf f ↔
      Function.Surjective (Points.map f) :=
  surjective_presheaf_iff_map_surjective
    (Functor.relativelyRepresentable.of_diag X.representableDiagonal f)

/-- A morphism from a scheme to an algebraic space with surjective represented base
changes induces a surjective map on points. -/
theorem ofOver_presheaf_surjective {S : Scheme.{u}} {T : Over S} {X : AlgebraicSpace S}
    {f : ofOver T ⟶ X} (hf : (MorphismProperty.over (@AlgebraicGeometry.Surjective)).presheaf f) :
    Function.Surjective (Points.map f) :=
  (ofOver_presheaf_surjective_iff f).mp hf

/-- A morphism from a scheme to an algebraic space whose induced map on points is
surjective has surjective represented base changes. -/
theorem ofOver_presheaf_surjective_of_map {S : Scheme.{u}} {T : Over S} {X : AlgebraicSpace S}
    {f : ofOver T ⟶ X} (hf : Function.Surjective (Points.map f)) :
    (MorphismProperty.over (@AlgebraicGeometry.Surjective)).presheaf f :=
  (ofOver_presheaf_surjective_iff f).mpr hf

/-- A representable morphism of algebraic spaces has surjective represented base
changes if and only if it is surjective. -/
theorem surjective_presheaf_iff_surjective
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (MorphismProperty.over (@AlgebraicGeometry.Surjective :
      MorphismProperty Scheme.{u})).presheaf f ↔
      Surjective f :=
  (surjective_presheaf_iff_map_surjective hf).trans (surjective_iff f).symm

/-- A representable morphism of algebraic spaces with surjective represented base
changes is surjective. -/
theorem surjective_of_presheaf
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    (h : (MorphismProperty.over (@AlgebraicGeometry.Surjective :
      MorphismProperty Scheme.{u})).presheaf f) :
    Surjective f :=
  (surjective_presheaf_iff_surjective hf).mp h

/-- A representable surjective morphism of algebraic spaces has surjective
represented base changes. -/
theorem surjective_presheaf_of_surjective
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) (h : Surjective f) :
    (MorphismProperty.over (@AlgebraicGeometry.Surjective :
      MorphismProperty Scheme.{u})).presheaf f :=
  (surjective_presheaf_iff_surjective hf).mpr h

end AlgebraicGeometry.AlgebraicSpace
