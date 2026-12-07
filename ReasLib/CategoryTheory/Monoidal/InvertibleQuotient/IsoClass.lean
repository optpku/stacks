module

public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.Conormal
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Isomorphism classes of invertible quotients

This file identifies invertible quotients when their targets are compatibly
isomorphic. It also provides the uniquely determined target isomorphism
between two representatives of one class.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u v' u' v'' u''

namespace CategoryTheory.InvertibleQuotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two invertible quotients are related when an isomorphism of their targets
commutes with their quotient morphisms. -/
def Rel {E : C} (q q' : InvertibleQuotient E) : Prop :=
  ∃ e : q.object ≅ q'.object, q.hom ≫ e.hom = q'.hom

/-- Compatible target isomorphism is an equivalence relation on invertible quotients. -/
theorem rel_isEquivalence (E : C) : _root_.Equivalence (@Rel C _ _ E) := by
  constructor
  · intro q
    exact ⟨Iso.refl _, Category.comp_id _⟩
  · intro q q' h
    rcases h with ⟨e, he⟩
    refine ⟨e.symm, ?_⟩
    change q'.hom ≫ e.inv = q.hom
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro q q' q'' h h'
    rcases h with ⟨e, he⟩
    rcases h' with ⟨e', he'⟩
    refine ⟨e ≪≫ e', ?_⟩
    change q.hom ≫ (e.hom ≫ e'.hom) = q''.hom
    rw [← Category.assoc, he, he']

/-- The setoid of invertible quotients modulo compatible target isomorphism. -/
def setoid (E : C) : Setoid (InvertibleQuotient E) :=
  ⟨Rel, rel_isEquivalence E⟩

/-- An isomorphism class of epimorphic quotients onto invertible objects. -/
def IsoClass (E : C) : Type (max u v) := Quotient (setoid E)

namespace IsoClass

/-- The isomorphism class represented by an invertible quotient. -/
def mk {E : C} (q : InvertibleQuotient E) : IsoClass E :=
  Quotient.mk (setoid E) q

end IsoClass

/-- Two representatives determine the same quotient class exactly when their targets are
compatibly isomorphic. -/
theorem isoClass_eq_iff {E : C} (q q' : InvertibleQuotient E) :
    IsoClass.mk q = IsoClass.mk q' ↔ Rel q q' :=
  ⟨Quotient.exact, fun h ↦ @Quotient.sound _ (setoid E) q q' h⟩


section Map

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.PreservesEpimorphisms]
  (hF : ∀ L, MonoidalCategory.isInvertibleObject L →
    MonoidalCategory.isInvertibleObject (F.obj L))

/-- Apply a functor preserving epimorphisms and invertible objects to a quotient.
The target and morphism are the actual images under the functor. -/
def map {E : C} (q : InvertibleQuotient E) : InvertibleQuotient (F.obj E) where
  object := F.obj q.object
  isInvertible := hF q.object q.isInvertible
  hom := F.map q.hom
  hom_epi := by
    letI := q.hom_epi
    infer_instance

@[simp]
theorem map_object {E : C} (q : InvertibleQuotient E) :
    (map F hF q).object = F.obj q.object := rfl

@[simp]
theorem map_hom {E : C} (q : InvertibleQuotient E) :
    (map F hF q).hom = F.map q.hom := rfl

/-- Functoriality of composition preserves compatible target isomorphisms. -/
theorem map_rel {E : C} {q q' : InvertibleQuotient E} (h : Rel q q') :
    Rel (map F hF q) (map F hF q') := by
  rcases h with ⟨e, he⟩
  refine ⟨F.mapIso e, ?_⟩
  change F.map q.hom ≫ F.map e.hom = F.map q'.hom
  rw [← F.map_comp, he]

/-- The induced map on compatible-isomorphism classes of invertible quotients. -/
def mapClass {E : C} : IsoClass E → IsoClass (F.obj E) :=
  Quotient.map (map F hF) (fun _ _ ↦ map_rel F hF)

@[simp]
theorem mapClass_mk {E : C} (q : InvertibleQuotient E) :
    mapClass F hF (IsoClass.mk q) = IsoClass.mk (map F hF q) := rfl

/-- Strong monoidal functors preserving epimorphisms satisfy the hypotheses of `map`. -/
def mapMonoidal [F.Monoidal] {E : C} (q : InvertibleQuotient E) :
    InvertibleQuotient (F.obj E) :=
  map F (fun L hL ↦ @MonoidalCategory.isInvertibleObject.map _ _ _ _ _ _ F _ L hL) q

end Map

/-- Mapping by the identity functor leaves the quotient unchanged. -/
@[simp]
theorem map_id {E : C} (q : InvertibleQuotient E) :
    map (𝟭 C) (fun _ h ↦ h) q = q := by
  cases q
  rfl

/-- Mapping classes by the identity functor is the identity. -/
@[simp]
theorem mapClass_id {E : C} (q : IsoClass E) :
    mapClass (𝟭 C) (fun _ h ↦ h) q = q := by
  refine Quotient.inductionOn q ?_
  intro q
  exact congrArg IsoClass.mk (map_id q)

section Composition

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {B : Type u''} [Category.{v''} B] [MonoidalCategory B]
  (F : C ⥤ D) (G : D ⥤ B) [F.PreservesEpimorphisms] [G.PreservesEpimorphisms]
  (hF : ∀ L, MonoidalCategory.isInvertibleObject L →
    MonoidalCategory.isInvertibleObject (F.obj L))
  (hG : ∀ L, MonoidalCategory.isInvertibleObject L →
    MonoidalCategory.isInvertibleObject (G.obj L))

/-- Successive functor images are the image by the composite functor. -/
theorem map_comp {E : C} (q : InvertibleQuotient E) :
    map G hG (map F hF q) = map (F ⋙ G) (fun L h ↦ hG _ (hF L h)) q := rfl

/-- The quotient-class map respects composition of functors. -/
theorem mapClass_comp {E : C} (q : IsoClass E) :
    mapClass G hG (mapClass F hF q) =
      mapClass (F ⋙ G) (fun L h ↦ hG _ (hF L h)) q := by
  refine Quotient.inductionOn q ?_
  intro q
  rfl

end Composition

/-- The target isomorphism canonically forced by equality of two quotient classes. -/
noncomputable def targetIsoOfMkEq {E : C} {q q' : InvertibleQuotient E}
    (h : IsoClass.mk q = IsoClass.mk q') : q.object ≅ q'.object :=
  Classical.choose (Quotient.exact h)

/-- The target isomorphism attached to equality of quotient classes commutes with the
quotient morphisms. -/
theorem targetIsoOfMkEq_spec {E : C} {q q' : InvertibleQuotient E}
    (h : IsoClass.mk q = IsoClass.mk q') :
    q.hom ≫ (targetIsoOfMkEq h).hom = q'.hom :=
  Classical.choose_spec (Quotient.exact h)

/-- A compatible target isomorphism between representatives of one quotient class is unique. -/
theorem targetIsoOfMkEq_unique {E : C} {q q' : InvertibleQuotient E}
    (h : IsoClass.mk q = IsoClass.mk q') (e : q.object ≅ q'.object)
    (he : q.hom ≫ e.hom = q'.hom) :
    e = targetIsoOfMkEq h := by
  letI : Epi q.hom := q.hom_epi
  apply Iso.ext
  exact (cancel_epi q.hom).1 (he.trans (targetIsoOfMkEq_spec h).symm)

/-- The canonical target isomorphism attached to reflexive equality is the identity. -/
theorem targetIsoOfMkEq_refl {E : C} (q : InvertibleQuotient E) :
    targetIsoOfMkEq (q := q) (q' := q) rfl = Iso.refl q.object :=
  (targetIsoOfMkEq_unique (q := q) (q' := q) rfl (Iso.refl _) (Category.comp_id _)).symm

/-- Source transport preserves compatible target isomorphism. -/
theorem precomposeIso_rel {E E' : C} (e : E ≅ E')
    {q q' : InvertibleQuotient E'} (h : Rel q q') :
    Rel (precomposeIso e q) (precomposeIso e q') := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change (e.hom ≫ q.hom) ≫ i.hom = e.hom ≫ q'.hom
  rw [Category.assoc, hi]

/-- Source transport induces a map on isomorphism classes of invertible quotients. -/
def precomposeIsoClass {E E' : C} (e : E ≅ E') : IsoClass E' → IsoClass E :=
  Quotient.map (precomposeIso e) (fun _ _ ↦ precomposeIso_rel e)

/-- Transporting quotient classes along an isomorphism and its inverse is the identity. -/
theorem precomposeIsoClass_symm_apply {E E' : C} (e : E ≅ E')
    (q : IsoClass E') :
    precomposeIsoClass e.symm (precomposeIsoClass e q) = q := by
  refine Quotient.inductionOn q ?_
  intro q
  exact congrArg IsoClass.mk (precomposeIso_symm_apply e q)

/-- Isomorphic source objects have equivalent types of invertible-quotient classes. -/
def isoClassEquivOfIso {E E' : C} (e : E ≅ E') : IsoClass E ≃ IsoClass E' where
  toFun := precomposeIsoClass e.symm
  invFun := precomposeIsoClass e
  left_inv := precomposeIsoClass_symm_apply e.symm
  right_inv := precomposeIsoClass_symm_apply e


/-- A natural isomorphism of functors gives the canonical source comparison on classes. -/
theorem mapClass_natIso {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F G : C ⥤ D) [F.PreservesEpimorphisms] [G.PreservesEpimorphisms]
    (hF : ∀ L, MonoidalCategory.isInvertibleObject L →
      MonoidalCategory.isInvertibleObject (F.obj L))
    (hG : ∀ L, MonoidalCategory.isInvertibleObject L →
      MonoidalCategory.isInvertibleObject (G.obj L))
    (e : F ≅ G) {E : C} (q : IsoClass E) :
    mapClass F hF q = precomposeIsoClass (e.app E) (mapClass G hG q) := by
  refine Quotient.inductionOn q ?_
  intro q
  apply Quotient.sound
  exact ⟨e.app q.object, e.hom.naturality q.hom⟩

end CategoryTheory.InvertibleQuotient
