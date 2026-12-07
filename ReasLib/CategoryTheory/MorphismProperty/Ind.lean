module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

@[expose] public section

/-!
# Transport for filtered morphism presentations

This leaf contains only size and colimit transport.  In particular, it does
not make a fully faithful functor preserve a colimit: preservation and
reflection are exposed as the corresponding typeclass hypotheses.  The one
automatic fact used below is that a fully faithful functor reflects colimits,
which is a different (and valid) statement.
-/

open CategoryTheory Limits

universe u v w w' v' u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}

noncomputable def isColimit_mapCocone_of_preserves {J : Type w} [Category.{w'} J]
    {E : Type u'} [Category.{v'} E] {D : J ⥤ C} (c : Cocone D) (hc : IsColimit c)
    (G : C ⥤ E) [PreservesColimit D G] : IsColimit (G.mapCocone c) :=
  isColimitOfPreserves G hc

noncomputable def isColimit_of_mapCocone_of_reflects {J : Type w} [Category.{w'} J]
    {E : Type u'} [Category.{v'} E] {D : J ⥤ C} (c : Cocone D) (G : C ⥤ E)
    [ReflectsColimit D G] (hc : IsColimit (G.mapCocone c)) : IsColimit c :=
  isColimitOfReflects G hc

/-- Lift only the indexing universe of an `ind` presentation.  The diagram,
its cocone, and the morphism property are unchanged up to the canonical
category equivalence `J ≌ AsSmall J`.

The result requires no colimit preservation assumption on an arbitrary
functor: transport is along an equivalence, whose preservation is supplied by
the categorical equivalence instance.  This theorem is intentionally
one-way; it does not claim that an arbitrary large index can be shrunk.
-/
theorem ind_ulift_index {X Y : C} (f : X ⟶ Y) (h : ind.{w} P f) :
    ind.{max w w'} P f := by
  obtain ⟨J, _, _, D, t, s, hs, hst⟩ := h
  let e : J ≌ AsSmall.{w', w, w} J := AsSmall.equiv
  let D' : AsSmall.{w', w, w} J ⥤ C := e.inverse ⋙ D
  let t' : (Functor.const (AsSmall.{w', w, w} J)).obj X ⟶ D' :=
    Functor.whiskerLeft e.inverse t
  let s' : D' ⟶ (Functor.const (AsSmall.{w', w, w} J)).obj Y :=
    Functor.whiskerLeft e.inverse s
  refine ⟨AsSmall.{w', w, w} J, inferInstance, inferInstance, D', t', s', ?_, ?_⟩
  · exact hs.whiskerEquivalence e.symm
  · intro j
    exact hst (ULift.down j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport a filtered presentation through a functor that preserves
filtered colimits of its actual index size. -/
theorem ind_map_of_preserves {E : Type u'} [Category.{v'} E]
    (Q : MorphismProperty E) (G : C ⥤ E)
    [PreservesFilteredColimitsOfSize.{w, w} G]
    (hPQ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → Q (G.map f))
    {X Y : C} (f : X ⟶ Y) (hf : ind.{w} P f) :
    ind.{w} Q (G.map f) := by
  obtain ⟨J, _, _, D, t, s, hs, hst⟩ := hf
  let t' : (Functor.const J).obj (G.obj X) ⟶ D ⋙ G :=
    { app j := G.map (t.app j)
      naturality i j a := by
        change 𝟙 _ ≫ G.map (t.app j) = G.map (t.app i) ≫ G.map (D.map a)
        rw [Category.id_comp, ← G.map_comp]
        exact congrArg G.map (by
          have h := t.naturality a
          change 𝟙 X ≫ t.app j = t.app i ≫ D.map a at h
          simpa only [Category.id_comp] using h) }
  let s' : D ⋙ G ⟶ (Functor.const J).obj (G.obj Y) :=
    { app j := G.map (s.app j)
      naturality i j a := by
        change G.map (D.map a) ≫ G.map (s.app j) = G.map (s.app i) ≫ 𝟙 _
        rw [Category.comp_id, ← G.map_comp]
        exact congrArg G.map ((s.naturality a).trans (Category.comp_id (s.app i))) }
  refine ⟨J, inferInstance, inferInstance, D ⋙ G, t', s',
    isColimitOfPreserves G hs, fun j ↦ ⟨hPQ _ (hst j).1, ?_⟩⟩
  exact (G.map_comp _ _).symm.trans (congrArg G.map (hst j).2)

end CategoryTheory.MorphismProperty

namespace CommRingCat.IndEtaleColimit

/-- The canonical universe embedding of rings used to form a colimit whose
index need not fit the original carrier universe. -/
def liftFunctor : CommRingCat.{u} ⥤ CommRingCat.{max u v} where
  obj A := .of (ULift.{v} A)
  map f := CommRingCat.ofHom f.hom.ulift

/-- Universe lifting retains all ring homomorphisms. -/
def fullyFaithfulLiftFunctor : (liftFunctor.{u, v}).FullyFaithful where
  preimage f := CommRingCat.ofHom
    (ULift.ringEquiv.toRingHom.comp
      (f.hom.comp ULift.ringEquiv.symm.toRingHom))

@[simp]
theorem liftFunctor_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S)
    (r : ULift.{v} R) :
    ((liftFunctor.{u, v}).map f).hom r = ULift.up (f.hom r.down) := rfl

@[simp]
theorem liftFunctor_mapCocone_ι_apply {J : Type w} [Category.{w'} J]
    {D : J ⥤ CommRingCat.{u}} (c : Cocone D) (j : J) (r : ULift.{v} (D.obj j)) :
    (((liftFunctor.{u, v}).mapCocone c).ι.app j).hom r =
      ULift.up ((c.ι.app j).hom r.down) := rfl

/-- Lift the specified cocone with its colimit witness, under an explicit
preservation hypothesis for this diagram. -/
noncomputable def liftCoconeIsColimit {J : Type w} [Category.{w'} J]
    {D : J ⥤ CommRingCat.{u}} (c : Cocone D) (hc : IsColimit c)
    [PreservesColimit D (liftFunctor.{u, v})] :
    IsColimit ((liftFunctor.{u, v}).mapCocone c) :=
  isColimitOfPreserves _ hc

/-- The descent map of the specified lifted colimit is the lift of the
original descent map, including its pointwise ring-map formula. -/
@[simp]
theorem liftCoconeIsColimit_desc_apply {J : Type w} [Category.{w'} J]
    {D : J ⥤ CommRingCat.{u}} (c d : Cocone D) (hc : IsColimit c)
    [PreservesColimit D (liftFunctor.{u, v})] (r : ULift.{v} c.pt) :
    ((liftCoconeIsColimit c hc).desc ((liftFunctor.{u, v}).mapCocone d)).hom r =
      ULift.up ((hc.desc d).hom r.down) := by
  have h := preserves_desc_mapCocone (liftFunctor.{u, v}) D c d hc
  exact congrArg (fun q ↦ q.hom r) h

/-- Descend the specified lifted cocone. Full faithfulness is used only for
reflection of colimits. -/
noncomputable def ofLiftCoconeIsColimit {J : Type w} [Category.{w'} J]
    {D : J ⥤ CommRingCat.{u}} (c : Cocone D)
    (hc : IsColimit ((liftFunctor.{u, v}).mapCocone c)) : IsColimit c := by
  letI := (fullyFaithfulLiftFunctor.{u, v}).full
  letI := (fullyFaithfulLiftFunctor.{u, v}).faithful
  exact isColimitOfReflects _ hc

end CommRingCat.IndEtaleColimit
