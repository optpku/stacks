module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Left
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the pointwise left-derived value functor

This file assembles the pointwise component construction into natural transformations and
natural isomorphisms under global pointwise definedness.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LeftDerived.Value

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- A natural transformation induces one between the pointwise left-derived value functors. -/
@[stacks 05SA "pointwise left-derived action on natural transformations"]
noncomputable def mapNatTrans (S : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) [F.HasPointwiseLeftDerivedFunctor S]
    [G.HasPointwiseLeftDerivedFunctor S] : functor F S ⟶ functor G S where
  app X := mapNatTrans.component S τ X
  naturality := fun {_ _} f ↦ mapNatTrans.component.naturality S τ f

/-- Evaluation of the induced transformation is the canonical map of pointwise values. -/
@[simp, stacks 05SA "pointwise left-derived transformation component"]
theorem mapNatTrans.app (S : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (mapNatTrans S τ).app X = mapNatTrans.component S τ X := rfl

/-- Naturality of the induced transformation, exposed without unfolding its structure. -/
@[reassoc, stacks 05SA "pointwise left-derived transformation naturality"]
theorem mapNatTrans.naturality (S : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) [F.HasPointwiseLeftDerivedFunctor S]
    [G.HasPointwiseLeftDerivedFunctor S] {X Y : C} (f : X ⟶ Y) :
    (functor F S).map f ≫ (mapNatTrans S τ).app Y =
      (mapNatTrans S τ).app X ≫ (functor G S).map f := by
  exact (mapNatTrans S τ).naturality f

/-- Pointwise left-derived values preserve identity natural transformations. -/
@[simp, stacks 05SA "pointwise left-derived transformation identity"]
theorem mapNatTrans.id (S : MorphismProperty C) (F : C ⥤ D)
    [F.HasPointwiseLeftDerivedFunctor S] :
    mapNatTrans S (𝟙 F) = 𝟙 (functor F S) := by
  ext X
  change mapNatTrans.component S (𝟙 F) X = 𝟙 (obj F S X)
  exact mapNatTrans.component.id S F X

/-- Pointwise left-derived values preserve vertical composition of natural transformations. -/
@[simp, stacks 05SA "pointwise left-derived transformation composition"]
theorem mapNatTrans.comp (S : MorphismProperty C) {F G H : C ⥤ D}
    (τ : F ⟶ G) (σ : G ⟶ H) [F.HasPointwiseLeftDerivedFunctor S]
    [G.HasPointwiseLeftDerivedFunctor S] [H.HasPointwiseLeftDerivedFunctor S] :
    mapNatTrans S (τ ≫ σ) = mapNatTrans S τ ≫ mapNatTrans S σ := by
  ext X
  change mapNatTrans.component S (τ ≫ σ) X =
    mapNatTrans.component S τ X ≫ mapNatTrans.component S σ X
  exact mapNatTrans.component.comp S τ σ X

/-- A natural isomorphism induces one between the pointwise left-derived value functors. -/
@[stacks 05SA "pointwise left-derived action on natural isomorphisms"]
noncomputable def mapNatIso (S : MorphismProperty C) {F G : C ⥤ D}
    (e : F ≅ G) [F.HasPointwiseLeftDerivedFunctor S]
    [G.HasPointwiseLeftDerivedFunctor S] : functor F S ≅ functor G S :=
  NatIso.ofComponents (fun X ↦ mapNatIso.component S e X)
    (fun {_ _} f ↦ mapNatIso.component.naturality S e f)

/-- The forward transformation of `mapNatIso S e` is induced by `e.hom`. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism forward map"]
theorem mapNatIso.hom (S : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] :
    (mapNatIso S e).hom = mapNatTrans S e.hom := by
  ext X
  rfl

/-- The inverse transformation of `mapNatIso S e` is induced by `e.inv`. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism inverse map"]
theorem mapNatIso.inv (S : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] :
    (mapNatIso S e).inv = mapNatTrans S e.inv := by
  ext X
  rfl

/-- The forward component of the global isomorphism is the canonical pointwise isomorphism. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism forward component"]
theorem mapNatIso.hom_app (S : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (mapNatIso S e).hom.app X = (mapNatIso.component S e X).hom := rfl

/-- The inverse component of the global isomorphism is the inverse pointwise isomorphism. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism inverse component"]
theorem mapNatIso.inv_app (S : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (mapNatIso S e).inv.app X = (mapNatIso.component S e X).inv := rfl

/-- The pointwise left-derived action sends a reflexivity isomorphism to reflexivity. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism identity"]
theorem mapNatIso.refl (S : MorphismProperty C) (F : C ⥤ D)
    [F.HasPointwiseLeftDerivedFunctor S] :
    mapNatIso S (Iso.refl F) = Iso.refl (functor F S) := by
  apply Iso.ext
  simpa only [mapNatIso.hom, mapNatTrans.id, Iso.refl_hom]

/-- The pointwise left-derived action commutes with symmetry of natural isomorphisms. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism symmetry"]
theorem mapNatIso.symm (S : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G)
    [F.HasPointwiseLeftDerivedFunctor S] [G.HasPointwiseLeftDerivedFunctor S] :
    mapNatIso S e.symm = (mapNatIso S e).symm := by
  apply Iso.ext
  simp only [mapNatIso.hom, mapNatIso.inv, Iso.symm_hom]

/-- The pointwise left-derived action preserves transitivity of natural isomorphisms. -/
@[simp, stacks 05SA "pointwise left-derived natural isomorphism transitivity"]
theorem mapNatIso.trans (S : MorphismProperty C) {F G H : C ⥤ D}
    (e : F ≅ G) (e' : G ≅ H) [F.HasPointwiseLeftDerivedFunctor S]
    [G.HasPointwiseLeftDerivedFunctor S] [H.HasPointwiseLeftDerivedFunctor S] :
    mapNatIso S (e.trans e') = (mapNatIso S e).trans (mapNatIso S e') := by
  apply Iso.ext
  simpa only [mapNatIso.hom, mapNatTrans.comp, Iso.trans_hom]



end CategoryTheory.Functor.LeftDerived.Value
