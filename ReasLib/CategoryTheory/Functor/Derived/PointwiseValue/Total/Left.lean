module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Left
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Left-Derived Functors and Pointwise Values

This file compares the chosen total left-derived functor with its concrete pointwise limit
values.  It exposes both arbitrary structured-arrow legs and denominator specializations.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison between the total left-derived functor at `S.Q.obj X` and its
pointwise limit presentation at `X`. -/
@[stacks 05SA]
noncomputable def LeftDerived.Value.totalIso
    (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (F.totalLeftDerived S.Q S).obj (S.Q.obj X) ≅ LeftDerived.Value.obj F S X :=
  LeftDerived.Value.modelIso F S (F.totalLeftDerived S.Q S)
    (F.totalLeftDerivedCounit S.Q S) X

/-- At an arbitrary localized object, the total left-derived value is canonically isomorphic
to the pointwise value at the selected source preimage. -/
@[stacks 05SA]
noncomputable def LeftDerived.Value.totalIso.objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (X : S.Localization)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (F.totalLeftDerived S.Q S).obj X ≅ LeftDerived.Value.obj F S (S.Q.objPreimage X) :=
  LeftDerived.Value.modelIso.objPreimage F S (F.totalLeftDerived S.Q S)
    (F.totalLeftDerivedCounit S.Q S) X

namespace LeftDerived.Value.totalIso.objPreimage

/-- The forward map of the arbitrary-object comparison first moves to the selected source
preimage and then applies the pointwise comparison. -/
@[simp, stacks 05SA]
theorem hom
    (F : C ⥤ D) (S : MorphismProperty C) (X : S.Localization)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (LeftDerived.Value.totalIso.objPreimage F S X).hom =
      (F.totalLeftDerived S.Q S).map (S.Q.objObjPreimageIso X).inv ≫
        (LeftDerived.Value.totalIso F S (S.Q.objPreimage X)).hom := rfl

/-- The inverse map of the arbitrary-object comparison first applies the inverse pointwise
comparison and then returns from the selected source preimage. -/
@[simp, stacks 05SA]
theorem inv
    (F : C ⥤ D) (S : MorphismProperty C) (X : S.Localization)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (LeftDerived.Value.totalIso.objPreimage F S X).inv =
      (LeftDerived.Value.totalIso F S (S.Q.objPreimage X)).inv ≫
        (F.totalLeftDerived S.Q S).map (S.Q.objObjPreimageIso X).hom := rfl

end LeftDerived.Value.totalIso.objPreimage

/-- The total left-derived comparison is natural in the object of the source category. -/
@[reassoc (attr := simp), stacks 05SA]
theorem LeftDerived.Value.totalIso.hom_naturality
    (F : C ⥤ D) (S : MorphismProperty C) [F.HasPointwiseLeftDerivedFunctor S]
    {X Y : C} (f : X ⟶ Y) :
    (F.totalLeftDerived S.Q S).map (S.Q.map f) ≫
        (LeftDerived.Value.totalIso F S Y).hom =
      (LeftDerived.Value.totalIso F S X).hom ≫ LeftDerived.Value.map F S f :=
  LeftDerived.Value.modelIso.hom_naturality F S _ _ f

/-- Naturality of the inverse total-to-pointwise left-derived comparison. -/
@[reassoc (attr := simp), stacks 05SA]
theorem LeftDerived.Value.totalIso.inv_naturality
    (F : C ⥤ D) (S : MorphismProperty C) [F.HasPointwiseLeftDerivedFunctor S]
    {X Y : C} (f : X ⟶ Y) :
    LeftDerived.Value.map F S f ≫
        (LeftDerived.Value.totalIso F S Y).inv =
      (LeftDerived.Value.totalIso F S X).inv ≫
        (F.totalLeftDerived S.Q S).map (S.Q.map f) :=
  LeftDerived.Value.modelIso.inv_naturality F S _ _ f

/-- The total left-derived comparison is computed on every leg of the structured-arrow diagram
by the image of the leg followed by the total counit. -/
@[reassoc (attr := simp), stacks 05SA]
theorem LeftDerived.Value.totalIso.π
    (F : C ⥤ D) (S : MorphismProperty C) [F.HasPointwiseLeftDerivedFunctor S]
    (X : C) (U : StructuredArrow (S.Q.obj X) S.Q) :
    (LeftDerived.Value.totalIso F S X).hom ≫
        limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) U =
      (F.totalLeftDerived S.Q S).map U.hom ≫
        (F.totalLeftDerivedCounit S.Q S).app U.right :=
  LeftDerived.Value.modelIso.π F S _ _ X U

/-- The total left-derived comparison identifies the limit projection associated to any
denominator with the corresponding localized leg followed by the total counit. -/
@[reassoc (attr := simp), stacks 05SA]
theorem LeftDerived.Value.totalIso.π_denominator
    (F : C ⥤ D) (S : MorphismProperty C) [F.HasPointwiseLeftDerivedFunctor S]
    {X X' : C} (s : X' ⟶ X) (hs : S s) :
    (LeftDerived.Value.totalIso F S X).hom ≫ LeftDerived.Value.π F S s hs =
      (F.totalLeftDerived S.Q S).map (Localization.isoOfHom S.Q S s hs).inv ≫
        (F.totalLeftDerivedCounit S.Q S).app X' :=
  LeftDerived.Value.modelIso.π_denominator F S _ _ s hs

/-- The pointwise identity-denominator projection becomes the total left-derived counit under
the value comparison. -/
@[reassoc (attr := simp), stacks 05SA]
theorem LeftDerived.Value.totalIso.counit
    (F : C ⥤ D) (S : MorphismProperty C) [S.ContainsIdentities]
    [F.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (LeftDerived.Value.totalIso F S X).hom ≫
        LeftDerived.Value.π F S (𝟙 X) (S.id_mem X) =
      (F.totalLeftDerivedCounit S.Q S).app X :=
  LeftDerived.Value.modelIso.counit F S _ _ X



set_option backward.isDefEq.respectTransparency false in
/-- Shifted denominator projections jointly detect maps into a shifted pointwise value. -/
theorem LeftDerived.Value.shifted_hom_ext_denominator
    [HasShift D ℤ] (F : C ⥤ D) (S : MorphismProperty C)
    [S.HasRightCalculusOfFractions] [F.HasPointwiseLeftDerivedFunctor S]
    (X : C) (n : ℤ) {Z : D} {f g : Z ⟶ (LeftDerived.Value.obj F S X)⟦n⟧}
    (h : ∀ {X' : C} (s : X' ⟶ X) (hs : S s),
      f ≫ (LeftDerived.Value.π F S s hs)⟦n⟧' =
        g ≫ (LeftDerived.Value.π F S s hs)⟦n⟧') : f = g := by
  apply (isLimitOfPreserves (shiftFunctor D n)
    (limit.isLimit (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F))).hom_ext
  intro j
  obtain ⟨z, hz⟩ := Localization.exists_rightFraction S.Q S j.hom
  let t : StructuredArrow.mk (Localization.isoOfHom S.Q S z.s z.hs).inv ⟶ j :=
    StructuredArrow.homMk z.f (by rw [hz]; rfl)
  have hw : LeftDerived.Value.π F S z.s z.hs ≫ F.map z.f =
      limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) j :=
    limit.w (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) t
  change f ≫ (limit.π _ j)⟦n⟧' = g ≫ (limit.π _ j)⟦n⟧'
  rw [← hw, Functor.map_comp, ← Category.assoc, ← Category.assoc, h]

namespace LeftDerived.Value.totalIso

variable {E : Type*} [Category* E]

/-- Transport of the total model along the canonical equivalence of localizations. -/
noncomputable def localizationModel (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S] :
    S.Localization ⥤ D :=
  (Localization.uniq S.Q L S).functor ⋙ F.totalLeftDerived L S

/-- The transported model uses the specified total counit. -/
noncomputable def localizationCounit (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S] :
    S.Q ⋙ localizationModel F S L ⟶ F :=
  (associator _ _ _).inv ≫
    whiskerRight (Localization.compUniqFunctor S.Q L S).hom
      (F.totalLeftDerived L S) ≫ F.totalLeftDerivedCounit L S

instance localizationModel_isLeftDerivedFunctor (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S] :
    (localizationModel F S L).IsLeftDerivedFunctor (localizationCounit F S L) S := by
  apply (isLeftDerivedFunctor_iff_isRightKanExtension _ _ S).mpr
  exact (isRightKanExtension_iff_postcomp₁
    (Localization.uniq S.Q L S).functor
    (Localization.compUniqFunctor S.Q L S) (F.totalLeftDerivedCounit L S)).mp
      (IsLeftDerivedFunctor.isRightKanExtension _ _ S)

/-- Comparison over any localization model, determined by the total counit and the
canonical equivalence of localizations. -/
noncomputable def ofLocalization (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (F.totalLeftDerived L S).obj (L.obj X) ≅ LeftDerived.Value.obj F S X :=
  ((F.totalLeftDerived L S).mapIso
    ((Localization.compUniqFunctor S.Q L S).app X)).symm ≪≫
      LeftDerived.Value.modelIso F S (localizationModel F S L)
        (localizationCounit F S L) X

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the comparison over an arbitrary localization. -/
@[reassoc]
theorem ofLocalization_hom_naturality (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S]
    {X Y : C} (f : X ⟶ Y) :
    (F.totalLeftDerived L S).map (L.map f) ≫ (ofLocalization F S L Y).hom =
      (ofLocalization F S L X).hom ≫ LeftDerived.Value.map F S f := by
  let e := Localization.compUniqFunctor S.Q L S
  change (F.totalLeftDerived L S).map (L.map f) ≫
      ((F.totalLeftDerived L S).map (e.inv.app Y) ≫ _) =
    ((F.totalLeftDerived L S).map (e.inv.app X) ≫ _) ≫ _
  dsimp only [localizationModel]
  rw [← Category.assoc, ← Functor.map_comp, e.inv.naturality, Functor.map_comp, Category.assoc]
  simpa only [localizationModel, comp_map, Category.assoc] using
    congrArg (fun g ↦ (F.totalLeftDerived L S).map (e.inv.app X) ≫ g)
    (LeftDerived.Value.modelIso.hom_naturality F S
      (localizationModel F S L) (localizationCounit F S L) f)

set_option backward.isDefEq.respectTransparency false in
/-- Every structured-arrow projection computes the comparison without choosing a roof. -/
@[reassoc]
theorem ofLocalization_π (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S]
    (X : C) (U : StructuredArrow (S.Q.obj X) S.Q) :
    (ofLocalization F S L X).hom ≫
        limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) U =
      (F.totalLeftDerived L S).map
        ((Localization.compUniqFunctor S.Q L S).inv.app X ≫
          (Localization.uniq S.Q L S).functor.map U.hom ≫
            (Localization.compUniqFunctor S.Q L S).hom.app U.right) ≫
        (F.totalLeftDerivedCounit L S).app U.right := by
  simp only [ofLocalization, Iso.trans_hom, Iso.symm_hom, mapIso_inv,
    Category.assoc, LeftDerived.Value.modelIso.π]
  simp only [localizationModel, localizationCounit, comp_map, NatTrans.comp_app,
    associator_inv_app, whiskerRight_app, Category.id_comp, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Denominator projections over an arbitrary localization are computed by its
specified localized denominator and total counit. -/
@[reassoc]
theorem ofLocalization_π_denominator (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S]
    {X X' : C} (s : X' ⟶ X) (hs : S s) :
    (ofLocalization F S L X).hom ≫ LeftDerived.Value.π F S s hs =
      (F.totalLeftDerived L S).map (Localization.isoOfHom L S s hs).inv ≫
        (F.totalLeftDerivedCounit L S).app X' := by
  change (ofLocalization F S L X).hom ≫
    limit.π _ (StructuredArrow.mk (Localization.isoOfHom S.Q S s hs).inv) = _
  rw [ofLocalization_π]
  congr 2
  let e := Localization.compUniqFunctor S.Q L S
  let G := (Localization.uniq S.Q L S).functor
  change e.inv.app X ≫ G.map (Localization.isoOfHom S.Q S s hs).inv ≫
    e.hom.app X' = (Localization.isoOfHom L S s hs).inv
  apply (cancel_mono (Localization.isoOfHom L S s hs).hom).1
  change _ ≫ L.map s = _
  rw [Category.assoc, Category.assoc, ← e.hom.naturality s]
  change e.inv.app X ≫ G.map (Localization.isoOfHom S.Q S s hs).inv ≫
    G.map (S.Q.map s) ≫ e.hom.app X = _
  simp only [← G.map_comp_assoc, Localization.isoOfHom_inv_hom_id,
    G.map_id, Category.id_comp, Iso.inv_hom_id_app, Iso.inv_hom_id,
    Localization.isoOfHom_inv_hom_id]


set_option backward.isDefEq.respectTransparency false in
/-- The identity projection recovers exactly the specified total counit. -/
@[reassoc]
theorem ofLocalization_counit (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S]
    [S.ContainsIdentities] (X : C) :
    (ofLocalization F S L X).hom ≫
        LeftDerived.Value.π F S (𝟙 X) (S.id_mem X) =
      (F.totalLeftDerivedCounit L S).app X := by
  simpa only [Localization.isoOfHom_id_inv, Functor.map_id, Category.id_comp] using
    ofLocalization_π_denominator F S L (𝟙 X) (S.id_mem X)

/-- The localized legs followed by the specified counit uniquely characterize the
comparison map. -/
theorem ofLocalization_hom_ext (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S] [F.HasPointwiseLeftDerivedFunctor S]
    (X : C) (φ : (F.totalLeftDerived L S).obj (L.obj X) ⟶ LeftDerived.Value.obj F S X)
    (hφ : ∀ U : StructuredArrow (S.Q.obj X) S.Q,
      φ ≫ limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) U =
        (F.totalLeftDerived L S).map
          ((Localization.compUniqFunctor S.Q L S).inv.app X ≫
            (Localization.uniq S.Q L S).functor.map U.hom ≫
              (Localization.compUniqFunctor S.Q L S).hom.app U.right) ≫
          (F.totalLeftDerivedCounit L S).app U.right) :
    φ = (ofLocalization F S L X).hom := by
  apply LeftDerived.Value.hom_ext F S
  intro U
  rw [hφ, ofLocalization_π]


set_option backward.isDefEq.respectTransparency false in
/-- Over the canonical localization, the general comparison agrees with `totalIso`. -/
theorem ofLocalization_self (F : C ⥤ D) (S : MorphismProperty C)
    [S.HasRightCalculusOfFractions] [F.HasPointwiseLeftDerivedFunctor S] (X : C) :
    ofLocalization F S S.Q X = LeftDerived.Value.totalIso F S X := by
  apply Iso.ext
  apply LeftDerived.Value.hom_ext F S
  intro j
  obtain ⟨z, hz⟩ := Localization.exists_rightFraction S.Q S j.hom
  let t : StructuredArrow.mk (Localization.isoOfHom S.Q S z.s z.hs).inv ⟶ j :=
    StructuredArrow.homMk z.f (by rw [hz]; rfl)
  have hw : LeftDerived.Value.π F S z.s z.hs ≫ F.map z.f =
      limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) j :=
    limit.w (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) t
  rw [← hw, ← Category.assoc, ← Category.assoc,
    ofLocalization_π_denominator, LeftDerived.Value.totalIso.π_denominator]

end LeftDerived.Value.totalIso



end CategoryTheory.Functor
