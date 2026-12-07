module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local coherence of pushforward

This leaf constructs the canonical identity and composition comparisons by localization
extension, and packages them with their coherence laws. The explicit-choice interface remains
available. The pseudofunctor packaging is kept in a separate construction owner.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

open scoped Functor

/-- The source identity comparison has identity maps on both pullback components. -/
theorem canonicalSourceId_w (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C)
    (A : u ₚₚ X.p) :
    (Comma.snd (𝟭 D) u).map (𝟙 A.fst) ≫ A.iso.hom =
      ((Functor.Pushforward.sourceMap u
        (toCartesianBasedFunctor (𝟙 X))).obj A).iso.hom ≫ X.p.map (𝟙 A.snd) := by
  sorry

/-- Identity comparison before localization, with explicit forward and inverse components. -/
def canonicalSourceId (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    Functor.Pushforward.sourceMap u (toCartesianBasedFunctor (𝟙 X)) ≅
      𝟭 (u ₚₚ X.p) :=
  NatIso.ofComponents
    (fun A ↦ CategoricalPullback.mkIso (Iso.refl A.fst) (Iso.refl A.snd)
      (canonicalSourceId_w u X A))
    (by
      intro A B f
      apply CategoricalPullback.hom_ext
      · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
        simp only [Category.comp_id, Category.id_comp]
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp only [Category.comp_id, Category.id_comp])

/-- The source composition comparison has identity maps on both pullback components. -/
theorem canonicalSourceComp_w {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : u ₚₚ X.p) :
    (Comma.snd (𝟭 D) u).map (𝟙 A.fst) ≫
        ((Functor.Pushforward.sourceMap u (toCartesianBasedFunctor F) ⋙
          Functor.Pushforward.sourceMap u (toCartesianBasedFunctor G)).obj A).iso.hom =
      ((Functor.Pushforward.sourceMap u (toCartesianBasedFunctor (F ≫ G))).obj A).iso.hom ≫
        Z.p.map (𝟙 ((toFunctor F ⋙ toFunctor G).obj A.snd)) := by
  sorry

/-- Composition comparison before localization, with identity component maps. -/
def canonicalSourceComp {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    Functor.Pushforward.sourceMap u (toCartesianBasedFunctor (F ≫ G)) ≅
      Functor.Pushforward.sourceMap u (toCartesianBasedFunctor F) ⋙
        Functor.Pushforward.sourceMap u (toCartesianBasedFunctor G) :=
  NatIso.ofComponents
    (fun A ↦ CategoricalPullback.mkIso (Iso.refl A.fst)
      (Iso.refl ((toFunctor F ⋙ toFunctor G).obj A.snd))
      (canonicalSourceComp_w u F G A))
    (by
      intro A B f
      apply CategoricalPullback.hom_ext
      · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
        simp only [Category.comp_id, Category.id_comp]
      · change (toFunctor G).map ((toFunctor F).map f.snd) ≫ 𝟙 _ =
          𝟙 _ ≫ (toFunctor G).map ((toFunctor F).map f.snd)
        simp only [Category.comp_id, Category.id_comp])

/-- Extend both directions of an isomorphism explicitly along the concrete localization. -/
noncomputable def canonicalExtendIso {A : Type*} [Category A] {B : Type*} [Category B]
    (W : MorphismProperty A) {F G : W.Localization ⥤ B}
    (e : W.Q ⋙ F ≅ W.Q ⋙ G) : F ≅ G where
  hom := Localization.Construction.natTransExtension e.hom
  inv := Localization.Construction.natTransExtension e.inv
  hom_inv_id := by
    apply Localization.Construction.natTrans_hcomp_injective
    simp [Functor.id_hcomp]
  inv_hom_id := by
    apply Localization.Construction.natTrans_hcomp_injective
    simp [Functor.id_hcomp]

/-- Canonical identity comparison on total localized categories. -/
noncomputable def canonicalTotalId (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    Functor.Pushforward.map u (toCartesianBasedFunctor (𝟙 X))
      (Functor.Pushforward.sourceMap.inverts.spec u _) ≅ 𝟭 (u ₚ X.p) :=
  canonicalExtendIso (u.pushforwardFractions X.p)
    (Functor.Pushforward.map.comparisonIso u _ _ ≪≫
      Functor.isoWhiskerRight (canonicalSourceId u X) (u.pushforwardFractions X.p).Q)

/-- Canonical composition comparison on total localized categories. -/
noncomputable def canonicalTotalComp {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    Functor.Pushforward.map u (toCartesianBasedFunctor (F ≫ G))
      (Functor.Pushforward.sourceMap.inverts.spec u _) ≅
    Functor.Pushforward.map u (toCartesianBasedFunctor F)
      (Functor.Pushforward.sourceMap.inverts.spec u _) ⋙
    Functor.Pushforward.map u (toCartesianBasedFunctor G)
      (Functor.Pushforward.sourceMap.inverts.spec u _) :=
  canonicalExtendIso (u.pushforwardFractions X.p)
    (Functor.Pushforward.map.comparisonIso u _ _ ≪≫
      Functor.isoWhiskerRight (canonicalSourceComp u F G) (u.pushforwardFractions Z.p).Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.Pushforward.map.comparisonIso u _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.Pushforward.map.comparisonIso u _ _).symm _ ≪≫
      Functor.associator _ _ _)

/-- Lift an explicitly given vertical natural isomorphism without selecting inverse data. -/
def canonicalBasedIso {B : Type*} [Category B]
    {X Y : FiberedCategoryOver B} {F G : X ⟶ Y}
    (e : toFunctor F ≅ toFunctor G)
    (h : ∀ A : X.total, Y.p.IsHomLift (𝟙 (X.p.obj A)) (e.hom.app A))
    (h' : ∀ A : X.total, Y.p.IsHomLift (𝟙 (X.p.obj A)) (e.inv.app A)) : F ≅ G where
  hom := ofBasedNatTrans { toNatTrans := e.hom, isHomLift' := h }
  inv := ofBasedNatTrans { toNatTrans := e.inv, isHomLift' := h' }
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    exact e.hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.ext
    exact e.inv_hom_id

/-- Both explicit directions of the localized identity comparison lie over the identity. -/
theorem canonicalTotalId_vertical (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C)
    (A : u ₚ X.p) :
    (FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.obj A))
      ((canonicalTotalId u X).hom.app A) ∧
    (FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.obj A))
      ((canonicalTotalId u X).inv.app A) := by
  sorry

/-- The identity comparison fixed by source identity maps and localization extension. -/
noncomputable def canonicalMapId (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    map u (𝟙 X) (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u X)
      (Functor.Pushforward.sourceMap.inverts.spec u _) ≅
    𝟙 (FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)) :=
  canonicalBasedIso (canonicalTotalId u X)
    (fun A ↦ (canonicalTotalId_vertical u X A).1)
    (fun A ↦ (canonicalTotalId_vertical u X A).2)

/-- Both explicit directions of the localized composition comparison are vertical. -/
theorem canonicalTotalComp_vertical {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : u ₚ X.p) :
    (FiberedCategoryOver.pushforward u Z (ProjectionChoice.canonical u Z)).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.obj A))
      ((canonicalTotalComp u F G).hom.app A) ∧
    (FiberedCategoryOver.pushforward u Z (ProjectionChoice.canonical u Z)).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.pushforward u X (ProjectionChoice.canonical u X)).p.obj A))
      ((canonicalTotalComp u F G).inv.app A) := by
  sorry

/-- The composition comparison fixed by source identity maps and localization extension. -/
noncomputable def canonicalMapComp {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    map u (F ≫ G) (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Z)
      (Functor.Pushforward.sourceMap.inverts.spec u _) ≅
    map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y)
      (Functor.Pushforward.sourceMap.inverts.spec u _) ≫
    map u G (ProjectionChoice.canonical u Y) (ProjectionChoice.canonical u Z)
      (Functor.Pushforward.sourceMap.inverts.spec u _) :=
  canonicalBasedIso (canonicalTotalComp u F G)
    (fun A ↦ (canonicalTotalComp_vertical u F G A).1)
    (fun A ↦ (canonicalTotalComp_vertical u F G A).2)

set_option linter.checkUnivs false in
/-- 04WI: a coherent family of pushforward choices.  The objectwise projection and inversion proofs
are proposition-valued, while identity and composition comparisons are explicit isomorphisms. The
remaining fields are the five proposition-valued bicategorical coherence laws. -/
@[stacks 04WI "coherent pushforward pseudofunctor choice"]
structure CoherentInversionChoice
    (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] where
  /-- The projection choice for the pushforward of each object. -/
  obj (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) : ProjectionChoice u X
  /-- The inversion proof for every morphism of fibred categories. -/
  inverts {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y) :
    Functor.Pushforward.sourceMap.inverts u
      (FiberedCategoryOver.toCartesianBasedFunctor F)
  /-- The explicit comparison for the image of an identity morphism. -/
  mapId (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    map u (𝟙 X) (obj X) (obj X) (inverts (𝟙 X)) ≅
      𝟙 (FiberedCategoryOver.pushforward u X (obj X))
  /-- The explicit comparison for the image of a composite morphism. -/
  mapComp {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      (F : X ⟶ Y) (G : Y ⟶ Z) :
    map u (F ≫ G) (obj X) (obj Z) (inverts (F ≫ G)) ≅
      map u F (obj X) (obj Y) (inverts F) ≫
        map u G (obj Y) (obj Z) (inverts G)
  /-- Compatibility with left whiskering of `2`-cells. -/
  map₂_whisker_left :
    ∀ {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      (F : X ⟶ Y) {G H : Y ⟶ Z} (eta : G ⟶ H),
      map₂ u (obj X) (obj Z) (inverts (F ≫ G)) (inverts (F ≫ H)) (F ◁ eta) =
        (mapComp F G).hom ≫
          map u F (obj X) (obj Y) (inverts F) ◁
            map₂ u (obj Y) (obj Z) (inverts G) (inverts H) eta ≫
              (mapComp F H).inv
  /-- Compatibility with right whiskering of `2`-cells. -/
  map₂_whisker_right :
    ∀ {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      {F G : X ⟶ Y} (eta : F ⟶ G) (H : Y ⟶ Z),
      map₂ u (obj X) (obj Z) (inverts (F ≫ H)) (inverts (G ≫ H)) (eta ▷ H) =
        (mapComp F H).hom ≫
          map₂ u (obj X) (obj Y) (inverts F) (inverts G) eta ▷
            map u H (obj Y) (obj Z) (inverts H) ≫
              (mapComp G H).inv
  /-- Associator coherence for the selected pushforward action. -/
  map₂_associator :
    ∀ {W X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      (F : W ⟶ X) (G : X ⟶ Y) (H : Y ⟶ Z),
      map₂ u (obj W) (obj Z) (inverts ((F ≫ G) ≫ H))
          (inverts (F ≫ (G ≫ H))) (α_ F G H).hom =
        (mapComp (F ≫ G) H).hom ≫
          (mapComp F G).hom ▷ map u H (obj Y) (obj Z) (inverts H) ≫
            (α_ (map u F (obj W) (obj X) (inverts F))
              (map u G (obj X) (obj Y) (inverts G))
              (map u H (obj Y) (obj Z) (inverts H))).hom ≫
              map u F (obj W) (obj X) (inverts F) ◁ (mapComp G H).inv ≫
                (mapComp F (G ≫ H)).inv
  /-- Left-unitor coherence for the selected pushforward action. -/
  map₂_left_unitor :
    ∀ {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y),
      map₂ u (obj X) (obj Y) (inverts (𝟙 X ≫ F)) (inverts F) (λ_ F).hom =
        (mapComp (𝟙 X) F).hom ≫
          (mapId X).hom ▷ map u F (obj X) (obj Y) (inverts F) ≫
            (λ_ (map u F (obj X) (obj Y) (inverts F))).hom
  /-- Right-unitor coherence for the selected pushforward action. -/
  map₂_right_unitor :
    ∀ {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y),
      map₂ u (obj X) (obj Y) (inverts (F ≫ 𝟙 Y)) (inverts F) (ρ_ F).hom =
        (mapComp F (𝟙 Y)).hom ≫
          map u F (obj X) (obj Y) (inverts F) ◁ (mapId Y).hom ≫
            (ρ_ (map u F (obj X) (obj Y) (inverts F))).hom

attribute [stacks 04WI "coherent pushforward object choice field"]
  CoherentInversionChoice.obj
attribute [stacks 04WI "coherent pushforward inversion field"]
  CoherentInversionChoice.inverts
attribute [stacks 04WI "coherent pushforward identity comparison field"]
  CoherentInversionChoice.mapId
attribute [stacks 04WI "coherent pushforward composition comparison field"]
  CoherentInversionChoice.mapComp

omit [HasPullbacks C] [HasEqualizers C]
  [PreservesLimitsOfShape WalkingCospan u]
  [PreservesLimitsOfShape WalkingParallelPair u] in
/-- The inversion certificate for a fixed-owner morphism uses the proved raw owner. -/
theorem canonicalInverts {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y) :
    Functor.Pushforward.sourceMap.inverts u (toCartesianBasedFunctor F) :=
  Functor.Pushforward.sourceMap.inverts.spec u _

/-- Coherence for the fixed localization comparisons: `map₂_whisker_left`. -/
theorem canonical_map₂_whisker_left :
    ∀ {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      (F : X ⟶ Y) {G H : Y ⟶ Z} (eta : G ⟶ H),
      map₂ u (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Z) (canonicalInverts u (F ≫ G)) (canonicalInverts u (F ≫ H)) (F ◁ eta) =
        (canonicalMapComp u F G).hom ≫
          map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F) ◁
            map₂ u (ProjectionChoice.canonical u Y) (ProjectionChoice.canonical u Z) (canonicalInverts u G) (canonicalInverts u H) eta ≫
              (canonicalMapComp u F H).inv := by
  sorry

/-- Coherence for the fixed localization comparisons: `map₂_whisker_right`. -/
theorem canonical_map₂_whisker_right :
    ∀ {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      {F G : X ⟶ Y} (eta : F ⟶ G) (H : Y ⟶ Z),
      map₂ u (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Z) (canonicalInverts u (F ≫ H)) (canonicalInverts u (G ≫ H)) (eta ▷ H) =
        (canonicalMapComp u F H).hom ≫
          map₂ u (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F) (canonicalInverts u G) eta ▷
            map u H (ProjectionChoice.canonical u Y) (ProjectionChoice.canonical u Z) (canonicalInverts u H) ≫
              (canonicalMapComp u G H).inv := by
  sorry

/-- Coherence for the fixed localization comparisons: `map₂_associator`. -/
theorem canonical_map₂_associator :
    ∀ {W X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
      (F : W ⟶ X) (G : X ⟶ Y) (H : Y ⟶ Z),
      map₂ u (ProjectionChoice.canonical u W) (ProjectionChoice.canonical u Z) (canonicalInverts u ((F ≫ G) ≫ H))
          (canonicalInverts u (F ≫ (G ≫ H))) (α_ F G H).hom =
        (canonicalMapComp u (F ≫ G) H).hom ≫
          (canonicalMapComp u F G).hom ▷ map u H (ProjectionChoice.canonical u Y) (ProjectionChoice.canonical u Z) (canonicalInverts u H) ≫
            (α_ (map u F (ProjectionChoice.canonical u W) (ProjectionChoice.canonical u X) (canonicalInverts u F))
              (map u G (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u G))
              (map u H (ProjectionChoice.canonical u Y) (ProjectionChoice.canonical u Z) (canonicalInverts u H))).hom ≫
              map u F (ProjectionChoice.canonical u W) (ProjectionChoice.canonical u X) (canonicalInverts u F) ◁ (canonicalMapComp u G H).inv ≫
                (canonicalMapComp u F (G ≫ H)).inv := by
  sorry

/-- Coherence for the fixed localization comparisons: `map₂_left_unitor`. -/
theorem canonical_map₂_left_unitor :
    ∀ {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y),
      map₂ u (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u (𝟙 X ≫ F)) (canonicalInverts u F) (λ_ F).hom =
        (canonicalMapComp u (𝟙 X) F).hom ≫
          (canonicalMapId u X).hom ▷ map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F) ≫
            (λ_ (map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F))).hom := by
  sorry

/-- Coherence for the fixed localization comparisons: `map₂_right_unitor`. -/
theorem canonical_map₂_right_unitor :
    ∀ {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y),
      map₂ u (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u (F ≫ 𝟙 Y)) (canonicalInverts u F) (ρ_ F).hom =
        (canonicalMapComp u F (𝟙 Y)).hom ≫
          map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F) ◁ (canonicalMapId u Y).hom ≫
            (ρ_ (map u F (ProjectionChoice.canonical u X) (ProjectionChoice.canonical u Y) (canonicalInverts u F))).hom := by
  sorry

/-- The canonical coherent pushforward choice. Comparison maps are fixed by the
identity-component source comparisons and explicit localization extension; callers supply no
comparison or coherence data. -/
noncomputable def CoherentInversionChoice.canonical :
    CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u where
  obj := fun X ↦ ProjectionChoice.canonical u X
  inverts := canonicalInverts u
  mapId := canonicalMapId u
  mapComp := canonicalMapComp u
  map₂_whisker_left := canonical_map₂_whisker_left u
  map₂_whisker_right := canonical_map₂_whisker_right u
  map₂_associator := canonical_map₂_associator u
  map₂_left_unitor := canonical_map₂_left_unitor u
  map₂_right_unitor := canonical_map₂_right_unitor u

section Hom

variable {u' : C ⥤ D}
variable [PreservesLimitsOfShape WalkingCospan u']
variable [PreservesLimitsOfShape WalkingParallelPair u']

set_option linter.defProp false in
/-- 04WI: restrict a coherent pushforward choice to one fixed Hom category by assembling its
existing endpoint choices and inversion family. -/
@[stacks 04WI "coherent pushforward Hom inversion choice"]
def CoherentInversionChoice.hom
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u')
    (X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C) : InversionChoice u' X Y :=
  { mapChoice := { inverts := fun F ↦ h.inverts F }
    source := h.obj X
    target := h.obj Y }

/-- The source endpoint of the Hom-level coherent choice is inherited from the global object
choice. -/
@[simp, stacks 04WI "coherent pushforward Hom source endpoint"]
theorem CoherentInversionChoice.hom.source
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u')
    (X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    (h.hom X Y).source = h.obj X := rfl

/-- The target endpoint of the Hom-level coherent choice is inherited from the global object
choice. -/
@[simp, stacks 04WI "coherent pushforward Hom target endpoint"]
theorem CoherentInversionChoice.hom.target
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u')
    (X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    (h.hom X Y).target = h.obj Y := rfl

/-- The inversion proof in a Hom-level coherent choice is inherited from the global choice. -/
@[simp, stacks 04WI "coherent pushforward Hom inversion readout"]
theorem CoherentInversionChoice.hom.inverts
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u')
    (X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C) (F : X ⟶ Y) :
    (h.hom X Y).inverts F = h.inverts F := rfl

end Hom

/-- The prelax core determined by the object and Hom-category actions of a coherent pushforward
choice.  The bicategorical comparison isomorphisms and coherence laws are added by
`pseudofunctor`; this owner exposes the reusable action layer on its own. -/
@[stacks 04WI "coherent pushforward prelax core"]
noncomputable def CoherentInversionChoice.prelax
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u) :
    PrelaxFunctor
      (FiberedCategoryOver.{uC, vC, w₀, w₁} C)
      (FiberedCategoryOver.{uD, vD,
        max w₀ (max uC (max uD (max vC vD))),
        max w₁ (max w₀ (max uC (max uD (max vC vD))))} D) :=
  PrelaxFunctor.mkOfHomFunctors
    (fun X ↦ FiberedCategoryOver.pushforward u X (h.obj X))
    (fun X Y ↦ mapFunctor u (h.hom X Y))

namespace CoherentInversionChoice.prelax

/-- The coherent pushforward prelax core sends an object to its selected pushforward. -/
@[simp, stacks 04WI "coherent pushforward prelax object computation"]
theorem obj
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u)
    (X : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    h.prelax.obj X = FiberedCategoryOver.pushforward u X (h.obj X) := rfl

/-- The coherent pushforward prelax core uses the selected map on each `1`-cell. -/
@[simp, stacks 04WI "coherent pushforward prelax morphism computation"]
theorem map
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u)
    {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C} (F : X ⟶ Y) :
    h.prelax.map F = (mapFunctor u (h.hom X Y)).obj F := rfl

/-- The coherent pushforward prelax core uses the selected map on `2`-cells. -/
@[simp, stacks 04WI "coherent pushforward prelax two-cell computation"]
theorem map₂
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u)
    {X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
    {F G : X ⟶ Y} (eta : F ⟶ G) :
    h.prelax.map₂ eta = (mapFunctor u (h.hom X Y)).map eta := rfl

/-- The Hom functor exposed by the coherent pushforward prelax core is the selected Hom functor. -/
@[simp, stacks 04WI "coherent pushforward prelax Hom computation"]
theorem mapFunctor
    (h : CoherentInversionChoice.{uC, uD, vC, vD, w₀, w₁} u)
    (X Y : FiberedCategoryOver.{uC, vC, w₀, w₁} C) :
    h.prelax.mapFunctor X Y = mapFunctor u (h.hom X Y) := rfl

end CoherentInversionChoice.prelax

-- Data audit: projection and inversion choices are Prop-valued fields, while `mapId` and `mapComp`
-- are explicit Iso data; only the five bicategorical coherence laws remain proof fields.

end FiberedCategoryOver.Pushforward

end CategoryTheory
