module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.AugmentedReplacementModel.Adjunction

/-! # The unit isomorphism descended from an augmented replacement

The input is the actual unit isomorphism of the underived adjunction.  The
construction below uses the same replacement augmentation and the same native
localization factors as `AugmentedReplacementModel.Adjunction`: it first
assembles the four isomorphisms on the source category and then descends that
isomorphism through the localization.  No derived isomorphism is selected.
-/

@[expose] public section

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ w₁ w₂

namespace CategoryTheory.Functor.AugmentedReplacementModel.Adjunction

variable {C₁ : Type u₁} {C₂ : Type u₂} {D₁ : Type u₃} {D₂ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Category.{v₃} D₁] [Category.{v₄} D₂]
  (L₁ : C₁ ⥤ D₁) (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (L₂ : C₂ ⥤ D₂) (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  (P : C₁ ⥤ C₁) (π : P ⟶ 𝟭 C₁) (hπ : ∀ K, W₁ (π.app K))
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁) (adj : F ⊣ G)
  (hF : W₁.IsInvertedBy (P ⋙ (F ⋙ L₂)))
  (hG : W₂.IsInvertedBy (G ⋙ L₁))

local notation "LF" => derived L₁ W₁ P (F ⋙ L₂) hF
local notation "RG" => derivedRight L₁ L₂ W₂ G hG
local notation "eF" => fac L₁ W₁ P (F ⋙ L₂) hF
local notation "eG" => rightFac L₁ L₂ W₂ G hG

/-- The four canonical factors of the derived unit, assembled on the source.

The first factor is the inverse of the localized replacement augmentation, the
second is the given underived unit, and the last two are the inverse native
localization comparisons. -/
def derivedUnitOnSource (u : 𝟭 C₁ ≅ F ⋙ G) :
    L₁ ⋙ 𝟭 D₁ ≅ L₁ ⋙ (LF ⋙ RG) :=
  (inputAugmentationNatIso L₁ W₁ P π hπ).symm ≪≫
    Functor.isoWhiskerLeft P (Functor.isoWhiskerRight u L₁) ≪≫
    Functor.isoWhiskerLeft (P ⋙ F) (eG).symm ≪≫
    Functor.isoWhiskerRight (eF).symm RG

/-- The canonical unit isomorphism obtained by descending the source formula. -/
def derivedUnitIso (u : 𝟭 C₁ ≅ F ⋙ G) :
    𝟭 D₁ ≅ LF ⋙ RG :=
  Localization.liftNatIso L₁ W₁ (L₁ ⋙ 𝟭 D₁) (L₁ ⋙ (LF ⋙ RG))
    (𝟭 D₁) (LF ⋙ RG) (derivedUnitOnSource L₁ W₁ L₂ W₂ P π hπ F G hF hG u)

/-- The source formula is exactly the displayed formula for the descended unit. -/
@[simp]
theorem derivedUnitIso_hom_app (u : 𝟭 C₁ ≅ F ⋙ G) (K : C₁) :
    (derivedUnitIso L₁ W₁ L₂ W₂ P π hπ F G hF hG u).hom.app (L₁.obj K) =
      (inputAugmentationIso L₁ W₁ P π hπ K).inv ≫
        L₁.map (u.hom.app (P.obj K)) ≫
        ((eG).app (F.obj (P.obj K))).inv ≫
        (RG).map ((eF).app K).inv := by
  simp [derivedUnitIso, derivedUnitOnSource, Localization.liftNatIso,
    Localization.liftNatTrans_app, inputAugmentationNatIso, Functor.comp_obj,
    Category.assoc]

include hF hG
/-- If the supplied unit is the adjunction unit, its descent is the first-step
derived adjunction unit. -/
theorem derivedUnitIso_hom_eq_adjunction_unit
    (u : 𝟭 C₁ ≅ F ⋙ G) (hu : u.hom = adj.unit)
    (hAug : ∀ K, IsIso ((F ⋙ L₂).map (π.app (P.obj K)))) :
    (derivedUnitIso L₁ W₁ L₂ W₂ P π hπ F G hF hG u).hom =
      (adjunction L₁ W₁ L₂ W₂ P π hπ F G adj hF hG hAug).unit := by
  apply Localization.natTrans_ext L₁ W₁
  intro K
  rw [derivedUnitIso_hom_app]
  rw [adjunction_unit_app]
  simpa only [hu]

end CategoryTheory.Functor.AugmentedReplacementModel.Adjunction

namespace CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive]

/-- The given underived unit isomorphism, applied in every integer degree. -/
def cochainUnitIso (u : 𝟭 A ≅ F ⋙ G) :
    𝟭 (CochainComplex A ℤ) ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ)).symm ≪≫
    NatIso.mapHomologicalComplex u (ComplexShape.up ℤ)

/-- Degreewise application preserves the specified underived adjunction unit. -/
theorem cochainUnitIso_hom (adj : F ⊣ G)
    (u : 𝟭 A ≅ F ⋙ G) (hu : u.hom = adj.unit) :
    (cochainUnitIso F G u).hom =
      (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj
        (ComplexShape.up ℤ)).unit := by
  ext K i
  simp [cochainUnitIso, hu,
    CategoryTheory.Adjunction.mapHomologicalComplexAdjunction_unit_app_f]

variable
  (hG : ∀ {K M : CochainComplex B ℤ} (f : K ⟶ M),
    HomologicalComplex.quasiIso B (ComplexShape.up ℤ) f →
      HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  (P : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (π : P ⟶ 𝟭 _)
  (hπ : ∀ K, HomologicalComplex.quasiIso A (ComplexShape.up ℤ) (π.app K))
  (hF : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy
    (P ⋙ (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)))

/-- The unit isomorphism on the full unbounded derived categories, with the
same replacement and native right functor as the cochain adjunction. -/
def derivedUnitIso (u : 𝟭 A ≅ F ⋙ G) :
    𝟭 (DerivedCategory A) ≅
      AugmentedReplacementModel.derived DerivedCategory.Q
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) P
        (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) hF ⋙
          derivedRight G hG :=
  AugmentedReplacementModel.Adjunction.derivedUnitIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) P π hπ
    (F.mapHomologicalComplex (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ)) hF (rightInverts G hG)
    (cochainUnitIso F G u)

/-- The unbounded unit isomorphism has precisely the unit of the first-step
cochain adjunction as its forward map. -/
theorem derivedUnitIso_hom_eq_adjunction_unit (adj : F ⊣ G)
    (u : 𝟭 A ≅ F ⋙ G) (hu : u.hom = adj.unit)
    (hAug : ∀ K, IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).map (π.app (P.obj K)))) :
    (derivedUnitIso F G hG P π hπ hF u).hom =
      (adjunction F G hG P π hπ hF hAug adj).unit :=
  AugmentedReplacementModel.Adjunction.derivedUnitIso_hom_eq_adjunction_unit
    DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) P π hπ
    (F.mapHomologicalComplex (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ))
    (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ))
    hF (rightInverts G hG) (cochainUnitIso F G u) (cochainUnitIso_hom F G adj u hu) hAug

end CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction

end
