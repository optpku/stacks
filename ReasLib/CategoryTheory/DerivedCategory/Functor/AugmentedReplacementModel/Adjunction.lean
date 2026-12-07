module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.AugmentedReplacementModel
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory

/-! # An explicit adjunction for an augmented replacement

The left functor is exactly `AugmentedReplacementModel.derived`, with its native
`fac`. The right functor localizes the given right adjoint itself. Both natural
transformations are assembled before localization and descended by
`Localization.liftNatTrans`; no adjunction or derived-pair witness is selected.

The general construction only needs localization data. The cochain interface
uses an additive adjunction and preservation of actual quasi-isomorphisms by
its degreewise right adjoint, without boundedness assumptions.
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

/-- Localize the given right adjoint, without applying a replacement to it. -/
def derivedRight : D₂ ⥤ D₁ := Localization.lift (G ⋙ L₁) hG L₂

/-- The native factorization of the right functor on the original category. -/
def rightFac : L₂ ⋙ derivedRight L₁ L₂ W₂ G hG ≅ G ⋙ L₁ :=
  Localization.fac (G ⋙ L₁) hG L₂

local notation "LF" => derived L₁ W₁ P (F ⋙ L₂) hF
local notation "RG" => derivedRight L₁ L₂ W₂ G hG
local notation "eF" => fac L₁ W₁ P (F ⋙ L₂) hF
local notation "eG" => rightFac L₁ L₂ W₂ G hG
local notation "cF" => AugmentedReplacementModel.counit L₁ W₁ P π (F ⋙ L₂) hF

/-- The same localized augmentation as `inputAugmentationIso`, naturally in the input. -/
def inputAugmentationNatIso : P ⋙ L₁ ≅ L₁ :=
  NatIso.ofComponents (inputAugmentationIso L₁ W₁ P π hπ) (fun f ↦ by
    change L₁.map (P.map f) ≫ L₁.map (π.app _) =
      L₁.map (π.app _) ≫ L₁.map f
    rw [← L₁.map_comp, ← L₁.map_comp]
    exact congrArg L₁.map (π.naturality f))

/-- On an input, reverse its localized augmentation, apply the original unit on
its replacement, then reverse the right and left computation factors. -/
def unitOnSource : L₁ ⋙ 𝟭 D₁ ⟶ L₁ ⋙ (LF ⋙ RG) :=
  (inputAugmentationNatIso L₁ W₁ P π hπ).inv ≫
    whiskerLeft P (whiskerRight adj.unit L₁) ≫
    whiskerLeft (P ⋙ F) (eG).inv ≫ whiskerRight (eF).inv RG

/-- On a target input, use the right factor, the left computation factor,
`F(π)`, and the original counit. -/
def counitOnSource : L₂ ⋙ (RG ⋙ LF) ⟶ L₂ ⋙ 𝟭 D₂ :=
  whiskerRight (eG).hom LF ≫ whiskerLeft G cF ≫ whiskerRight adj.counit L₂

/-- Descend the specified unit, using the native localization operation. -/
def unit : 𝟭 D₁ ⟶ LF ⋙ RG :=
  Localization.liftNatTrans L₁ W₁ (L₁ ⋙ 𝟭 D₁) (L₁ ⋙ (LF ⋙ RG))
    (𝟭 D₁) (LF ⋙ RG)
    (unitOnSource L₁ W₁ L₂ W₂ P π hπ F G adj hF hG)

/-- Descend the specified counit, using the native localization operation. -/
def counit : RG ⋙ LF ⟶ 𝟭 D₂ :=
  Localization.liftNatTrans L₂ W₂ (L₂ ⋙ (RG ⋙ LF)) (L₂ ⋙ 𝟭 D₂)
    (RG ⋙ LF) (𝟭 D₂)
    (counitOnSource L₁ W₁ L₂ W₂ P π F G adj hF hG)

/-- The unit computation uses the original unit at precisely `P.obj K`. -/
@[simp]
theorem unit_app (K : C₁) :
    (unit L₁ W₁ L₂ W₂ P π hπ F G adj hF hG).app (L₁.obj K) =
      (inputAugmentationIso L₁ W₁ P π hπ K).inv ≫
        L₁.map (adj.unit.app (P.obj K)) ≫
        ((eG).app (F.obj (P.obj K))).inv ≫ (RG).map ((eF).app K).inv := by
  simp [unit, unitOnSource, inputAugmentationNatIso, Localization.liftNatTrans_app,
    Functor.comp_obj]

/-- The counit computation uses the original counit and the same `F(π)`. -/
@[simp]
theorem counit_app (K : C₂) :
    (counit L₁ W₁ L₂ W₂ P π F G adj hF hG).app (L₂.obj K) =
      (LF).map ((eG).app K).hom ≫ ((eF).app (G.obj K)).hom ≫
        L₂.map (F.map (π.app (G.obj K))) ≫ L₂.map (adj.counit.app K) := by
  simp [counit, counitOnSource, AugmentedReplacementModel.counit_app,
    computationIso, Localization.liftNatTrans_app, Category.assoc]

local notation "η" => unit L₁ W₁ L₂ W₂ P π hπ F G adj hF hG
local notation "ε" => counit L₁ W₁ L₂ W₂ P π F G adj hF hG

/-- The counit also factors through the existing left-derived comparison. -/
theorem counit_app_comparison (K : C₂) :
    (ε).app (L₂.obj K) =
      (LF).map ((eG).app K).hom ≫ (cF).app (G.obj K) ≫ L₂.map (adj.counit.app K) := by
  simp [counit, counitOnSource, Localization.liftNatTrans_app]

/-- Compatibility with the existing left-derived augmentation comparison. -/
@[reassoc]
theorem unit_comparison (K : C₁) :
    (η).app (L₁.obj K) ≫ (RG).map ((cF).app K) ≫ (eG).hom.app (F.obj K) =
      L₁.map (adj.unit.app K) := by
  rw [unit_app, AugmentedReplacementModel.counit_app, (RG).map_comp]
  simp only [computationIso, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
    Iso.app_hom, Iso.app_inv, Category.assoc, ← (RG).map_comp_assoc,
    Iso.inv_hom_id_app_assoc]
  have hn := (eG).hom.naturality (F.map (π.app K))
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hn
  rw [hn]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← L₁.map_comp]
  have hu := adj.unit.naturality (π.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hu
  rw [← hu]
  simp [Functor.map_comp, inputAugmentationIso]

/-- The right triangle follows from the original right triangle on target inputs. -/
theorem right_triangle_components (Y : D₂) :
    (η).app ((RG).obj Y) ≫ (RG).map ((ε).app Y) = 𝟙 ((RG).obj Y) := by
  have h : whiskerLeft RG η ≫ whiskerRight ε RG = 𝟙 RG := by
    apply Localization.natTrans_ext L₂ W₂
    intro K
    change (η).app ((RG).obj (L₂.obj K)) ≫ (RG).map ((ε).app (L₂.obj K)) = 𝟙 _
    apply (cancel_mono ((eG).app K).hom).1
    rw [counit_app_comparison]
    simp only [Iso.app_hom, Functor.comp_obj, Functor.id_obj,
      Functor.map_comp, Category.assoc]
    have hn := (η).naturality ((eG).app K).hom
    dsimp only [Iso.app_hom, Functor.comp_map, Functor.comp_obj,
      Functor.id_map, Functor.id_obj] at hn
    rw [← Category.assoc, ← hn]
    simp only [Category.assoc]
    have hnG := (eG).hom.naturality (adj.counit.app K)
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hnG
    rw [hnG]
    rw [unit_comparison_assoc]
    rw [← L₁.map_comp, adj.right_triangle_components]
    simp
  exact NatTrans.congr_app h Y

variable (hAug : ∀ K, IsIso ((F ⋙ L₂).map (π.app (P.obj K))))

include hAug in
/-- The left triangle is uniqueness of the existing augmented-replacement extension.
The acyclicity hypothesis is the one already used by that owner. -/
theorem left_triangle_components (X : D₁) :
    (LF).map ((η).app X) ≫ (ε).app ((LF).obj X) = 𝟙 ((LF).obj X) := by
  let δ : LF ⟶ LF := whiskerRight η LF ≫ whiskerLeft LF ε
  have hδ : whiskerLeft L₁ δ ≫ cF = cF := by
    ext K
    change ((LF).map ((η).app (L₁.obj K)) ≫ (ε).app ((LF).obj (L₁.obj K))) ≫
      (cF).app K = (cF).app K
    have hn := (ε).naturality ((cF).app K)
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hn
    rw [Category.assoc, ← hn]
    simp only [← (LF).map_comp_assoc]
    rw [counit_app_comparison]
    simp only [Iso.app_hom, Category.assoc, ← (LF).map_comp_assoc]
    rw [unit_comparison]
    have hnc := (cF).naturality (adj.unit.app K)
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hnc
    rw [← Category.assoc, hnc]
    simp only [Category.assoc, ← L₂.map_comp]
    rw [adj.left_triangle_components]
    simp
  have hid : whiskerLeft L₁ (𝟙 LF) ≫ cF = cF := by simp
  have heq : δ = 𝟙 LF :=
    (extensionLift_unique L₁ W₁ P π hπ (F ⋙ L₂) hF hAug LF cF δ hδ).trans
      (extensionLift_unique L₁ W₁ P π hπ (F ⋙ L₂) hF hAug LF cF (𝟙 LF) hid).symm
  exact NatTrans.congr_app heq X

/-- The explicit adjunction, whose data are the two specified localization descents. -/
def adjunction : LF ⊣ RG where
  unit := η
  counit := ε
  left_triangle_components :=
    left_triangle_components L₁ W₁ L₂ W₂ P π hπ F G adj hF hG hAug
  right_triangle_components :=
    right_triangle_components L₁ W₁ L₂ W₂ P π hπ F G adj hF hG

/-- The adjunction's unit has exactly the displayed replacement formula. -/
@[simp]
theorem adjunction_unit_app (K : C₁) :
    (adjunction L₁ W₁ L₂ W₂ P π hπ F G adj hF hG hAug).unit.app (L₁.obj K) =
      (inputAugmentationIso L₁ W₁ P π hπ K).inv ≫
        L₁.map (adj.unit.app (P.obj K)) ≫
        ((eG).app (F.obj (P.obj K))).inv ≫ (RG).map ((eF).app K).inv :=
  unit_app L₁ W₁ L₂ W₂ P π hπ F G adj hF hG K

/-- The adjunction's counit has exactly the displayed augmentation formula. -/
@[simp]
theorem adjunction_counit_app (K : C₂) :
    (adjunction L₁ W₁ L₂ W₂ P π hπ F G adj hF hG hAug).counit.app (L₂.obj K) =
      (LF).map ((eG).app K).hom ≫ ((eF).app (G.obj K)).hom ≫
        L₂.map (F.map (π.app (G.obj K))) ≫ L₂.map (adj.counit.app K) :=
  counit_app L₁ W₁ L₂ W₂ P π F G adj hF hG K

end CategoryTheory.Functor.AugmentedReplacementModel.Adjunction

namespace CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive]
  (hG : ∀ {K M : CochainComplex B ℤ} (f : K ⟶ M),
    HomologicalComplex.quasiIso B (ComplexShape.up ℤ) f →
      HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f))

omit [HasDerivedCategory.{w₂} B] in
include hG in
/-- Quasi-isomorphism preservation supplies the native localization certificate. -/
theorem rightInverts :
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
  intro K M f hf
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _ (hG f hf)

/-- The right functor is native localization of degreewise `G` on unbounded cochains. -/
def derivedRight : DerivedCategory B ⥤ DerivedCategory A :=
  AugmentedReplacementModel.Adjunction.derivedRight DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ)) (rightInverts G hG)

/-- The right factorization retains the actual degreewise functor. -/
def rightFac : DerivedCategory.Q ⋙ derivedRight G hG ≅
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  AugmentedReplacementModel.Adjunction.rightFac DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ)) (rightInverts G hG)

variable (P : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (π : P ⟶ 𝟭 _)
  (hπ : ∀ K, HomologicalComplex.quasiIso A (ComplexShape.up ℤ) (π.app K))
  (hF : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy
    (P ⋙ (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)))
  (hAug : ∀ K, IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).map (π.app (P.obj K))))

/-- The unbounded adjunction on the existing cochain replacement model. -/
def adjunction (adj : F ⊣ G) :
    (Cochain.model P π hπ
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) hF hAug).functor ⊣
        derivedRight G hG :=
  AugmentedReplacementModel.Adjunction.adjunction DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) P π hπ
    (F.mapHomologicalComplex (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ))
    (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ))
    hF (rightInverts G hG) hAug

end CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction
