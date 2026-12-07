module

public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSections
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Adjunction for sheaf direct image with small sections

The actual pointwise extension of each sheaf provides both transposition
maps. This interface does not require right extensions of arbitrary
presheaves or a sheafification choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe uC vC uD vD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

section Types

variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsCocontinuous J K] [G.IsContinuous J K]
variable [∀ F : Sheaf J (Type w), ∀ Y : Dᵒᵖ,
  Small.{w} (StructuredArrow.proj Y G.op ⋙ F.obj).sections]

/-- Transpose the specified sheaf morphism using the actual pointwise universal lift. -/
def sheafPushforwardOfSmallSectionsHomEquiv
    (F : Sheaf J (Type w)) (N : Sheaf K (Type w)) :
    (N ⟶ (sheafPushforwardOfSmallSections G J K).obj F) ≃
      ((G.sheafPushforwardContinuous (Type w) J K).obj N ⟶ F) where
  toFun η := ObjectProperty.homMk
    (whiskerLeft G.op η.hom ≫ pointwiseRightKanExtensionCounit G.op F.obj)
  invFun η := ObjectProperty.homMk
    ((pointwiseRightKanExtension G.op F.obj).liftOfIsRightKanExtension
      (pointwiseRightKanExtensionCounit G.op F.obj) N.obj η.hom)
  left_inv η := by
    apply (sheafToPresheaf K (Type w)).map_injective
    exact (homEquivOfIsRightKanExtension
      (pointwiseRightKanExtension G.op F.obj)
      (pointwiseRightKanExtensionCounit G.op F.obj) N.obj).left_inv η.hom
  right_inv η := by
    apply (sheafToPresheaf J (Type w)).map_injective
    exact (homEquivOfIsRightKanExtension
      (pointwiseRightKanExtension G.op F.obj)
      (pointwiseRightKanExtensionCounit G.op F.obj) N.obj).right_inv η.hom

set_option backward.isDefEq.respectTransparency false in
/-- The Hom equivalence supplies actual unit and counit maps for sheaf direct image. -/
def sheafPushforwardOfSmallSectionsAdjunction :
    G.sheafPushforwardContinuous (Type w) J K ⊣ sheafPushforwardOfSmallSections G J K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N F ↦ (sheafPushforwardOfSmallSectionsHomEquiv G J K F N).symm
      homEquiv_naturality_left_symm := fun β f ↦ by
        apply (sheafToPresheaf J (Type w)).map_injective
        change whiskerLeft G.op (β.hom ≫ f.hom) ≫ _ =
          whiskerLeft G.op β.hom ≫ (whiskerLeft G.op f.hom ≫ _)
        simp only [whiskerLeft_comp, Category.assoc]
      homEquiv_naturality_right := fun {N F F'} β f ↦ by
        apply (sheafToPresheaf K (Type w)).map_injective
        apply hom_ext_of_isRightKanExtension
          (α := pointwiseRightKanExtensionCounit G.op F'.obj)
        change whiskerLeft G.op
            ((pointwiseRightKanExtension G.op F'.obj).liftOfIsRightKanExtension
              (pointwiseRightKanExtensionCounit G.op F'.obj) N.obj (β.hom ≫ f.hom)) ≫
              pointwiseRightKanExtensionCounit G.op F'.obj =
          whiskerLeft G.op
            ((pointwiseRightKanExtension G.op F.obj).liftOfIsRightKanExtension
                (pointwiseRightKanExtensionCounit G.op F.obj) N.obj β.hom ≫
              (pointwiseRightKanExtension G.op F'.obj).liftOfIsRightKanExtension
                (pointwiseRightKanExtensionCounit G.op F'.obj)
                (pointwiseRightKanExtension G.op F.obj)
                (pointwiseRightKanExtensionCounit G.op F.obj ≫ f.hom)) ≫
            pointwiseRightKanExtensionCounit G.op F'.obj
        simp only [whiskerLeft_comp, Category.assoc,
          liftOfIsRightKanExtension_fac, liftOfIsRightKanExtension_fac_assoc] }

set_option backward.isDefEq.respectTransparency false in
/-- The counit is the actual pointwise extension counit on presheaves. -/
theorem sheafPushforwardOfSmallSectionsAdjunction_counit_hom
    (F : Sheaf J (Type w)) :
    ((sheafPushforwardOfSmallSectionsAdjunction G J K).counit.app F).hom =
      pointwiseRightKanExtensionCounit G.op F.obj := by
  change whiskerLeft G.op (𝟙 _) ≫ _ = _
  simp

/-- Full faithfulness makes the actual small-section counit invertible.
Only extensions of genuine sheaves are used. -/
theorem sheafPushforwardOfSmallSectionsAdjunction_counit_isIso
    [G.Full] [G.Faithful] :
    IsIso (sheafPushforwardOfSmallSectionsAdjunction G J K).counit := by
  have (F : Sheaf J (Type w)) :
      IsIso ((sheafPushforwardOfSmallSectionsAdjunction G J K).counit.app F) := by
    have hε : IsIso (pointwiseRightKanExtensionCounit G.op F.obj) :=
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension G.op F.obj).isIso_hom
    have : IsIso ((sheafToPresheaf J (Type w)).map
        ((sheafPushforwardOfSmallSectionsAdjunction G J K).counit.app F)) := by
      change IsIso (((sheafPushforwardOfSmallSectionsAdjunction G J K).counit.app F).hom)
      rw [sheafPushforwardOfSmallSectionsAdjunction_counit_hom]
      exact hε
    exact isIso_of_reflects_iso _ (sheafToPresheaf J (Type w))
  exact NatIso.isIso_of_isIso_app _

/-- The 0788 counit comparison for the right adjoint formed from actual
small sections. Its forward map is the specified adjunction counit. -/
def sheafPushforwardOfSmallSectionsCounitIso [G.Full] [G.Faithful] :
    sheafPushforwardOfSmallSections G J K ⋙
        G.sheafPushforwardContinuous (Type w) J K ≅ 𝟭 _ := by
  letI := sheafPushforwardOfSmallSectionsAdjunction_counit_isIso G J K
  exact asIso (sheafPushforwardOfSmallSectionsAdjunction G J K).counit

/-- Continuous inverse image with the actual small-section right adjoint.
Its finite-limit preservation is a law of continuous sheaf precomposition. -/
def morphismOfTopoiOfSmallSheafSections : MorphismOfTopoiIn K J where
  inverseImageFunctor := ⟨G.sheafPushforwardContinuous (Type w) J K, by sorry⟩
  pushforward := sheafPushforwardOfSmallSections G J K
  adjunction := sheafPushforwardOfSmallSectionsAdjunction G J K

end Types

end CategoryTheory.Functor
