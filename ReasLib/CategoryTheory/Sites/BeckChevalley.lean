module

public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.SheafificationComparison
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.CategoryTheory.Sites.Over.Square
import Mathlib.Tactic.CrossRefAttribute

/-!
# Beck-Chevalley comparisons for sites

This leaf packages the sheaf-theoretic Beck-Chevalley comparison associated
to a 2-commutative square of functors of sites.  It is independent of any
particular textbook presentation or geometry of the sites.

The ordinary slice-category square is owned by `Over`, the corresponding
square of localized sheaf pullbacks by `GrothendieckTopology`, and the
general direct-image/inverse-image comparison by `CatCommSq`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory

namespace Over

variable {C : Type u₁} [Category.{v₁} C]
variable {U' U V' V : C}

section PostMap

variable {D : Type u₂} [Category.{v₂} D]
variable (u : D ⥤ C) {V V' : D} (b : V' ⟶ V)

/-- The identity on the image carrier satisfies the triangle required for the canonical
isomorphism between the two slice objects. -/
theorem postMapIsoApp_hom (P : Over V') :
    (Iso.refl _).hom ≫ ((Over.map b ⋙ Over.post u).obj P).hom =
      ((Over.post u ⋙ Over.map (u.map b)).obj P).hom := sorry

/-- The component of the canonical square comparing postcomposition by `u` with changing the
slice base along `b`. -/
noncomputable def postMapIsoApp (P : Over V') :
    ((Over.post u ⋙ Over.map (u.map b)).obj P) ≅
      ((Over.map b ⋙ Over.post u).obj P) :=
  Over.isoMk (Iso.refl _) (postMapIsoApp_hom u b P)

/-- Naturality of the canonical comparison between postcomposition and changing the slice
base. -/
theorem postMapIsoApp_naturality {P Q : Over V'} (g : P ⟶ Q) :
    (Over.post u ⋙ Over.map (u.map b)).map g ≫ (postMapIsoApp u b Q).hom =
      (postMapIsoApp u b P).hom ≫ (Over.map b ⋙ Over.post u).map g := sorry

/-- Postcomposition by a functor commutes canonically with changing the base of a slice along
an arrow. -/
noncomputable def postMapIso :
    Over.post u ⋙ Over.map (u.map b) ≅ Over.map b ⋙ Over.post u :=
  NatIso.ofComponents (postMapIsoApp u b)
    (fun g ↦ postMapIsoApp_naturality u b g)

/-- The canonical `2`-commutative square formed by postcomposition and changing slice bases. -/
@[implicit_reducible]
noncomputable def postMapCommSq :
    CatCommSq (Over.post u) (Over.map b) (Over.map (u.map b)) (Over.post u) where
  iso := postMapIso u b

end PostMap

end Over

namespace CatCommSq

namespace BeckChevalley

variable {C' : Type u₁} [Category.{v₁} C']
variable {C : Type u₂} [Category.{v₂} C]
variable {D' : Type u₃} [Category.{v₃} D']
variable {D : Type u₄} [Category.{v₄} D]

variable (J' : GrothendieckTopology C') (J : GrothendieckTopology C)
variable (K' : GrothendieckTopology D') (K : GrothendieckTopology D)

variable {u' : C' ⥤ D'} {v' : C' ⥤ C} {u : C ⥤ D} {v : D' ⥤ D}

variable [Functor.IsCocontinuous u J K] [Functor.IsCocontinuous u' J' K']
variable [Functor.IsContinuous v K' K] [Functor.IsContinuous v' J' J]
variable [∀ F : C'ᵒᵖ ⥤ Type w, u'.op.HasPointwiseRightKanExtension F]
variable [∀ F : Cᵒᵖ ⥤ Type w, u.op.HasPointwiseRightKanExtension F]
variable [HasWeakSheafify J' (Type w)] [HasWeakSheafify J (Type w)]

/-- The comparison on inverse-image functors induced by a 2-commutative
square of continuous and cocontinuous functors of sites. -/
noncomputable def inverseImageComparison
    (sq : CatCommSq v' u' u v) :
    v.sheafPushforwardContinuous (Type w) K' K ⋙
        u'.sheafPullbackCocontinuous (Type w) J' K' ⟶
      u.sheafPullbackCocontinuous (Type w) J K ⋙
        v'.sheafPushforwardContinuous (Type w) J' J :=
  let leftIso :
      v.sheafPushforwardContinuous (Type w) K' K ⋙
          u'.sheafPullbackCocontinuous (Type w) J' K' ≅
        sheafToPresheaf K (Type w) ⋙
          (Functor.whiskeringLeft D'ᵒᵖ Dᵒᵖ (Type w)).obj v.op ⋙
          (Functor.whiskeringLeft C'ᵒᵖ D'ᵒᵖ (Type w)).obj u'.op ⋙
          presheafToSheaf J' (Type w) :=
    Iso.refl _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (v.sheafPushforwardContinuousCompSheafToPresheafIso (Type w) K' K)
          ((Functor.whiskeringLeft C'ᵒᵖ D'ᵒᵖ (Type w)).obj u'.op ⋙
            presheafToSheaf J' (Type w)) ≪≫
          Functor.associator _ _ _
  let middleIso :
      sheafToPresheaf K (Type w) ⋙
          (Functor.whiskeringLeft D'ᵒᵖ Dᵒᵖ (Type w)).obj v.op ⋙
          (Functor.whiskeringLeft C'ᵒᵖ D'ᵒᵖ (Type w)).obj u'.op ⋙
          presheafToSheaf J' (Type w) ≅
        sheafToPresheaf K (Type w) ⋙
          (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).obj u.op ⋙
          (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (Type w)).obj v'.op ⋙
          presheafToSheaf J' (Type w) :=
    let oppositeSourceComp : u'.op ⋙ v.op ≅ (u' ⋙ v).op := Iso.refl _
    let oppositeTargetComp : (v' ⋙ u).op ≅ v'.op ⋙ u.op := Iso.refl _
    Functor.isoWhiskerLeft
      (sheafToPresheaf K (Type w))
      (Functor.isoWhiskerRight
        ((u'.op.whiskeringLeftObjCompIso v.op).symm ≪≫
          (Functor.whiskeringLeft C'ᵒᵖ Dᵒᵖ (Type w)).mapIso
            (oppositeSourceComp ≪≫
              (NatIso.op sq.iso.symm).symm ≪≫
              oppositeTargetComp) ≪≫
          v'.op.whiskeringLeftObjCompIso u.op)
        (presheafToSheaf J' (Type w)))
  let rightComparison :
      sheafToPresheaf K (Type w) ⋙
          (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).obj u.op ⋙
          (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (Type w)).obj v'.op ⋙
          presheafToSheaf J' (Type w) ⟶
        u.sheafPullbackCocontinuous (Type w) J K ⋙
          v'.sheafPushforwardContinuous (Type w) J' J :=
    Functor.whiskerLeft
      (sheafToPresheaf K (Type w) ⋙
        (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).obj u.op)
      (v'.continuousSheafificationComparison J' J)
  leftIso.hom ≫ middleIso.hom ≫ rightComparison

/-- The direct-image/inverse-image Beck--Chevalley morphism obtained as the mate of
`inverseImageComparison`. -/
@[stacks 0FN1 "comparison"]
noncomputable def comparison
    (sq : CatCommSq v' u' u v) :
    u.sheafPushforwardCocontinuous (Type w) J K ⋙
        v.sheafPushforwardContinuous (Type w) K' K ⟶
      v'.sheafPushforwardContinuous (Type w) J' J ⋙
        u'.sheafPushforwardCocontinuous (Type w) J' K' :=
  mateEquiv
    (u.sheafPullbackCocontinuousAdjunction J K)
    (u'.sheafPullbackCocontinuousAdjunction J' K')
    (inverseImageComparison J' J K' K sq)

/-- Guitart exactness of a square makes its direct-image/inverse-image
Beck-Chevalley morphism invertible. -/
theorem comparison_isIso_of_guitartExact
    [Functor.IsCocontinuous v K' K]
    [Functor.IsCocontinuous v' J' J]
    (sq : CatCommSq v' u' u v)
    (hsq : TwoSquare.GuitartExact sq.iso.hom) :
    IsIso (comparison J' J K' K sq) := sorry

/-- Finality of the structured-arrow comparison functors makes the direct-image/inverse-image
Beck-Chevalley morphism invertible. -/
@[stacks 0FN1 "finality criterion"]
theorem comparison_isIso_of_final
    [Functor.IsCocontinuous v K' K]
    [Functor.IsCocontinuous v' J' J]
    (sq : CatCommSq v' u' u v)
    (hfinal : ∀ V' : D', (TwoSquare.costructuredArrowRightwards sq.iso.hom V').Final) :
    IsIso (comparison J' J K' K sq) := sorry

end BeckChevalley

namespace BeckChevalley

section Identity

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
variable [∀ F : Cᵒᵖ ⥤ Type w, (𝟭 C).op.HasPointwiseRightKanExtension F]

/-- The actual identity square of sites. -/
@[implicit_reducible]
def identitySquare : CatCommSq (𝟭 C) (𝟭 C) (𝟭 C) (𝟭 C) where
  iso := Iso.refl _

/-- Identity cocontinuous direct image is normalized using its actual right-Kan-extension
adjunction with restriction. No invertibility certificate is used to select this data. -/
noncomputable def identityPushforwardIso :
    (𝟭 C).sheafPushforwardCocontinuous (Type w) J J ≅ 𝟭 (Sheaf J (Type w)) :=
  Adjunction.rightAdjointUniq
    ((𝟭 C).sheafAdjunctionCocontinuous (Type w) J J) Adjunction.id

/-- Normalization of the source of identity site base change. -/
noncomputable def identitySourceIso :
    (𝟭 C).sheafPushforwardCocontinuous (Type w) J J ⋙
      (𝟭 C).sheafPushforwardContinuous (Type w) J J ≅ 𝟭 (Sheaf J (Type w)) :=
  Functor.isoWhiskerRight (identityPushforwardIso J) _ ≪≫
    Functor.leftUnitor _ ≪≫ Functor.sheafPushforwardContinuousId _ _

/-- Normalization of the target of identity site base change. -/
noncomputable def identityTargetIso :
    (𝟭 C).sheafPushforwardContinuous (Type w) J J ⋙
      (𝟭 C).sheafPushforwardCocontinuous (Type w) J J ≅ 𝟭 (Sheaf J (Type w)) :=
  Functor.isoWhiskerLeft _ (identityPushforwardIso J) ≪≫
    Functor.rightUnitor _ ≪≫ Functor.sheafPushforwardContinuousId _ _

/-- The specified site comparison for the identity square normalizes to the identity.
Both normalizations use the right Kan extension adjunction, rather than an arbitrary iso. -/
theorem comparison_identity [HasWeakSheafify J (Type w)] :
    comparison J J J J (identitySquare (C := C)) =
      (identitySourceIso J).hom ≫ (identityTargetIso J).inv := sorry

end Identity

section Composition

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (L : GrothendieckTopology E) (u : C ⥤ D) (t : D ⥤ E)
variable [u.IsCocontinuous J K] [t.IsCocontinuous K L]
variable [∀ F : Cᵒᵖ ⥤ Type w, u.op.HasPointwiseRightKanExtension F]
variable [∀ F : Dᵒᵖ ⥤ Type w, t.op.HasPointwiseRightKanExtension F]
variable [∀ F : Cᵒᵖ ⥤ Type w, (u ⋙ t).op.HasPointwiseRightKanExtension F]

/-- Composition of cocontinuous direct images. The presheaf isomorphism is the conjugate
of the identity between the actual restriction functors; the fully faithful inclusion of
sheaves lifts it with an explicit inverse on morphisms, not a choice from an existence proof. -/
noncomputable def pushforwardCompIso :
    letI := isCocontinuous_comp u t J K (L := L)
    u.sheafPushforwardCocontinuous (Type w) J K ⋙
      t.sheafPushforwardCocontinuous (Type w) K L ≅
        (u ⋙ t).sheafPushforwardCocontinuous (Type w) J L := by
  letI := isCocontinuous_comp u t J K (L := L)
  let e : u.op.ran ⋙ t.op.ran ≅ (u ⋙ t).op.ran :=
    Adjunction.rightAdjointUniq
      ((t.op.ranAdjunction (Type w)).comp (u.op.ranAdjunction (Type w)))
      ((u ⋙ t).op.ranAdjunction (Type w))
  exact ((fullyFaithfulSheafToPresheaf L (Type w)).whiskeringRight
    (Sheaf J (Type w))).preimageIso
      (Functor.isoWhiskerLeft (sheafToPresheaf J (Type w)) e)

/-- Composition of the chosen cocontinuous inverse images, using precisely the direct-image
composition iso above and the existing adjunctions. -/
noncomputable def pullbackCompIso
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)] :
    letI := isCocontinuous_comp u t J K (L := L)
    (u ⋙ t).sheafPullbackCocontinuous (Type w) J L ≅
      t.sheafPullbackCocontinuous (Type w) K L ⋙
        u.sheafPullbackCocontinuous (Type w) J K := by
  letI := isCocontinuous_comp u t J K (L := L)
  exact (conjugateIsoEquiv
    ((t.sheafPullbackCocontinuousAdjunction K L).comp
      (u.sheafPullbackCocontinuousAdjunction J K))
    ((u ⋙ t).sheafPullbackCocontinuousAdjunction J L)).symm
      (pushforwardCompIso J K L u t)

end Composition

section HorizontalPasting

open scoped TwoSquare

variable {C₀ : Type u₁} {C₁ : Type u₂} {C₂ : Type u₃}
variable {D₀ : Type u₄} {D₁ : Type u₅} {D₂ : Type u₆}
variable [Category.{v₁} C₀] [Category.{v₂} C₁] [Category.{v₃} C₂]
variable [Category.{v₄} D₀] [Category.{v₅} D₁] [Category.{v₆} D₂]
variable (J₀ : GrothendieckTopology C₀) (J₁ : GrothendieckTopology C₁)
variable (J₂ : GrothendieckTopology C₂) (K₀ : GrothendieckTopology D₀)
variable (K₁ : GrothendieckTopology D₁) (K₂ : GrothendieckTopology D₂)
variable {u₀ : C₀ ⥤ D₀} {u₁ : C₁ ⥤ D₁} {u₂ : C₂ ⥤ D₂}
variable {v₀ : C₁ ⥤ C₀} {v₁ : D₁ ⥤ D₀} {v₂ : C₂ ⥤ C₁} {v₃ : D₂ ⥤ D₁}
variable [u₀.IsCocontinuous J₀ K₀] [u₁.IsCocontinuous J₁ K₁]
variable [u₂.IsCocontinuous J₂ K₂]
variable [v₀.IsContinuous J₁ J₀] [v₁.IsContinuous K₁ K₀]
variable [v₂.IsContinuous J₂ J₁] [v₃.IsContinuous K₂ K₁]
variable [∀ F : C₀ᵒᵖ ⥤ Type w, u₀.op.HasPointwiseRightKanExtension F]
variable [∀ F : C₁ᵒᵖ ⥤ Type w, u₁.op.HasPointwiseRightKanExtension F]
variable [∀ F : C₂ᵒᵖ ⥤ Type w, u₂.op.HasPointwiseRightKanExtension F]
variable [HasWeakSheafify J₀ (Type w)] [HasWeakSheafify J₁ (Type w)]
variable [HasWeakSheafify J₂ (Type w)]

/-- The mate of the pasted inverse-image comparisons is the pasted pair of the original
site comparisons. All associators are supplied by `TwoSquare.hComp` and `vComp`. This law
requires only continuity on the horizontal site functors, and no exactness or finality. -/
theorem comparison_hcomp (sq : CatCommSq v₀ u₁ u₀ v₁)
    (sq' : CatCommSq v₂ u₂ u₁ v₃) :
    (mateEquiv (u₀.sheafPullbackCocontinuousAdjunction J₀ K₀)
      (u₂.sheafPullbackCocontinuousAdjunction J₂ K₂)
      (inverseImageComparison J₁ J₀ K₁ K₀ sq ≫ₕ
        inverseImageComparison J₂ J₁ K₂ K₁ sq')).natTrans =
      (TwoSquare.vComp (comparison J₁ J₀ K₁ K₀ sq)
        (comparison J₂ J₁ K₂ K₁ sq')).natTrans :=
  mateEquiv_vcomp _ _ _ _ _

/-- Horizontal pasting for the comparison of the actual composite site square.
The continuous direct-image composition isos account for both boundary transports. -/
theorem comparison_hcomp_comp (sq : CatCommSq v₀ u₁ u₀ v₁)
    (sq' : CatCommSq v₂ u₂ u₁ v₃) :
    letI := Functor.isContinuous_comp v₂ v₀ J₂ J₁ J₀
    letI := Functor.isContinuous_comp v₃ v₁ K₂ K₁ K₀
    comparison J₂ J₀ K₂ K₀ (CatCommSq.hComp' sq' sq) =
      Functor.whiskerLeft _
          (Functor.sheafPushforwardContinuousComp v₃ v₁ (Type w) K₂ K₁ K₀).inv ≫
        (TwoSquare.vComp (comparison J₁ J₀ K₁ K₀ sq)
          (comparison J₂ J₁ K₂ K₁ sq')).natTrans ≫
        Functor.whiskerRight
          (Functor.sheafPushforwardContinuousComp v₂ v₀ (Type w) J₂ J₁ J₀).hom _ := sorry

end HorizontalPasting

section VerticalPasting

open scoped TwoSquare

variable {C₀ : Type u₁} {C₁ : Type u₂} {D₀ : Type u₃}
variable {D₁ : Type u₄} {E₀ : Type u₅} {E₁ : Type u₆}
variable [Category.{v₁} C₀] [Category.{v₂} C₁] [Category.{v₃} D₀]
variable [Category.{v₄} D₁] [Category.{v₅} E₀] [Category.{v₆} E₁]
variable (J₀ : GrothendieckTopology C₀) (J₁ : GrothendieckTopology C₁)
variable (K₀ : GrothendieckTopology D₀) (K₁ : GrothendieckTopology D₁)
variable (L₀ : GrothendieckTopology E₀) (L₁ : GrothendieckTopology E₁)
variable {u₀ : C₀ ⥤ D₀} {u₁ : C₁ ⥤ D₁} {t₀ : D₀ ⥤ E₀} {t₁ : D₁ ⥤ E₁}
variable {v₀ : C₁ ⥤ C₀} {v₁ : D₁ ⥤ D₀} {v₂ : E₁ ⥤ E₀}
variable [u₀.IsCocontinuous J₀ K₀] [u₁.IsCocontinuous J₁ K₁]
variable [t₀.IsCocontinuous K₀ L₀] [t₁.IsCocontinuous K₁ L₁]
variable [v₀.IsContinuous J₁ J₀] [v₁.IsContinuous K₁ K₀]
variable [v₂.IsContinuous L₁ L₀]
variable [∀ F : C₀ᵒᵖ ⥤ Type w, u₀.op.HasPointwiseRightKanExtension F]
variable [∀ F : C₁ᵒᵖ ⥤ Type w, u₁.op.HasPointwiseRightKanExtension F]
variable [∀ F : D₀ᵒᵖ ⥤ Type w, t₀.op.HasPointwiseRightKanExtension F]
variable [∀ F : D₁ᵒᵖ ⥤ Type w, t₁.op.HasPointwiseRightKanExtension F]
variable [HasWeakSheafify J₀ (Type w)] [HasWeakSheafify J₁ (Type w)]
variable [HasWeakSheafify K₀ (Type w)] [HasWeakSheafify K₁ (Type w)]

/-- Vertical pasting uses the composite of the original sheaf adjunctions, with the
right adjoints in reverse order. In particular it does not assume that the chosen right Kan
extension for a composite is definitionally the composite of chosen right Kan extensions. -/
theorem comparison_vcomp (sq : CatCommSq v₀ u₁ u₀ v₁)
    (sq' : CatCommSq v₁ t₁ t₀ v₂) :
    (mateEquiv
      ((t₀.sheafPullbackCocontinuousAdjunction K₀ L₀).comp
        (u₀.sheafPullbackCocontinuousAdjunction J₀ K₀))
      ((t₁.sheafPullbackCocontinuousAdjunction K₁ L₁).comp
        (u₁.sheafPullbackCocontinuousAdjunction J₁ K₁))
      (inverseImageComparison K₁ K₀ L₁ L₀ sq' ≫ᵥ
        inverseImageComparison J₁ J₀ K₁ K₀ sq)).natTrans =
      (TwoSquare.hComp (comparison J₁ J₀ K₁ K₀ sq)
        (comparison K₁ K₀ L₁ L₀ sq')).natTrans :=
  mateEquiv_hcomp _ _ _ _ _ _

/-- Vertical pasting for the comparison of the actual composite site square. Right Kan
extensions for the two composite functors are explicit hypotheses, and the boundary isos are
constructed from their actual adjunctions by `pushforwardCompIso`. -/
theorem comparison_vcomp_comp
    [∀ F : C₀ᵒᵖ ⥤ Type w, (u₀ ⋙ t₀).op.HasPointwiseRightKanExtension F]
    [∀ F : C₁ᵒᵖ ⥤ Type w, (u₁ ⋙ t₁).op.HasPointwiseRightKanExtension F]
    (sq : CatCommSq v₀ u₁ u₀ v₁) (sq' : CatCommSq v₁ t₁ t₀ v₂) :
    letI := isCocontinuous_comp u₀ t₀ J₀ K₀ (L := L₀)
    letI := isCocontinuous_comp u₁ t₁ J₁ K₁ (L := L₁)
    comparison J₁ J₀ L₁ L₀ (CatCommSq.vComp' sq sq') =
      Functor.whiskerRight (pushforwardCompIso J₀ K₀ L₀ u₀ t₀).inv _ ≫
        (TwoSquare.hComp (comparison J₁ J₀ K₁ K₀ sq)
          (comparison K₁ K₀ L₁ L₀ sq')).natTrans ≫
        Functor.whiskerLeft _ (pushforwardCompIso J₁ K₁ L₁ u₁ t₁).hom := sorry

end VerticalPasting

end BeckChevalley

end CatCommSq

end CategoryTheory
