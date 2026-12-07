module

public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image for category-of-elements localizations

This leaf gives a short, coefficient-independent name to restriction along the
category-of-elements projection.  More specialized exactness, injectivity, and cohomology
properties are layered on this owner in separate files.
-/

@[expose] public section

open CategoryTheory

universe u v w z

namespace CategoryTheory.Sheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Inverse image along the category-of-elements localization of `K`, with values in `A`. -/
@[stacks 07A0 "category-of-elements inverse image"]
abbrev inverseImage (K : Sheaf J (Type v)) (A : Type w) [Category.{z} A] :
    Sheaf J A ⥤ Sheaf (localizationTopology K) A :=
  (localizationProjection K).sheafPushforwardContinuous A (localizationTopology K) J

end CategoryTheory.Sheaf.Localization

namespace CategoryTheory

open Limits

noncomputable section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Localization at an arbitrary sheaf, expressed in the slice category.
The direct image is transported from the actual pointwise right Kan extension
on the category of elements. In an independent smaller coefficient universe
that Kan extension must be supplied; no local cartesian closedness is assumed. -/
def localizationAtSheaf (F : Sheaf J (Type v))
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (localizationProjection F).op.HasPointwiseRightKanExtension P] :
    LeftExactAdjunction (Over F) (Sheaf J (Type v)) where
  inverseImageFunctor := ⟨Over.star F, (inferInstance : PreservesFiniteLimits (Over.star F))⟩
  pushforward := (sheafCategoryOfElementsEquivOver F).inverse ⋙
    (localizationProjection F).sheafPushforwardCocontinuous
      (Type v) (localizationTopology F) J
  adjunction :=
    (((localizationProjection F).sheafAdjunctionCocontinuous
      (Type v) (localizationTopology F) J).comp
        (sheafCategoryOfElementsEquivOver F).toAdjunction).ofNatIsoLeft
      (sheafCategoryOfElementsInverseImageIsoStar F)

/-- The localization inverse image is the product with the localizing sheaf. -/
@[simp] theorem localizationAtSheaf_inverseImage (F : Sheaf J (Type v))
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (localizationProjection F).op.HasPointwiseRightKanExtension P] :
    (localizationAtSheaf F).inverseImage = Over.star F := rfl

/-- Stacks' small-site specialization: in a common universe containing the
site, every required right Kan extension exists as an ordinary limit. -/
def localizationAtSheafSmallSite {D : Type v} [Category.{v} D]
    {K : GrothendieckTopology D} (F : Sheaf K (Type v)) :
    LeftExactAdjunction (Over F) (Sheaf K (Type v)) :=
  localizationAtSheaf F

/-- The site-presented localization and slice localization have the same
inverse image under the category-of-elements equivalence. -/
def localizationAtSheafSmallSite_siteInverseImageIso
    {D : Type v} [Category.{v} D] {K : GrothendieckTopology D}
    (F : Sheaf K (Type v)) :
    (localizationMorphismOfTopoiIn F).inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor ≅
      (localizationAtSheafSmallSite F).inverseImage :=
  Functor.isoWhiskerRight
      (Functor.CocontinuousPullback.comparisonIso (localizationProjection F)
        (localizationTopology F) K)
      (sheafCategoryOfElementsEquivOver F).functor ≪≫
    sheafCategoryOfElementsInverseImageIsoStar F

end

end CategoryTheory
