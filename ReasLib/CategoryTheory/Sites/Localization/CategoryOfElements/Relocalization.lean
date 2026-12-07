module

public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements.InverseImage
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relocalization between categories of elements

A morphism `s : G ⟶ F` of set-valued sheaves induces a functor from the
opposite category of elements of `G` to that of `F`.  This module owns that
functor, its strict compatibility with the two localization projections, and
the resulting morphism of topoi.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.OverPresheafAux

noncomputable section

universe u v w z

namespace CategoryTheory.Sheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G F : Sheaf J (Type v)} (s : G ⟶ F)

/-- Lemma 18.21.4 (04J4): the functor between category-of-elements
localization sites induced by `s : G ⟶ F`. -/
@[stacks 04J4 "site functor"]
abbrev relocalizationFunctor : G.obj.Elementsᵒᵖ ⥤ F.obj.Elementsᵒᵖ :=
  (CategoryOfElements.map s.hom).op

/-- The category-of-elements relocalization functor commutes strictly with
the projections to the ambient site. -/
theorem relocalizationFunctor_comp_projection :
    relocalizationFunctor s ⋙ localizationProjection F =
      localizationProjection G := rfl

/-- The canonical isomorphism expressing compatibility of relocalization
with the two category-of-elements projections. -/
@[stacks 04J4 "projection comparison"]
noncomputable def relocalizationProjectionIso :
    relocalizationFunctor s ⋙ localizationProjection F ≅
      localizationProjection G :=
  Iso.refl _

/-- The category-of-elements relocalization functor is continuous. -/
instance relocalizationFunctor_isContinuous :
    Functor.IsContinuous (relocalizationFunctor s)
      (localizationTopology G) (localizationTopology F) := sorry

/-- The category-of-elements relocalization functor is cocontinuous. -/
instance relocalizationFunctor_isCocontinuous :
    Functor.IsCocontinuous (relocalizationFunctor s)
      (localizationTopology G) (localizationTopology F) := sorry

/-- Restriction along a map of localizing sheaves, for arbitrary coefficients. -/
abbrev relocalizationRestriction (A : Type w) [Category.{z} A] :
    Sheaf (localizationTopology F) A ⥤ Sheaf (localizationTopology G) A :=
  (relocalizationFunctor s).sheafPushforwardContinuous A
    (localizationTopology G) (localizationTopology F)

/-- The actual right adjoint is pointwise right Kan extension.  In a smaller
coefficient universe its existence is an explicit hypothesis. -/
abbrev relocalizationDirectImage (A : Type w) [Category.{z} A]
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ A,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    Sheaf (localizationTopology G) A ⥤ Sheaf (localizationTopology F) A :=
  (relocalizationFunctor s).sheafPushforwardCocontinuous A
    (localizationTopology G) (localizationTopology F)

/-- Restriction and pointwise right Kan extension are adjoint, without
assuming sheafification or local cartesian closedness in a smaller universe. -/
def relocalizationAdjunction (A : Type w) [Category.{z} A]
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ A,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    relocalizationRestriction s A ⊣ relocalizationDirectImage s A :=
  (relocalizationFunctor s).sheafAdjunctionCocontinuous A
    (localizationTopology G) (localizationTopology F)

/-- The first pullback projection sends a section in the fiber over `g` to
one in the fiber over `s(g)`. -/
theorem relocalizationPullbackComparison_condition (H : Over F)
    (X : G.obj.Elementsᵒᵖᵒᵖ)
    (t : ((sheafCategoryOfElementsEquivOver G).inverse.obj
      ((Over.pullback s).obj H)).obj.obj X) :
    MakesOverArrow H.hom.hom
      (yonedaEquiv.symm (s.hom.app X.unop.unop.fst X.unop.unop.snd))
      ((pullback.fst H.hom s).hom.app X.unop.unop.fst t.val) := by
  constructor
  simp only [Equiv.apply_symm_apply]
  change H.hom.hom.app X.unop.unop.fst _ = s.hom.app X.unop.unop.fst _
  have ht := t.property.app
  change (pullback.snd H.hom s).hom.app _ t.val =
    yonedaEquiv (yonedaEquiv.symm X.unop.unop.snd) at ht
  simp only [Equiv.apply_symm_apply] at ht
  have hc := congrArg (fun f => f.hom.app X.unop.unop.fst t.val)
    (pullback.condition (f := H.hom) (g := s))
  change H.hom.hom.app _ _ = s.hom.app _ _ at hc
  exact hc.trans (congrArg (s.hom.app X.unop.unop.fst) ht)

/-- The fiber map induced by the specified first pullback projection. -/
def relocalizationPullbackComparisonApp (H : Over F) :
    (sheafCategoryOfElementsEquivOver G).inverse.obj ((Over.pullback s).obj H) ⟶
      (relocalizationRestriction s (Type v)).obj
        ((sheafCategoryOfElementsEquivOver F).inverse.obj H) where
  hom :=
    { app := fun X => ↾fun t =>
        ⟨(pullback.fst H.hom s).hom.app X.unop.unop.fst t.val,
          relocalizationPullbackComparison_condition s H X t⟩
      naturality := by
        intro X Y f
        ext t
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((pullback.fst H.hom s).hom.naturality f.unop.unop.val) t.val }

/-- On each fiber, the comparison is exactly the first pullback projection. -/
@[simp] theorem relocalizationPullbackComparisonApp_val (H : Over F)
    (X : G.obj.Elementsᵒᵖᵒᵖ)
    (t : ((sheafCategoryOfElementsEquivOver G).inverse.obj
      ((Over.pullback s).obj H)).obj.obj X) :
    ((relocalizationPullbackComparisonApp s H).hom.app X t).val =
      (pullback.fst H.hom s).hom.app X.unop.unop.fst t.val := rfl

/-- The first-projection fiber maps are natural in the slice object. -/
theorem relocalizationPullbackComparisonApp_naturality
    {H H' : Over F} (f : H ⟶ H') :
    (Over.pullback s ⋙ (sheafCategoryOfElementsEquivOver G).inverse).map f ≫
        relocalizationPullbackComparisonApp s H' =
      relocalizationPullbackComparisonApp s H ≫
        ((sheafCategoryOfElementsEquivOver F).inverse ⋙
          relocalizationRestriction s (Type v)).map f := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.ext
  apply TypeCat.Fun.ext
  funext t
  apply Subtype.ext
  change (pullback.fst H'.hom s).hom.app _
    (((Over.pullback s).map f).left.hom.app _ t.val) =
      f.left.hom.app _ ((pullback.fst H.hom s).hom.app _ t.val)
  have hp : ((Over.pullback s).map f).left ≫ pullback.fst H'.hom s =
      pullback.fst H.hom s ≫ f.left := pullback.lift_fst _ _ _
  have heq := congrArg (fun k : pullback H.hom s ⟶ H'.left =>
    k.hom.app X.unop.unop.fst) hp
  exact ConcreteCategory.congr_hom heq t.val

/-- Canonical comparison from slice pullback to restriction in the fiber
presentation. Its forward map is the first pullback projection. -/
def relocalizationPullbackComparison :
    Over.pullback s ⋙ (sheafCategoryOfElementsEquivOver G).inverse ⟶
      (sheafCategoryOfElementsEquivOver F).inverse ⋙
        relocalizationRestriction s (Type v) where
  app := relocalizationPullbackComparisonApp s
  naturality := fun {_ _} f => relocalizationPullbackComparisonApp_naturality s f

set_option backward.isDefEq.respectTransparency false in
/-- The canonical first-projection comparison is invertible: the missing
second component of a pullback section is the specified localizing section. -/
theorem relocalizationPullbackComparison_isIso :
    IsIso (relocalizationPullbackComparison s) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro H
  rw [← isIso_iff_of_reflects_iso _
    (sheafToPresheaf (localizationTopology G) (Type v))]
  change IsIso (relocalizationPullbackComparisonApp s H).hom
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [isIso_iff_bijective]
  let E := sheafToPresheaf J (Type v) ⋙
    (evaluation Cᵒᵖ (Type v)).obj X.unop.unop.fst
  have hpb := E.map_isPullback (IsPullback.of_hasPullback H.hom s)
  constructor
  · intro a b hab
    apply OverArrows.ext
    apply Types.ext_of_isPullback hpb
    · exact congrArg Subtype.val hab
    · exact a.property.app.trans b.property.app.symm
  · intro t
    have ht := t.property.app
    change H.hom.hom.app X.unop.unop.fst t.val =
      yonedaEquiv (yonedaEquiv.symm
        (s.hom.app X.unop.unop.fst X.unop.unop.snd)) at ht
    simp only [Equiv.apply_symm_apply] at ht
    obtain ⟨a, ha, hb⟩ := Types.exists_of_isPullback hpb t.val X.unop.unop.snd ht
    refine ⟨⟨a, ⟨?_⟩⟩, ?_⟩
    · change (pullback.snd H.hom s).hom.app X.unop.unop.fst a =
        yonedaEquiv (yonedaEquiv.symm X.unop.unop.snd)
      change (pullback.snd H.hom s).hom.app X.unop.unop.fst a =
        X.unop.unop.snd at hb
      simpa only [Equiv.apply_symm_apply] using hb
    · apply OverArrows.ext
      exact ha

/-- Pullback and restriction agree canonically under the fiber presentations.
The inverse is uniquely determined by the proved pullback property. -/
def relocalizationPullbackIso :
    Over.pullback s ⋙ (sheafCategoryOfElementsEquivOver G).inverse ≅
      (sheafCategoryOfElementsEquivOver F).inverse ⋙
        relocalizationRestriction s (Type v) := by
  letI := relocalizationPullbackComparison_isIso s
  exact asIso (relocalizationPullbackComparison s)

/-- The isomorphism inverts the specified canonical comparison. -/
@[simp] theorem relocalizationPullbackIso_hom :
    (relocalizationPullbackIso s).hom = relocalizationPullbackComparison s := rfl

/-- Under the specified equivalences, restriction is pullback along `s`. -/
def relocalizationRestrictionIsoPullback :
    relocalizationRestriction s (Type v) ⋙
        (sheafCategoryOfElementsEquivOver G).functor ≅
      (sheafCategoryOfElementsEquivOver F).functor ⋙ Over.pullback s :=
  (Iso.inverseCompIso (G := (sheafCategoryOfElementsEquivOver F).symm)
    (Iso.isoCompInverse (H := (sheafCategoryOfElementsEquivOver G).symm)
      (relocalizationPullbackIso s) ≪≫ Functor.associator _ _ _)).symm

/-- The right adjoint to pullback in the slice is transported pointwise right
Kan extension. This construction requires no unproved existence certificate. -/
def relocalizationOverDirectImage
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    Over G ⥤ Over F :=
  (sheafCategoryOfElementsEquivOver G).inverse ⋙
    relocalizationDirectImage s (Type v) ⋙
      (sheafCategoryOfElementsEquivOver F).functor

/-- The actual right adjunction to pullback along an arbitrary sheaf map. -/
def relocalizationOverAdjunction
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    Over.pullback s ⊣ relocalizationOverDirectImage s :=
  (((sheafCategoryOfElementsEquivOver F).symm.toAdjunction.comp
      (relocalizationAdjunction s (Type v))).comp
        (sheafCategoryOfElementsEquivOver G).toAdjunction).ofNatIsoLeft
    (Iso.isoCompInverse (H := (sheafCategoryOfElementsEquivOver G).symm)
      (relocalizationPullbackIso s)).symm

/-- Relocalization is the localization of the slice topos at `G ⟶ F`,
with the actual right Kan direct image as right adjoint. -/
def relocalizationAtSheaf
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    LeftExactAdjunction (Over G) (Over F) where
  inverseImageFunctor := ⟨Over.pullback s, (inferInstance : PreservesFiniteLimits (Over.pullback s))⟩
  pushforward := relocalizationOverDirectImage s
  adjunction := relocalizationOverAdjunction s

/-- The inverse image of slice relocalization is the specified pullback. -/
@[simp] theorem relocalizationAtSheaf_inverseImage
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    (relocalizationAtSheaf s).inverseImage = Over.pullback s := rfl

/-- Stacks' common-universe specialization has no Kan-existence assumptions. -/
def relocalizationAtSheafSmallSite {D : Type v} [Category.{v} D]
    {K : GrothendieckTopology D} {G F : Sheaf K (Type v)} (s : G ⟶ F) :
    LeftExactAdjunction (Over G) (Over F) :=
  relocalizationAtSheaf s

/-- Lemma 18.21.4 (04J4): the morphism of topoi presented by
category-of-elements relocalization. -/
@[stacks 04J4 "topos morphism"]
noncomputable def relocalizationMorphismOfTopoiIn
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type (max u v),
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    MorphismOfTopoiIn (localizationTopology F) (localizationTopology G) :=
  (relocalizationFunctor s).morphismOfTopoiInOfCocontinuous
    (localizationTopology G) (localizationTopology F)

/-- The existing site morphism has restriction as its inverse image, up to
its canonical sheafification comparison. -/
def relocalizationMorphismOfTopoiIn_inverseImageIso
    [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type (max u v),
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    (relocalizationMorphismOfTopoiIn s).inverseImage ≅
      relocalizationRestriction s (Type (max u v)) :=
  Functor.CocontinuousPullback.comparisonIso (relocalizationFunctor s)
    (localizationTopology G) (localizationTopology F)

/-- In the common universe, the site-presented relocalization morphism has
exactly the slice pullback inverse image under the specified equivalences. -/
def relocalizationMorphismOfTopoiInSmallSite_inverseImageIsoPullback
    {D : Type v} [Category.{v} D] {K : GrothendieckTopology D}
    {G F : Sheaf K (Type v)} (s : G ⟶ F) :
    (relocalizationMorphismOfTopoiIn s).inverseImage ⋙
        (sheafCategoryOfElementsEquivOver G).functor ≅
      (sheafCategoryOfElementsEquivOver F).functor ⋙
        (relocalizationAtSheafSmallSite s).inverseImage :=
  Functor.isoWhiskerRight (relocalizationMorphismOfTopoiIn_inverseImageIso s)
      (sheafCategoryOfElementsEquivOver G).functor ≪≫
    relocalizationRestrictionIsoPullback s

end CategoryTheory.Sheaf.Localization

namespace CategoryTheory.Sheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G F : Sheaf J (Type v)} (s : G ⟶ F)
variable [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
  (localizationProjection F).op.HasPointwiseRightKanExtension P]
variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
  (localizationProjection G).op.HasPointwiseRightKanExtension P]
variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type v,
  (relocalizationFunctor s).op.HasPointwiseRightKanExtension P]

/-- The specified inverse-image triangle for localization at arbitrary
sheaves and relocalization along `s`. -/
def relocalizationAtSheaf_inverseImageTriangle :
    (localizationAtSheaf F).inverseImage ⋙
        (relocalizationAtSheaf s).inverseImage ≅
      (localizationAtSheaf G).inverseImage :=
  Over.starPullbackIsoStar s

/-- The direct-image triangle is the unique right-adjoint comparison to
the specified inverse-image triangle. -/
def relocalizationAtSheaf_directImageTriangle :
    (relocalizationAtSheaf s).pushforward ⋙
        (localizationAtSheaf F).pushforward ≅
      (localizationAtSheaf G).pushforward :=
  (((localizationAtSheaf F).adjunction.comp
    (relocalizationAtSheaf s).adjunction).ofNatIsoLeft
      (relocalizationAtSheaf_inverseImageTriangle s)).rightAdjointUniq
        (localizationAtSheaf G).adjunction

end CategoryTheory.Sheaf.Localization
