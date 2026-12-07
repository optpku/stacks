module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.Stability

/-!
# Inverse image along an enlargement of big sites

A fully faithful continuous functor of sites induces an inverse-image functor on slices. Representable sheaves are sent to the Yoneda
sheaf of the same object in the larger slice, and an algebraic space on the smaller
slice yields an algebraic space on `Over (u.obj X)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open Functor.relativelyRepresentable MorphismProperty Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u v uC uD

namespace AlgebraicGeometry.AlgebraicSpace

variable {C : Type uC} {D : Type uD} [Category.{v} C] [Category.{v} D]
variable (u : C ⥤ D) (X : C)

/-- The slice functor `Over X ⥤ Over (u.obj X)` induced by a functor of sites. -/
abbrev slicePost : Over X ⥤ Over (u.obj X) :=
  Over.post u

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [(slicePost u X).IsContinuous (J.over X) (K.over (u.obj X))]
variable [HasWeakSheafify (K.over (u.obj X)) (Type v)]
variable [∀ P : (Over X)ᵒᵖ ⥤ Type v, (slicePost u X).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost u X).sheafPullback (Type v) (J.over X) (K.over (u.obj X)))]

/-- The left Kan extension of `yoneda.obj U` along `(slicePost u X).op` is the Yoneda
presheaf of the image object. -/
def lanYonedaIso (U : Over X) :
    (slicePost u X).op.lan.obj (yoneda.obj U) ≅
      yoneda.obj ((slicePost u X).obj U) :=
  Functor.mapIso (slicePost u X).op.lan
      ((uliftYonedaIsoYoneda.{v} (C := Over X)).symm.app U) ≪≫
    ((Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{v} (slicePost u X)).app U).symm ≪≫
    (uliftYonedaIsoYoneda.{v} (C := Over (u.obj X))).app ((slicePost u X).obj U)

/-- Inverse image of sheaves of sets along the slice functor of a continuous functor of
sites, given by sheaf pullback on the slice categories. -/
abbrev ChangeOfSite.inverseImage :
    Sheaf (J.over X) (Type v) ⥤ Sheaf (K.over (u.obj X)) (Type v) :=
  (slicePost u X |>.morphismOfTopoiInOfContinuous (J.over X) (K.over (u.obj X)))⁻¹

/-- Slice inverse image is sheaf pullback along `slicePost u X`. -/
theorem inverseImage_eq_sheafPullback :
    ChangeOfSite.inverseImage u X J K =
      (slicePost u X).sheafPullback (Type v) (J.over X) (K.over (u.obj X)) := rfl

variable [J.Subcanonical] [K.Subcanonical]

/-- The comparison identifying the inverse image of a representable sheaf on `Over X` with
the Yoneda sheaf of the same object in the larger slice. -/
def inverseImageYonedaIso [u.Full] [u.Faithful] (U : Over X) :
    (ChangeOfSite.inverseImage u X J K).obj ((J.over X).yoneda.obj U) ≅
      (K.over (u.obj X)).yoneda.obj ((slicePost u X).obj U) :=
  (Functor.sheafPullbackConstruction.sheafPullbackIso
        (slicePost u X) (Type v) (J.over X) (K.over (u.obj X))).app
        ((J.over X).yoneda.obj U) ≪≫
      (presheafToSheaf (K.over (u.obj X)) (Type v)).mapIso
        (lanYonedaIso u X U) ≪≫
      (sheafificationIso
        ((K.over (u.obj X)).yoneda.obj ((slicePost u X).obj U))).symm

/-- The forward comparison map `f⁻¹ h_U ⟶ h'_U`. -/
def inverseImageYonedaHom [u.Full] [u.Faithful] (U : Over X) :
    (ChangeOfSite.inverseImage u X J K).obj ((J.over X).yoneda.obj U) ⟶
      (K.over (u.obj X)).yoneda.obj ((slicePost u X).obj U) :=
  (inverseImageYonedaIso u X J K U).hom

/-- The reverse comparison map `h'_U ⟶ f⁻¹ h_U`. -/
def inverseImageYonedaInv [u.Full] [u.Faithful] (U : Over X) :
    (K.over (u.obj X)).yoneda.obj ((slicePost u X).obj U) ⟶
      (ChangeOfSite.inverseImage u X J K).obj ((J.over X).yoneda.obj U) :=
  (inverseImageYonedaIso u X J K U).inv

/-- The forward comparison of `inverseImageYonedaIso` is `inverseImageYonedaHom`. -/
theorem inverseImageYonedaIso_hom [u.Full] [u.Faithful] (U : Over X) :
    (inverseImageYonedaIso u X J K U).hom = inverseImageYonedaHom u X J K U := rfl

/-- The forward comparison `f⁻¹ h_U ⟶ h'_U` is an isomorphism. -/
instance inverseImageYonedaHom_isIso [u.Full] [u.Faithful] (U : Over X) :
    IsIso (inverseImageYonedaHom u X J K U) :=
  Iso.isIso_hom (inverseImageYonedaIso u X J K U)

/-- The atlas morphism of a small-site sheaf, transported to the larger slice by
inverse image and the Yoneda comparison. -/
def inverseImageAtlasHom [u.Full] [u.Faithful] {U₀ : Over X}
    {F : Sheaf (J.over X) (Type v)}
    (p : yoneda.obj U₀ ⟶ F.obj) :
    yoneda.obj ((slicePost u X).obj U₀) ⟶ ((ChangeOfSite.inverseImage u X J K).obj F).obj :=
  ((inverseImageYonedaIso u X J K U₀).inv ≫
    (ChangeOfSite.inverseImage u X J K).map (Sheaf.homEquiv.symm p)).hom

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (X : C)
variable [J.Subcanonical]
variable [(slicePost ι X).IsContinuous (J.over X) (Scheme.fppfTopology.over (ι.obj X))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj X)) (Type u)]
variable [∀ P : (Over X)ᵒᵖ ⥤ Type u, (slicePost ι X).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι X).sheafPullback (Type u) (J.over X)
    (Scheme.fppfTopology.over (ι.obj X)))]
variable (F : Sheaf (J.over X) (Type u))

open Functor.relativelyRepresentable

/-- Inverse image along a fully faithful pullback-preserving enlargement of sites
preserves representability of the diagonal. -/
theorem inverseImage_representableDiagonal [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj)) :
    yoneda.relativelyRepresentable
      (Limits.diag ((ChangeOfSite.inverseImage ι X J Scheme.fppfTopology).obj F).obj) := sorry

/-- The inverse image of a representable atlas whose represented pullbacks are étale
is a representable étale morphism. -/
theorem inverseImageAtlasHom_etale [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ))) :
    (MorphismProperty.over (@Etale)).presheaf
      (inverseImageAtlasHom ι X J Scheme.fppfTopology p) := sorry

/-- An atlas with étale surjective represented pullbacks remains étale-locally
surjective after inverse image along an enlargement of sites. -/
theorem inverseImageAtlasHom_locallySurjective [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over (ι.obj X))
      (inverseImageAtlasHom ι X J Scheme.fppfTopology p) := sorry

/-- The algebraic space over `ι.obj X` obtained by inverse image of a sheaf that is an
algebraic space on the smaller site along a fully faithful continuous, pullback-preserving
enlargement of big sites. -/
def ofInverseImage [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj))
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    AlgebraicSpace (ι.obj X) :=
  ofFunctor ((ChangeOfSite.inverseImage ι X J Scheme.fppfTopology).obj F).obj
    ((ChangeOfSite.inverseImage ι X J Scheme.fppfTopology).obj F).property
    (inverseImage_representableDiagonal ι J X F hdiag)
    ⟨(slicePost ι X).obj U₀, inverseImageAtlasHom ι X J Scheme.fppfTopology p,
      inverseImageAtlasHom_etale ι J X F p hp hp_etale,
      inverseImageAtlasHom_locallySurjective ι J X F p hp hp_etale hp_surj⟩

/-- The functor of points of `ofInverseImage` is the underlying presheaf of the inverse
image sheaf. -/
@[simp]
theorem ofInverseImage_functorOfPoints [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj))
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    (ofInverseImage ι J X F hdiag p hp hp_etale hp_surj).functorOfPoints =
      ((ChangeOfSite.inverseImage ι X J Scheme.fppfTopology).obj F).obj := rfl

/-- The inverse image of an algebraic-space sheaf is an fppf sheaf on the larger slice. -/
theorem ofInverseImage_isSheaf [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj))
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over (ι.obj X))
      (ofInverseImage ι J X F hdiag p hp hp_etale hp_surj).functorOfPoints :=
  (ofInverseImage ι J X F hdiag p hp hp_etale hp_surj).isSheaf

/-- The diagonal of the inverse-image algebraic space is representable by schemes. -/
theorem ofInverseImage_representableDiagonal [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj))
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    yoneda.relativelyRepresentable
      (Limits.diag (ofInverseImage ι J X F hdiag p hp hp_etale hp_surj).functorOfPoints) :=
  (ofInverseImage ι J X F hdiag p hp hp_etale hp_surj).representableDiagonal

/-- The transported atlas of `ofInverseImage` is the image scheme of `U₀` with comparison
`inverseImageAtlasHom p`; it is representable étale and étale-locally surjective. -/
theorem ofInverseImage_exists_atlas [ι.Full] [ι.Faithful]
    [PreservesLimitsOfShape WalkingCospan ι]
    (hdiag : yoneda.relativelyRepresentable (Limits.diag F.obj))
    {U₀ : Over X} (p : yoneda.obj U₀ ⟶ F.obj)
    (hp : yoneda.relativelyRepresentable p)
    (hp_etale : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      (MorphismProperty.over (@Etale)) ((slicePost ι X).map (hp.snd ξ)))
    (hp_surj : ∀ {V : Over X} (ξ : yoneda.obj V ⟶ F.obj),
      Surjective ((slicePost ι X).map (hp.snd ξ)).left) :
    let U' : Over (ι.obj X) := (slicePost ι X).obj U₀
    let q : yoneda.obj U' ⟶ ((ChangeOfSite.inverseImage ι X J Scheme.fppfTopology).obj F).obj :=
      inverseImageAtlasHom ι X J Scheme.fppfTopology p
    (MorphismProperty.over (@Etale)).presheaf q ∧
      Presheaf.IsLocallySurjective (Scheme.etaleTopology.over (ι.obj X)) q :=
  ⟨inverseImageAtlasHom_etale ι J X F p hp hp_etale,
    inverseImageAtlasHom_locallySurjective ι J X F p hp hp_etale hp_surj⟩

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.ChosenBigFppfSite

/-- Inverse image along a scheme-compatible fully faithful enlargement of chosen big
fppf sites sends an algebraic-space sheaf to an algebraic-space sheaf. -/
theorem inverseImage_isAlgebraicSpace
    (𝒮 𝒯 : ChosenBigFppfSite.{u, v})
    (inclusion : 𝒮.carrier ⥤ 𝒯.carrier)
    (e : inclusion ⋙ 𝒯.toScheme ≅ 𝒮.toScheme) (S : 𝒮.carrier)
    [inclusion.Full] [inclusion.Faithful]
    [PreservesLimitsOfShape WalkingCospan inclusion]
    [(Over.post (X := S) inclusion).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasWeakSheafify (𝒯.bigTopology (inclusion.obj S)) (Type (max u v))]
    [∀ P : (Over S)ᵒᵖ ⥤ Type (max u v),
      (Over.post (X := S) inclusion).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    [HasPullbacks
      (Sheaf (𝒯.bigTopology (inclusion.obj S)) (Type (max u v)))]
    (F : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsAlgebraicSpace F] :
    IsAlgebraicSpace
      (((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))).obj F) := sorry

/-- A scheme-compatible inclusion preserves pullbacks, as detected by the
fully faithful scheme functor of the target presentation. -/
theorem inclusion_preservesPullbacks
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯) :
    PreservesLimitsOfShape WalkingCospan I.functor := by
  letI := 𝒯.fullyFaithful.full
  letI := 𝒯.fullyFaithful.faithful
  letI : PreservesLimitsOfShape WalkingCospan (I.functor ⋙ 𝒯.toScheme) :=
    I.over.symm ▸ 𝒮.spec.toScheme_preservesPullbacks
  exact preservesLimitsOfShape_of_reflects_of_preserves I.functor 𝒯.toScheme

/-- Covering compatibility of an actual inclusion supplies continuity on slices. -/
theorem inclusion_overPost_isContinuous
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier) :
    (Over.post (X := S) I.functor).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S)) := by
  letI := 𝒮.hasPullbacks
  letI := inclusion_preservesPullbacks I
  have hcover : CoverPreserving 𝒮.toGrothendieck 𝒯.toGrothendieck I.functor := by
    constructor
    rintro T R ⟨Q, hQ, hQR⟩
    refine ⟨Q.map I.functor, I.map_covering Q hQ, ?_⟩
    exact le_trans (Presieve.map_monotone (F := I.functor) hQR)
      (Presieve.map_le_functorPushforward I.functor R.arrows)
  letI : I.functor.PreservesOneHypercovers.{max u v}
      𝒮.toGrothendieck 𝒯.toGrothendieck :=
    Functor.PreservesOneHypercovers.of_coverPreserving hcover
  change (Over.post (X := S) I.functor).IsContinuous
    (𝒮.toGrothendieck.over S) (𝒯.toGrothendieck.over (I.functor.obj S))
  exact Functor.isContinuous_of_preservesOneHypercovers.{max u v} _ _ _

/-- The slice inclusion preserves pullbacks and the terminal object, hence
finite limits. This does not require terminal objects in the unsliced sites. -/
theorem inclusion_overPost_preservesFiniteLimits
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier) : PreservesFiniteLimits (Over.post (X := S) I.functor) := by
  letI := 𝒮.hasPullbacks
  letI := inclusion_preservesPullbacks I
  letI := Over.over_hasTerminal S
  letI : PreservesLimitsOfShape WalkingCospan (Over.post (X := S) I.functor) := by
    letI : PreservesLimitsOfShape WalkingCospan
        (Over.post (X := S) I.functor ⋙ Over.forget (I.functor.obj S)) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget S ⋙ I.functor))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget (I.functor.obj S))
  letI : PreservesLimit (Functor.empty.{0} (Over S)) (Over.post (X := S) I.functor) := by
    apply preservesLimit_of_preserves_limit_cone (Over.mkIdTerminal (X := S))
    refine (isLimitMapConeEmptyConeEquiv (Over.post (X := S) I.functor)
      (Over.mk (𝟙 S))).symm ?_
    exact (Over.mkIdTerminal (X := I.functor.obj S)).ofIso
      (Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ I.functor.map (𝟙 S) = 𝟙 _
        simp))
  letI := preservesLimitsOfShape_pempty_of_preservesTerminal (Over.post (X := S) I.functor)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- Flatness of the slice comparison follows from its finite-limit calculation. -/
theorem inclusion_overPost_representablyFlat
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier) : RepresentablyFlat (Over.post (X := S) I.functor) := by
  letI := 𝒮.hasPullbacks
  letI := Over.over_hasTerminal S
  letI : HasFiniteLimits (Over S) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI := inclusion_overPost_preservesFiniteLimits I S
  exact flat_of_preservesFiniteLimits _

/-- The inverse image for an actual containment of chosen big fppf sites.
Continuity is proved from the inclusion, and Kan extensions are supplied by
colimits of types in `Type (max u v)`. No comparison functor is selected from
the proposition `IsContainedIn`. -/
abbrev inverseImageOfInclusion
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier)
    [HasWeakSheafify (𝒯.bigTopology (I.functor.obj S)) (Type (max u v))] :
    Sheaf (𝒮.bigTopology S) (Type (max u v)) ⥤
      Sheaf (𝒯.bigTopology (I.functor.obj S)) (Type (max u v)) :=
  letI : (Over.post (X := S) I.functor).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S)) := inclusion_overPost_isContinuous I S
  (Over.post (X := S) I.functor).sheafPullback (Type (max u v))
    (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S))

/-- The inverse image of an actual site inclusion preserves finite limits.
The slice comparison is representably flat, so its presheaf left Kan
extension is left exact; the type-valued sheafification is left exact too. -/
theorem inverseImageOfInclusion_preservesFiniteLimits
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier)
    [HasWeakSheafify (𝒯.bigTopology (I.functor.obj S)) (Type (max u v))] :
    PreservesFiniteLimits (inverseImageOfInclusion I S) := by
  letI : (Over.post (X := S) I.functor).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S)) := inclusion_overPost_isContinuous I S
  letI := inclusion_overPost_representablyFlat I S
  change PreservesFiniteLimits
    ((Over.post (X := S) I.functor).sheafPullback (Type (max u v))
      (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S)))
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- Stacks, Tag 03FP (2): an actual site inclusion supplies the comparison
functor, continuity, and exactness needed by the generic algebraic-space
transport theorem. The underlying scheme is unchanged by `I.over`. -/
theorem inverseImageOfInclusion_isAlgebraicSpace
    {𝒮 𝒯 : ChosenBigFppfSite.{u, v}} (I : ChosenBigSite.Inclusion 𝒮 𝒯)
    (S : 𝒮.carrier)
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasWeakSheafify (𝒯.bigTopology (I.functor.obj S)) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    [HasPullbacks (Sheaf (𝒯.bigTopology (I.functor.obj S)) (Type (max u v)))]
    (F : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsAlgebraicSpace F] :
    IsAlgebraicSpace ((inverseImageOfInclusion I S).obj F) := by
  letI := I.fullyFaithful.full
  letI := I.fullyFaithful.faithful
  letI := inclusion_preservesPullbacks I
  letI : (Over.post (X := S) I.functor).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S)) := inclusion_overPost_isContinuous I S
  letI : PreservesFiniteLimits
      ((Over.post (X := S) I.functor).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (I.functor.obj S))) :=
    inverseImageOfInclusion_preservesFiniteLimits I S
  exact inverseImage_isAlgebraicSpace 𝒮 𝒯 I.functor (eqToIso I.over) S F


end AlgebraicGeometry.ChosenBigFppfSite


namespace AlgebraicGeometry.ChosenBigFppfSite

/-- The actual inclusion into the full presentation. Its covering compatibility
comes from the chosen presentation, not from its seed objects. -/
def toFullInclusion (𝒮 : ChosenBigFppfSite.{u, uC}) :
    ChosenBigSite.Inclusion 𝒮 full.{u} where
  functor := 𝒮.toScheme
  over := rfl
  map_covering R hR := by
    obtain ⟨𝒰, h𝒰⟩ := 𝒮.spec.covering_exists_cover hR
    exact ⟨𝒰, h𝒰⟩

/-- Inclusion of the slice of the given chosen site into all schemes over its
base. This uses the actual scheme functor. -/
abbrev toFullOver (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier) :=
  Over.post (X := S) 𝒮.toScheme

/-- The chosen topology sends covering sieves to fppf covering sieves. -/
theorem toScheme_coverPreserving (𝒮 : ChosenBigFppfSite.{u, uC}) :
    CoverPreserving 𝒮.toGrothendieck Scheme.fppfTopology 𝒮.toScheme := by
  constructor
  intro U R hR
  obtain ⟨Q, hQ, hQR⟩ := hR
  obtain ⟨𝒰, h𝒰⟩ := 𝒮.spec.covering_exists_cover hQ
  apply Scheme.fppfTopology.superset_covering _
    (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀)
  change Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ≤ _
  rw [← h𝒰]
  calc
    Sieve.generate (Q.map 𝒮.toScheme) ≤
        Sieve.generate (R.arrows.map 𝒮.toScheme) :=
      Sieve.generate_mono (Presieve.map_monotone hQR)
    _ = R.functorPushforward 𝒮.toScheme := by
      rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_sieve]

/-- Restriction along the actual slice inclusion preserves fppf sheaves. -/
theorem toFullOver_isContinuous (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier) :
    (toFullOver 𝒮 S).IsContinuous (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) := by
  letI := 𝒮.hasPullbacks
  letI := 𝒮.spec.toScheme_preservesPullbacks
  letI : 𝒮.toScheme.PreservesOneHypercovers.{max u uC}
      𝒮.toGrothendieck Scheme.fppfTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving (toScheme_coverPreserving 𝒮)
  change (Over.post (X := S) 𝒮.toScheme).IsContinuous (𝒮.toGrothendieck.over S) _
  exact Functor.isContinuous_of_preservesOneHypercovers.{max u uC} _ _ _

/-- The refinement law, rather than a bound on every ambient cover source,
supplies cocontinuity of the actual scheme inclusion. -/
theorem toScheme_isCocontinuous (𝒮 : ChosenBigFppfSite.{u, uC}) :
    𝒮.toScheme.IsCocontinuous 𝒮.toGrothendieck Scheme.fppfTopology := by
  letI : Scheme.fppfPrecoverage.HasIsos :=
    ⟨fun f ↦ f.singleton_mem_fppfPrecoverage⟩
  constructor
  intro U R hR
  obtain ⟨Q, hQ, hQR⟩ :=
    Scheme.fppfPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hR
  letI : Scheme.JointlySurjective Scheme.fppfPrecoverage := by
    unfold Scheme.fppfPrecoverage
    infer_instance
  obtain ⟨𝒰₀, hQ₀⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hQ
  let 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (𝒮.toScheme.obj U) :=
    Scheme.Cover.ulift 𝒰₀
  obtain ⟨𝒱, h𝒱, ⟨φ⟩⟩ := 𝒮.spec.covering_exists_refinement 𝒰
  refine ⟨𝒱.toPresieve, h𝒱, ?_⟩
  rintro V f ⟨i⟩
  change R (𝒮.toScheme.map (𝒱.obj i).hom)
  have hi : R (𝒰.f (φ.f i)) := by
    apply hQR
    rw [hQ₀]
    exact Presieve.ofArrows.mk (Scheme.Cover.idx 𝒰₀ (φ.f i))
  have hw := Over.w (φ.φ i)
  change (φ.φ i).left ≫ 𝒰.f (φ.f i) =
    𝒮.toScheme.map (𝒱.obj i).hom at hw
  rw [← hw]
  exact R.downward_closed hi _

/-- Ambient fppf covers of a represented slice object lift to chosen covers. -/
theorem toFullOver_isCocontinuous (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier) :
    (toFullOver 𝒮 S).IsCocontinuous (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) := by
  letI := toScheme_isCocontinuous 𝒮
  change (Over.post (X := S) 𝒮.toScheme).IsCocontinuous (𝒮.toGrothendieck.over S) _
  infer_instance

/-- Restrict a map from a represented image scheme to the chosen Yoneda
presheaf. On a chosen arrow `f`, this evaluates the original map at the
scheme arrow obtained by applying the actual inclusion to `f`. -/
def restrictRepresentableHom (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier)
    {U : Over S} {P : (Over (𝒮.toScheme.obj S))ᵒᵖ ⥤ Type u}
    (p : yoneda.obj ((toFullOver 𝒮 S).obj U) ⟶ P) :
    yoneda.obj U ⟶ (toFullOver 𝒮 S).op ⋙ P :=
  yonedaEquiv.symm (p.app (Opposite.op ((toFullOver 𝒮 S).obj U)) (𝟙 _))

@[simp]
theorem restrictRepresentableHom_app_id (𝒮 : ChosenBigFppfSite.{u, uC})
    (S : 𝒮.carrier) {U : Over S}
    {P : (Over (𝒮.toScheme.obj S))ᵒᵖ ⥤ Type u}
    (p : yoneda.obj ((toFullOver 𝒮 S).obj U) ⟶ P) :
    (restrictRepresentableHom 𝒮 S p).app (Opposite.op U) (𝟙 U) =
      p.app (Opposite.op ((toFullOver 𝒮 S).obj U)) (𝟙 _) := by
  change ((toFullOver 𝒮 S).op ⋙ P).map (𝟙 (Opposite.op U)) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

variable (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier)
variable [Small.{u} 𝒮.carrier]

/-- The actual slice inclusion admits Kan extensions in the point universe:
the comma categories are small in that universe. -/
instance toFullOver_hasPointwiseLeftKanExtension (F : (Over S)ᵒᵖ ⥤ Type u) :
    (toFullOver 𝒮 S).op.HasPointwiseLeftKanExtension F := fun T ↦ by
  letI : Small.{u} (Over S) := by
    unfold Over
    infer_instance
  letI : Small.{u} (Over S)ᵒᵖ := Opposite.small
  letI := HasColimitsOfShape.of_small.{u, u} (Type u)
    (CostructuredArrow (toFullOver 𝒮 S).op T)
  infer_instance

instance toFullOver_hasLeftKanExtension :
    ∀ F : (Over S)ᵒᵖ ⥤ Type u, (toFullOver 𝒮 S).op.HasLeftKanExtension F :=
  fun _ ↦ inferInstance

variable [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]

/-- Extension of a presheaf from the chosen slice, by left Kan extension and
fppf sheafification. The smallness bound keeps values in `Type u`, as required
by the shared functor-of-points model. No sheaf on the full site is an input. -/
def toFullSheaf : ((Over S)ᵒᵖ ⥤ Type u) ⥤
    Sheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u) :=
  (toFullOver 𝒮 S).op.lan ⋙
    presheafToSheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)

/-- The specified comparison of the original presheaf with the restriction of
its extension: the Kan unit followed by the sheafification map. -/
def toFullUnit (F : (Over S)ᵒᵖ ⥤ Type u) :
    F ⟶ (toFullOver 𝒮 S).op ⋙ ((toFullSheaf 𝒮 S).obj F).obj :=
  ((toFullOver 𝒮 S).op.lanAdjunction (Type u)).unit.app F ≫
    Functor.whiskerLeft (toFullOver 𝒮 S).op
      (toSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S))
        ((toFullOver 𝒮 S).op.lan.obj F))

/-- The specified unit is natural in the original presheaf, in particular
for both endpoint maps of a source-site groupoid. -/
theorem toFullUnit_naturality {F G : (Over S)ᵒᵖ ⥤ Type u} (f : F ⟶ G) :
    f ≫ toFullUnit 𝒮 S G = toFullUnit 𝒮 S F ≫
      Functor.whiskerLeft (toFullOver 𝒮 S).op ((toFullSheaf 𝒮 S).map f).hom :=
  (((toFullOver 𝒮 S).op.lanAdjunction (Type u)).comp
    (sheafificationAdjunction
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u))).unit.naturality f

/-- The forward comparison from extension of a restricted presheaf to its
full-site sheafification. We retain this direction without selecting an
inverse from an unproved invertibility claim. -/
def toFullCounit (P : (Over (𝒮.toScheme.obj S))ᵒᵖ ⥤ Type u) :
    (toFullSheaf 𝒮 S).obj ((toFullOver 𝒮 S).op ⋙ P) ⟶
      (presheafToSheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)).obj P :=
  (presheafToSheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)).map
    (((toFullOver 𝒮 S).op.lanAdjunction (Type u)).counit.app P)

/-- Transport of a chosen-site atlas map by applying the specified unit to
its Yoneda section. This is an explicit section formula, without choosing an
inverse to any sheaf comparison. -/
def toFullAtlasHom {U : Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (p : yoneda.obj U ⟶ F) :
    yoneda.obj ((toFullOver 𝒮 S).obj U) ⟶ ((toFullSheaf 𝒮 S).obj F).obj :=
  yonedaEquiv.symm ((toFullUnit 𝒮 S F).app (Opposite.op U) (yonedaEquiv p))

/-- The transported atlas sends a scheme arrow to the restriction of its
specified unit section. -/
@[simp]
theorem toFullAtlasHom_app {U : Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (p : yoneda.obj U ⟶ F) (T : Over (𝒮.toScheme.obj S))
    (f : T ⟶ (toFullOver 𝒮 S).obj U) :
    (toFullAtlasHom 𝒮 S p).app (Opposite.op T) f =
      ((toFullSheaf 𝒮 S).obj F).obj.map f.op
        ((toFullUnit 𝒮 S F).app (Opposite.op U) (yonedaEquiv p)) := rfl

/-- Restriction of the transported atlas is the original atlas followed by
the specified recovery unit. -/
@[simp]
theorem restrictRepresentableHom_toFullAtlasHom {U : Over S}
    {F : (Over S)ᵒᵖ ⥤ Type u} (p : yoneda.obj U ⟶ F) :
    restrictRepresentableHom 𝒮 S (toFullAtlasHom 𝒮 S p) =
      p ≫ toFullUnit 𝒮 S F := by
  apply yonedaEquiv.injective
  change (restrictRepresentableHom 𝒮 S (toFullAtlasHom 𝒮 S p)).app
    (Opposite.op U) (𝟙 U) = _
  rw [restrictRepresentableHom_app_id]
  change (((toFullSheaf 𝒮 S).obj F).obj.map (𝟙 _)) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Restriction of the specified extension recovers a chosen-site sheaf.
Full faithfulness makes the Kan unit invertible. Cocontinuity makes
restriction commute with sheafification, and the restricted Kan extension
is already a sheaf. No density assertion about the full site is used. -/
theorem toFullUnit_isIso (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (𝒮.bigTopology S) F) :
    IsIso (toFullUnit 𝒮 S F) := by
  letI := 𝒮.fullyFaithful.full
  letI := 𝒮.fullyFaithful.faithful
  letI := toFullOver_isContinuous 𝒮 S
  letI := toFullOver_isCocontinuous 𝒮 S
  letI : Small.{u} (Over S) := by
    unfold Over
    infer_instance
  letI : HasSheafify (𝒮.bigTopology S) (Type u) :=
    hasSheafifyEssentiallySmallSite (𝒮.bigTopology S) (Type u)
  letI : ∀ P : (Over S)ᵒᵖ ⥤ Type u,
      (toFullOver 𝒮 S).op.HasPointwiseRightKanExtension P := fun P T ↦ by
    letI := HasLimitsOfShape.of_small.{u, u} (Type u)
      (StructuredArrow T (toFullOver 𝒮 S).op)
    infer_instance
  let P := (toFullOver 𝒮 S).op.lan.obj F
  have hP : Presheaf.IsSheaf (𝒮.bigTopology S) ((toFullOver 𝒮 S).op ⋙ P) :=
    (Presheaf.isSheaf_of_iso_iff
      (asIso (((toFullOver 𝒮 S).op.lanAdjunction (Type u)).unit.app F))).mp hF
  letI := isIso_toSheafify (𝒮.bigTopology S) hP
  have h : IsIso (Functor.whiskerLeft (toFullOver 𝒮 S).op
      (toSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) P)) := by
    let e := (sheafToPresheaf (𝒮.bigTopology S) (Type u)).mapIso
      (((toFullOver 𝒮 S).pushforwardContinuousSheafificationCompatibility
        (Type u) (𝒮.bigTopology S)
        (Scheme.fppfTopology.over (𝒮.toScheme.obj S))).app P)
    letI : IsIso e.hom := Iso.isIso_hom e
    rw [← Functor.toSheafify_pullbackSheafificationCompatibility
      (toFullOver 𝒮 S) (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) P]
    exact inferInstanceAs (IsIso (toSheafify (𝒮.bigTopology S)
      ((toFullOver 𝒮 S).op ⋙ P) ≫ e.hom))
  unfold toFullUnit
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso
      (((toFullOver 𝒮 S).op.lanAdjunction (Type u)).unit.app F))) h

/-- A chosen-site sheaf is recovered locally bijectively by restriction of
its specified extension. -/
theorem toFullUnit_isLocallyBijective (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (𝒮.bigTopology S) F) :
    Presheaf.IsLocallyInjective (𝒮.bigTopology S) (toFullUnit 𝒮 S F) ∧
      Presheaf.IsLocallySurjective (𝒮.bigTopology S) (toFullUnit 𝒮 S F) := by
  letI := toFullUnit_isIso 𝒮 S F hF
  exact ⟨inferInstance, inferInstance⟩

/-- Recovery with the specified unit as its forward map. The inverse is
obtained only after proving that this very unit is invertible. -/
def toFullRecoveryIso (F : Sheaf (𝒮.bigTopology S) (Type u)) :
    F.obj ≅ (toFullOver 𝒮 S).op ⋙ ((toFullSheaf 𝒮 S).obj F.obj).obj :=
  letI := toFullUnit_isIso 𝒮 S F.obj F.property
  asIso (toFullUnit 𝒮 S F.obj)

@[simp]
theorem toFullRecoveryIso_hom (F : Sheaf (𝒮.bigTopology S) (Type u)) :
    (toFullRecoveryIso 𝒮 S F).hom = toFullUnit 𝒮 S F.obj := rfl

/-- The inverse recovery map also commutes with every specified atlas. -/
@[simp]
theorem toFullRecoveryIso_atlas (F : Sheaf (𝒮.bigTopology S) (Type u))
    {U : Over S} (p : yoneda.obj U ⟶ F.obj) :
    restrictRepresentableHom 𝒮 S (toFullAtlasHom 𝒮 S p) ≫
      (toFullRecoveryIso 𝒮 S F).inv = p := by
  rw [restrictRepresentableHom_toFullAtlasHom, Category.assoc,
    ← toFullRecoveryIso_hom 𝒮 S F, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.ChosenBigFppfSite


namespace AlgebraicGeometry.AlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

/-- An algebraic space on a contained big site, given as a sheaf on `J.over S` with representable
diagonal and a representable étale locally surjective atlas in the sense of
`AlgebraicSpace.ofInverseImage`. -/
structure OnSlice where
  /-- The underlying sheaf on the smaller slice. -/
  sheaf : Sheaf (J.over S) (Type u)
  /-- The diagonal of the sheaf is representable by schemes. -/
  representableDiagonal : yoneda.relativelyRepresentable (Limits.diag sheaf.obj)
  /-- A scheme over `S` presenting an étale atlas. -/
  atlasScheme : Over S
  /-- The atlas morphism from the representing scheme. -/
  atlas : yoneda.obj atlasScheme ⟶ sheaf.obj
  /-- The atlas is representable by schemes. -/
  atlas_representable : yoneda.relativelyRepresentable atlas
  /-- After inclusion into the large slice, the atlas is étale. -/
  atlas_etale : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ sheaf.obj),
    (MorphismProperty.over (@Etale)) ((slicePost ι S).map (atlas_representable.snd ξ))
  /-- After inclusion into the large slice, the atlas is étale-locally surjective. -/
  atlas_surjective : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ sheaf.obj),
    Surjective ((slicePost ι S).map (atlas_representable.snd ξ)).left

/-- The algebraic space over `ι.obj S` obtained by inverse image of an algebraic-space sheaf on
the contained site. -/
def OnSlice.toAlgebraicSpace (F : OnSlice ι J S) : AlgebraicSpace (ι.obj S) :=
  ofInverseImage ι J S F.sheaf F.representableDiagonal F.atlas F.atlas_representable
    F.atlas_etale F.atlas_surjective

/-- A representable sheaf `yoneda.obj T` on the contained slice, viewed as an algebraic space
on that site with identity atlas. -/
def OnSlice.ofYoneda (T : Over S) : OnSlice ι J S where
  sheaf := (J.over S).yoneda.obj T
  representableDiagonal := sorry
  atlasScheme := T
  atlas := 𝟙 (yoneda.obj T)
  atlas_representable := sorry
  atlas_etale := sorry
  atlas_surjective := sorry

/-- The functor of points of `OnSlice.toAlgebraicSpace F` is the underlying presheaf of the
sheaf inverse image of `F`. -/
theorem OnSlice.toAlgebraicSpace_functorOfPoints (F : OnSlice ι J S) :
    (F.toAlgebraicSpace).functorOfPoints =
      ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).obj F.sheaf).obj := rfl

/-- A section of a contained-site algebraic space over `T`, viewed as a point of its inverse
image over the included scheme `slicePost.obj T`. -/
def OnSlice.sectionPoint (F : OnSlice ι J S) (T : Over S) (x : F.sheaf.obj.obj (op T)) :
    ofOver ((slicePost ι S).obj T) ⟶ F.toAlgebraicSpace :=
  inverseImageAtlasHom ι S J Scheme.fppfTopology (CategoryTheory.yonedaEquiv.symm x)

/-- The underlying presheaf morphism of `OnSlice.sectionPoint` is `inverseImageAtlasHom` of the
Yoneda morphism of the given section. -/
theorem OnSlice.sectionPoint_hom (F : OnSlice ι J S) (T : Over S)
    (x : F.sheaf.obj.obj (op T)) :
    OnSlice.sectionPoint ι J S F T x =
      inverseImageAtlasHom ι S J Scheme.fppfTopology
        (CategoryTheory.yonedaEquiv.symm x) := rfl

/-- Inverse image of a morphism of algebraic-space sheaves on the contained site. -/
def inverseImageHom {F G : OnSlice ι J S} (f : F.sheaf ⟶ G.sheaf) :
    F.toAlgebraicSpace ⟶ G.toAlgebraicSpace :=
  ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map f).hom

/-- Inverse image of an object of `Over` in algebraic-space sheaves. -/
def inverseImageOver (B U : OnSlice ι J S) (f : U.sheaf ⟶ B.sheaf) :
    Over (B.toAlgebraicSpace) :=
  Over.mk (inverseImageHom ι J S f)

/-- Inverse image of a morphism over a base algebraic-space sheaf. -/
def inverseImageOverHom (B U V : OnSlice ι J S)
    (uHom : U.sheaf ⟶ B.sheaf) (vHom : V.sheaf ⟶ B.sheaf)
    (f : U.sheaf ⟶ V.sheaf) (hf : f ≫ vHom = uHom) :
    inverseImageOver ι J S B U uHom ⟶ inverseImageOver ι J S B V vHom :=
  Over.homMk (inverseImageHom ι J S f) (by
    change (((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map f).hom ≫
      ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map vHom).hom) =
        ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map uHom).hom
    exact congrArg (fun k ↦ k.hom)
      (((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map_comp f vHom).symm.trans
        (congrArg (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map hf)))

/-- Sheaf inverse image preserves fibre products of morphisms of algebraic-space sheaves. -/
def inverseImage_pullbackIso {U R : OnSlice ι J S} (s t : R.sheaf ⟶ U.sheaf) :
    (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).obj (pullback s t) ≅
      pullback ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map s)
        ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map t) :=
  PreservesPullback.iso (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology) s t

/-- Inverse image of a composition morphism as a sheaf morphism, transported along the
preserved fibre product. -/
def inverseImageCompHom {U R : OnSlice ι J S} {s t : R.sheaf ⟶ U.sheaf}
    (c : pullback s t ⟶ R.sheaf) :
    pullback ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map s)
        ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map t) ⟶
      (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).obj R.sheaf :=
  (inverseImage_pullbackIso ι J S s t).inv ≫
    (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map c

/-- The underlying presheaf of the sheaf fibre product of inverse images is the fibre product
of the underlying inverse-image morphisms. -/
def inverseImagePullback_presheafIso {U R : OnSlice ι J S} (s t : R.sheaf ⟶ U.sheaf) :
    (pullback ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map s)
        ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map t)).obj ≅
      pullback (inverseImageHom ι J S s) (inverseImageHom ι J S t) :=
  PreservesPullback.iso
    (sheafToPresheaf (Scheme.fppfTopology.over (ι.obj S)) (Type u))
    ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map s)
    ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map t)

/-- Inverse image of composition as a morphism of algebraic spaces, using the
canonical comparison for the composite inverse-image presheaf functor. -/
def inverseImageCompHom_algebraic {U R : OnSlice ι J S} {s t : R.sheaf ⟶ U.sheaf}
    (c : pullback s t ⟶ R.sheaf) :
    pullback (inverseImageHom ι J S s) (inverseImageHom ι J S t) ⟶ R.toAlgebraicSpace :=
  let F := ChangeOfSite.inverseImage ι S J Scheme.fppfTopology ⋙
    sheafToPresheaf (Scheme.fppfTopology.over (ι.obj S)) (Type u)
  (pullback.lift
      (pullback.fst (inverseImageHom ι J S s) (inverseImageHom ι J S t) :
        (pullback (inverseImageHom ι J S s) (inverseImageHom ι J S t)).functorOfPoints ⟶
          R.toAlgebraicSpace.functorOfPoints)
      (pullback.snd (inverseImageHom ι J S s) (inverseImageHom ι J S t) :
        (pullback (inverseImageHom ι J S s) (inverseImageHom ι J S t)).functorOfPoints ⟶
          R.toAlgebraicSpace.functorOfPoints)
      (pullback.condition (f := inverseImageHom ι J S s) (g := inverseImageHom ι J S t)) ≫
    (PreservesPullback.iso F s t).inv ≫ F.map c :
      (pullback (inverseImageHom ι J S s) (inverseImageHom ι J S t)).functorOfPoints ⟶
        R.toAlgebraicSpace.functorOfPoints)

/-- A base-compatible composition remains base-compatible after inverse image. -/
theorem inverseImageCompHom_algebraic_over {B U R : OnSlice ι J S}
    {s t : R.sheaf ⟶ U.sheaf} (c : pullback s t ⟶ R.sheaf)
    (rHom : R.sheaf ⟶ B.sheaf)
    (hc : c ≫ rHom = pullback.fst s t ≫ rHom) :
    inverseImageCompHom_algebraic ι J S c ≫ inverseImageHom ι J S rHom =
      pullback.fst (inverseImageHom ι J S s) (inverseImageHom ι J S t) ≫
        inverseImageHom ι J S rHom := by
  let F := ChangeOfSite.inverseImage ι S J Scheme.fppfTopology ⋙
    sheafToPresheaf (Scheme.fppfTopology.over (ι.obj S)) (Type u)
  unfold inverseImageCompHom_algebraic
  change (_ ≫ (PreservesPullback.iso F s t).inv ≫ F.map c) ≫ F.map rHom = _
  rw [Category.assoc, Category.assoc, ← F.map_comp, hc, F.map_comp,
    ← Category.assoc (PreservesPullback.iso F s t).inv,
    PreservesPullback.iso_inv_fst, ← Category.assoc]
  erw [pullback.lift_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image of composition over a base. The source and target maps must
be over the base, and composition must respect the induced pullback structure. -/
def inverseImageOverComp (B U R : OnSlice ι J S)
    (uHom : U.sheaf ⟶ B.sheaf) (rHom : R.sheaf ⟶ B.sheaf)
    (s t : R.sheaf ⟶ U.sheaf) (c : pullback s t ⟶ R.sheaf)
    (hs : s ≫ uHom = rHom) (ht : t ≫ uHom = rHom)
    (hc : c ≫ rHom = pullback.fst s t ≫ rHom) :
    pullback (inverseImageOverHom ι J S B R U rHom uHom s hs)
      (inverseImageOverHom ι J S B R U rHom uHom t ht) ⟶
      inverseImageOver ι J S B R rHom :=
  Over.homMk
    ((PreservesPullback.iso (Over.forget B.toAlgebraicSpace)
        (inverseImageOverHom ι J S B R U rHom uHom s hs)
        (inverseImageOverHom ι J S B R U rHom uHom t ht)).hom ≫
      inverseImageCompHom_algebraic ι J S c)
    (by
      change (_ ≫ inverseImageCompHom_algebraic ι J S c) ≫
        inverseImageHom ι J S rHom = _
      rw [Category.assoc, inverseImageCompHom_algebraic_over ι J S c rHom hc,
        ← Category.assoc]
      erw [PreservesPullback.iso_hom_fst]
      exact Over.w (pullback.fst
        (inverseImageOverHom ι J S B R U rHom uHom s hs)
        (inverseImageOverHom ι J S B R U rHom uHom t ht)))

end AlgebraicGeometry.AlgebraicSpace


namespace AlgebraicGeometry.ChosenBigFppfSite

/-- The actual chosen slice is subcanonical: its fully faithful inclusion is
continuous and the ambient fppf topology is subcanonical. -/
theorem toFullOver_subcanonical (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier) :
    (𝒮.bigTopology S).Subcanonical := by
  letI := 𝒮.fullyFaithful.full
  letI := 𝒮.fullyFaithful.faithful
  letI := toFullOver_isContinuous 𝒮 S
  exact GrothendieckTopology.subcanonical_of_full_of_faithful (toFullOver 𝒮 S)
    (𝒮.bigTopology S) (Scheme.fppfTopology.over (𝒮.toScheme.obj S))

/-- The size-bounded slice inclusion is representably flat. This is a
property of the actual inclusion, independent of a presentation of a sheaf. -/
theorem toFullOver_representablyFlat (𝒮 : ChosenBigFppfSite.{u, uC}) (S : 𝒮.carrier) :
    RepresentablyFlat (toFullOver 𝒮 S) :=
  by
    letI := 𝒮.hasPullbacks
    letI := 𝒮.spec.toScheme_preservesPullbacks
    letI := Over.over_hasTerminal S
    letI : HasFiniteLimits (Over S) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    letI : PreservesLimitsOfShape WalkingCospan (toFullOver 𝒮 S) := by
      letI : PreservesLimitsOfShape WalkingCospan
          (toFullOver 𝒮 S ⋙ Over.forget (𝒮.toScheme.obj S)) :=
        inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget S ⋙ 𝒮.toScheme))
      exact preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget (𝒮.toScheme.obj S))
    letI : PreservesLimit (Functor.empty.{0} (Over S)) (toFullOver 𝒮 S) := by
      apply preservesLimit_of_preserves_limit_cone (Over.mkIdTerminal (X := S))
      refine (isLimitMapConeEmptyConeEquiv (toFullOver 𝒮 S) (Over.mk (𝟙 S))).symm ?_
      exact (Over.mkIdTerminal (X := 𝒮.toScheme.obj S)).ofIso
        (Over.isoMk (Iso.refl _) (by
          change 𝟙 _ ≫ 𝒮.toScheme.map (𝟙 S) = 𝟙 _
          simp))
    letI := preservesLimitsOfShape_pempty_of_preservesTerminal (toFullOver 𝒮 S)
    letI := preservesFiniteLimits_of_preservesTerminal_and_pullbacks (toFullOver 𝒮 S)
    exact flat_of_preservesFiniteLimits _

/-- The unsliced chosen fppf topology is subcanonical as well. -/
theorem toGrothendieck_subcanonical (𝒮 : ChosenBigFppfSite.{u, uC}) :
    𝒮.toGrothendieck.Subcanonical := by
  letI := 𝒮.fullyFaithful.full
  letI := 𝒮.fullyFaithful.faithful
  letI := 𝒮.hasPullbacks
  letI := 𝒮.spec.toScheme_preservesPullbacks
  letI : 𝒮.toScheme.PreservesOneHypercovers.{max u uC}
      𝒮.toGrothendieck Scheme.fppfTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving (toScheme_coverPreserving 𝒮)
  letI : 𝒮.toScheme.IsContinuous 𝒮.toGrothendieck Scheme.fppfTopology :=
    Functor.isContinuous_of_preservesOneHypercovers.{max u uC} _ _ _
  exact GrothendieckTopology.subcanonical_of_full_of_faithful 𝒮.toScheme
    𝒮.toGrothendieck Scheme.fppfTopology

end AlgebraicGeometry.ChosenBigFppfSite


namespace AlgebraicGeometry.AlgebraicSpace

/-- A property of a morphism on the original site, tested on its étale scheme
charts. The test arrow is sent through the actual scheme inclusion; no
morphism or sheaf on the ambient site is an input. -/
def OnSlice.OnEtaleCharts {C : Type uC} [Category.{u} C]
    (ι : C ⥤ Scheme.{u}) (J : GrothendieckTopology C) (S : C)
    (P : MorphismProperty Scheme.{u}) {X Y : Sheaf (J.over S) (Type u)}
    (f : X ⟶ Y) : Prop :=
  ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.obj)
    (b : yoneda.obj V ⟶ Y.obj) (h : U ⟶ V),
    ((MorphismProperty.over (@Etale)).inverseImage (slicePost ι S)).presheaf a →
    ((MorphismProperty.over (@Etale)).inverseImage (slicePost ι S)).presheaf b →
    a ≫ f.hom = yoneda.map h ≫ b → P ((slicePost ι S).map h).left

end AlgebraicGeometry.AlgebraicSpace


namespace AlgebraicGeometry.ChosenBigFppfSite

variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
variable [Small.{u} 𝒮.carrier]
variable [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]

/-- Package the specified extension in the shared model once its algebraicity
has been proved. Only the property is supplied; the underlying functor is the
explicit Kan extension followed by sheafification. No atlas is selected. -/
def toFullAlgebraicSpace (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : AlgebraicSpace.IsAlgebraicSpace ((toFullSheaf 𝒮 S).obj F).obj) :
    AlgebraicSpace (𝒮.toScheme.obj S) :=
  { functorOfPoints := ((toFullSheaf 𝒮 S).obj F).obj
    isAlgebraicSpace := hF }

@[simp]
theorem toFullAlgebraicSpace_functorOfPoints (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : AlgebraicSpace.IsAlgebraicSpace ((toFullSheaf 𝒮 S).obj F).obj) :
    (toFullAlgebraicSpace 𝒮 S F hF).functorOfPoints =
      ((toFullSheaf 𝒮 S).obj F).obj := rfl

end AlgebraicGeometry.ChosenBigFppfSite
