module

public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Sheafification

/-!
# Flatness of restriction from the small étale site to the small Zariski site
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

/-- The open image of an étale object. Its underlying set is the actual range,
without choosing a factorization of its structure morphism. -/
def etaleOpenImage {S : Scheme.{u}} (V : S.Etale) : S.Opens := by
  letI : Etale V.hom := V.prop
  letI : Flat V.hom := ((Etale.iff_flat_and_formallyUnramified (f := V.hom)).mp V.prop).1
  exact ⟨Set.range V.hom, V.hom.isOpenMap.isOpen_range⟩

@[simp]
theorem mem_etaleOpenImage {S : Scheme.{u}} (V : S.Etale) (s : S) :
    s ∈ etaleOpenImage V ↔ ∃ v, V.hom v = s := Iff.rfl

/-- An arrow over the base induces inclusion of its actual open images. -/
theorem etaleOpenImage_mono {S : Scheme.{u}} {V W : S.Etale} (g : V ⟶ W) :
    etaleOpenImage V ≤ etaleOpenImage W := by
  rintro s ⟨v, rfl⟩
  refine ⟨g.left v, ?_⟩
  exact congrArg (fun f : V.left ⟶ S => f v) (MorphismProperty.Over.w g)

/-- The image functor underlying the open-image presentation of inverse image. -/
def etaleOpenImageFunctor (S : Scheme.{u}) : S.Etale ⥤ S.Opens where
  obj := etaleOpenImage
  map g := homOfLE (etaleOpenImage_mono g)

/-- The presheaf O′(V) = O_S(image(V → S)) from descent, tag 0GNA.
Its restriction maps are the original structure sheaf's restrictions. -/
def etaleOpenImagePresheaf (S : Scheme.{u}) : S.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (etaleOpenImageFunctor S).op ⋙ S.presheaf

/-- The actual section map on the open image. No inverse to a range
factorization is used to construct this map. -/
def etaleOpenImageSectionMap {S : Scheme.{u}} (V : S.Etale) :
    Γ(S, etaleOpenImage V) ⟶ Γ(V.left, ⊤) :=
  V.hom.appLE (etaleOpenImage V) ⊤ (by
    intro v _
    exact ⟨v, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The maps on open-image sections form the canonical map O′ → O_etale
already before sheafification. Naturality follows from functoriality of appLE. -/
def etaleOpenImageToSections (S : Scheme.{u}) :
    etaleOpenImagePresheaf S ⟶ (Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ where
  app V := etaleOpenImageSectionMap V.unop
  naturality {V W} g := by
    change S.presheaf.map (homOfLE (etaleOpenImage_mono g.unop)).op ≫
        W.unop.hom.appLE _ ⊤ _ =
      V.unop.hom.appLE _ ⊤ _ ≫ g.unop.left.appTop
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.app_eq_appLE g.unop.left, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [MorphismProperty.Over.w, Scheme.Hom.preimage_top]

/-- The open-image section map is flat on the affine objects used in 0GNA. -/
theorem etaleOpenImageSectionMap_flat {S : Scheme.{u}} (V : S.Etale)
    (himage : IsAffineOpen (etaleOpenImage V)) (hV : IsAffineOpen (⊤ : V.left.Opens)) :
    (etaleOpenImageSectionMap V).hom.Flat := by
  letI : Flat V.hom := ((Etale.iff_flat_and_formallyUnramified (f := V.hom)).mp V.prop).1
  exact V.hom.flat_appLE himage hV _

/-- Lift O′ with the same canonical ring-universe functor as epsilon. -/
noncomputable def etaleOpenImageLiftedPresheaf (S : Scheme.{u}) :
    S.Etaleᵒᵖ ⥤ RingCat.{u + 1} :=
  etaleOpenImagePresheaf S ⋙ forget₂ CommRingCat RingCat ⋙
    Site.ringUniverseLift.{u, u + 1}

/-- The lifted open-image map into the actual lifted étale structure presheaf.
Both lifts are whiskering by the existing coefficient functor. -/
noncomputable def etaleOpenImageLiftedToSections (S : Scheme.{u}) :
    etaleOpenImageLiftedPresheaf S ⟶ (Etale.Small.liftedStructureSheaf S).obj :=
  Functor.whiskerRight
    (Functor.whiskerRight (etaleOpenImageToSections S) (forget₂ CommRingCat RingCat))
    Site.ringUniverseLift.{u, u + 1}

/-- The lifted natural map is the existing coefficient functor applied to appLE. -/
theorem etaleOpenImageLiftedToSections_app (S : Scheme.{u}) (V : S.Etale) :
    (etaleOpenImageLiftedToSections S).app (Opposite.op V) =
      Site.ringUniverseLiftMap.{u, u + 1}
        (RingCat.ofHom (etaleOpenImageSectionMap V).hom) := rfl

/-- Flatness of the explicit ULift homomorphism underlying the actual lifted
natural map, as identified by etaleOpenImageLiftedToSections_app. -/
theorem etaleOpenImageLiftedToSections_flat {S : Scheme.{u}} (V : S.Etale)
    (himage : IsAffineOpen (etaleOpenImage V)) (hV : IsAffineOpen (⊤ : V.left.Opens)) :
    (RingHom.ulift.{u + 1, u + 1} (etaleOpenImageSectionMap V).hom).Flat := by
  exact RingHom.Flat.ulift_iff.mpr (etaleOpenImageSectionMap_flat V himage hV)

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the source of an open scheme morphism has an affine open
neighborhood with affine open image. This is the covering argument in 0GNA;
no quasi-compactness, separation, or Noetherian assumption is needed. -/
theorem exists_isAffineOpen_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsOpenMap f) (x : X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧
      IsAffineOpen (⟨f '' (W : Set X), hf _ W.isOpen⟩ : Y.Opens) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hxU)
  let I : Y.Opens := ⟨f '' (W : Set X), hf _ W.isOpen⟩
  obtain ⟨U', hU', hxU', hU'I⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ I from ⟨x, hxW, rfl⟩)
  have hU'U : U' ≤ U := by
    intro y hy
    obtain ⟨z, hzW, rfl⟩ := hU'I hy
    exact hWle hzW
  let g := f.resLE U W hWle
  let U₀ := U.ι ⁻¹ᵁ U'
  have hU₀ : IsAffineOpen U₀ := hU'.preimage_of_isOpenImmersion U.ι (by
    simpa only [Scheme.Opens.opensRange_ι] using hU'U)
  letI : IsAffine W := hW
  letI : IsAffine U := hU
  have hpre : IsAffineOpen (g ⁻¹ᵁ U₀) := hU₀.preimage g
  have heq : W.ι ''ᵁ (g ⁻¹ᵁ U₀) = W ⊓ f ⁻¹ᵁ U' := by
    simp only [g, U₀, Scheme.Hom.resLE_preimage,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hU'U]
  have hW' : IsAffineOpen (W ⊓ f ⁻¹ᵁ U') := by
    rw [← heq]
    exact hpre.image_of_isOpenImmersion W.ι
  refine ⟨W ⊓ f ⁻¹ᵁ U', hW', ⟨hxW, hxU'⟩, ?_⟩
  have himage : (⟨f '' ((W ⊓ f ⁻¹ᵁ U' : X.Opens) : Set X),
      hf _ (W ⊓ f ⁻¹ᵁ U').isOpen⟩ : Y.Opens) = U' := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hU'I hy
      refine ⟨z, ⟨hz, ?_⟩, hzy⟩
      change f z ∈ U'
      rw [hzy]
      exact hy
  rw [himage]
  exact hU'

/-- The actual open image, viewed through the canonical small Zariski inclusion. -/
abbrev etaleImageToZariski (S : Scheme.{u}) : S.Etale ⥤ S.smallZariskiSite :=
  etaleOpenImageFunctor S ⋙ S.smallZariskiOpenFunctor
set_option backward.isDefEq.respectTransparency false in
theorem etaleImage_zariskiHom_ext {S : Scheme.{u}} {A B : S.smallZariskiSite}
    (f g : A ⟶ B) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  letI : IsOpenImmersion B.hom := B.prop
  apply (cancel_mono B.hom).1
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm
set_option backward.isDefEq.respectTransparency false in
theorem etaleImage_etaleToZariskiHom_ext {S : Scheme.{u}} {V : S.Etale} {U : S.smallZariskiSite}
    (f g : V ⟶ (smallZariskiToSmallEtale S).obj U) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  letI : IsOpenImmersion U.hom := U.prop
  apply (cancel_mono U.hom).1
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm
set_option backward.isDefEq.respectTransparency false in
/-- The factorization through an open immersion is specified by Mathlib's
open-immersion lift. Both directions are unique over the base. -/
noncomputable def etaleImageSiteHomEquiv {S : Scheme.{u}} (V : S.Etale) (U : S.smallZariskiSite) :
    ((etaleImageToZariski S).obj V ⟶ U) ≃
      (V ⟶ (smallZariskiToSmallEtale S).obj U) := by
  letI : IsOpenImmersion U.hom := U.prop
  refine {
    toFun := fun k => ?_
    invFun := fun h => ?_
    left_inv := fun k => etaleImage_zariskiHom_ext _ _
    right_inv := fun h => etaleImage_etaleToZariskiHom_ext _ _ }
  · have hr : Set.range V.hom ⊆ Set.range U.hom := by
      rintro s ⟨v, rfl⟩
      let z : ((etaleImageToZariski S).obj V).left := ⟨V.hom v, ⟨v, rfl⟩⟩
      exact ⟨k.left z, congrArg (fun a => a z) (MorphismProperty.Over.w k)⟩
    exact MorphismProperty.Over.homMk (IsOpenImmersion.lift U.hom V.hom hr)
      (IsOpenImmersion.lift_fac U.hom V.hom hr)
  · have hr : Set.range ((etaleImageToZariski S).obj V).hom ⊆ Set.range U.hom := by
      rintro s ⟨v, rfl⟩
      obtain ⟨z, hz⟩ := v.property
      exact ⟨h.left z, (congrArg (fun a => a z) (MorphismProperty.Over.w h)).trans hz⟩
    exact MorphismProperty.Over.homMk
      (IsOpenImmersion.lift U.hom ((etaleImageToZariski S).obj V).hom hr)
      (IsOpenImmersion.lift_fac U.hom ((etaleImageToZariski S).obj V).hom hr)
set_option backward.isDefEq.respectTransparency false in
/-- Taking the open image is left adjoint to the specified inclusion of the
small Zariski site into the small étale site. -/
noncomputable def etaleImageSiteAdjunction (S : Scheme.{u}) :
    etaleImageToZariski S ⊣ smallZariskiToSmallEtale S :=
  Adjunction.mkOfHomEquiv {
    homEquiv := etaleImageSiteHomEquiv
    homEquiv_naturality_left_symm := by intros; apply etaleImage_zariskiHom_ext
    homEquiv_naturality_right := by intros; apply etaleImage_etaleToZariskiHom_ext }

set_option backward.isDefEq.respectTransparency false in
/-- Affine étale objects with affine open image cover every small étale object.
The cover indexes all such objects rather than choosing neighborhoods. -/
theorem etale_affineImage_covering (S : Scheme.{u}) (V : S.Etale) :
    Sieve.generate (fun (W : S.Etale) (_ : W ⟶ V) =>
      IsAffine W.left ∧ IsAffineOpen (etaleOpenImage W)) ∈ S.smallEtaleTopology V := by
  rw [Scheme.smallEtaleTopology,
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl]
  apply (Scheme.mem_toGrothendieck_smallPretopology _ _).2
  intro v
  letI : Etale V.hom := V.prop
  letI : Flat V.hom := ((Etale.iff_flat_and_formallyUnramified (f := V.hom)).mp V.prop).1
  obtain ⟨W, hW, hvW, himage⟩ := exists_isAffineOpen_image V.hom V.hom.isOpenMap v
  let A : S.Etale := MorphismProperty.Over.mk ⊤ (W.ι ≫ V.hom) inferInstance
  let g : A ⟶ V := MorphismProperty.Over.homMk W.ι rfl
  have hA : IsAffine A.left := hW
  have hi : etaleOpenImage A =
      (⟨V.hom '' W.1, V.hom.isOpenMap _ W.isOpen⟩ : S.Opens) := by
    ext s
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hAI : IsAffineOpen (etaleOpenImage A) := by
    rw [hi]
    exact himage
  refine ⟨A, g, ⟨v, hvW⟩, ?_, ?_, rfl⟩
  · exact Sieve.le_generate _ _ _ ⟨hA, hAI⟩
  · change Etale W.ι
    infer_instance

/-- Lifted global functions on the actual open-image subscheme. -/
abbrev etaleImageCommRingPresheaf (S : Scheme.{u}) : S.Etaleᵒᵖ ⥤ CommRingCat.{u + 1} :=
  (etaleImageToZariski S ⋙ Scheme.smallZariskiToScheme S).op ⋙ Scheme.Γ ⋙
    Site.commRingUniverseLift.{u, u + 1}
set_option backward.isDefEq.respectTransparency false in
/-- The map on functions induced by the unit of the actual open-image
adjunction; its component is pullback along the canonical image factorization. -/
noncomputable def etaleImageRestriction (S : Scheme.{u}) :
    (etaleImageToZariski S ⋙ Scheme.smallZariskiToScheme S).op ⋙ Scheme.Γ ⟶
      (Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ where
  app V := ((etaleImageSiteAdjunction S).unit.app V.unop).left.appTop
  naturality {V W} g := by
    exact (congrArg
      (fun k : W.unop ⟶ (smallZariskiToSmallEtale S).obj ((etaleImageToZariski S).obj V.unop) =>
        k.left.appTop)
      ((etaleImageSiteAdjunction S).unit.naturality g.unop)).symm
set_option backward.isDefEq.respectTransparency false in
/-- The same canonical section map with epsilon's lifted coefficients. -/
noncomputable def etaleImageLiftedRestriction (S : Scheme.{u}) :
    etaleImageCommRingPresheaf S ⟶ (Etale.Small.liftedCommRingStructureSheaf S).obj :=
  Functor.whiskerRight (etaleImageRestriction S) Site.commRingUniverseLift.{u, u + 1}
set_option backward.isDefEq.respectTransparency false in
/-- Flatness on affine objects with affine image, for the actual lifted
section map used by the inverse-image adjunction. -/
theorem etaleImageLiftedRestriction_flat (S : Scheme.{u}) (V : S.Etale)
    [IsAffine V.left] (himage : IsAffineOpen (etaleOpenImage V)) :
    ((etaleImageLiftedRestriction S).app (Opposite.op V)).hom.Flat := by
  let g : V.left ⟶ ((etaleImageToZariski S).obj V).left :=
    ((etaleImageSiteAdjunction S).unit.app V).left
  letI : IsAffine ((etaleImageToZariski S).obj V).left := himage
  letI : Etale g := inferInstanceAs (Etale ((etaleImageSiteAdjunction S).unit.app V).left)
  letI : Flat g := ((Etale.iff_flat_and_formallyUnramified (f := g)).mp inferInstance).1
  change (RingHom.ulift.{u + 1, u + 1} g.appTop.hom).Flat
  exact RingHom.Flat.ulift_iff.mpr g.flat_appTop

set_option backward.isDefEq.respectTransparency false in
/-- The actual open-subscheme sections are canonically the original sections
on the open image, via Mathlib's restriction/global-sections comparison. -/
noncomputable def etaleImagePresheafIso (S : Scheme.{u}) :
    etaleImageCommRingPresheaf S ≅
      etaleOpenImagePresheaf S ⋙ Site.commRingUniverseLift.{u, u + 1} :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (etaleOpenImageFunctor S).op S.restrictFunctorΓ)
    Site.commRingUniverseLift.{u, u + 1}
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the commutative view identifies the raw inverse-image
presheaf with the lifted O-prime presheaf of 0GNA. -/
noncomputable def etaleImageLiftedPresheafIso (S : Scheme.{u}) :
    etaleImageCommRingPresheaf S ⋙ forget₂ CommRingCat RingCat ≅
      etaleOpenImageLiftedPresheaf S :=
  Functor.isoWhiskerRight (etaleImagePresheafIso S) (forget₂ CommRingCat RingCat)

/-- The same affine section map is flat in the original coefficient universe. -/
theorem etaleImageRestriction_flat (S : Scheme.{u}) (V : S.Etale)
    [IsAffine V.left] (himage : IsAffineOpen (etaleOpenImage V)) :
    ((etaleImageRestriction S).app (Opposite.op V)).hom.Flat :=
  RingHom.Flat.ulift_iff.mp (etaleImageLiftedRestriction_flat S V himage)

/-- The established affine-image cover supplies local flatness without lifting
the coefficients or the section carriers. -/
theorem etaleImageRestriction_locally_flat (S : Scheme.{u}) (U : S.Etale) :
    ∃ T : Presieve U, Sieve.generate T ∈ S.smallEtaleTopology U ∧
      ∀ ⦃V : S.Etale⦄ (g : V ⟶ U), T g →
        ((etaleImageRestriction S).app (Opposite.op V)).hom.Flat := by
  refine ⟨(fun V _ ↦ IsAffine V.left ∧ IsAffineOpen (etaleOpenImage V)),
    etale_affineImage_covering S U, ?_⟩
  rintro V g ⟨hV, himage⟩
  letI : IsAffine V.left := hV
  exact etaleImageRestriction_flat S V himage

set_option backward.isDefEq.respectTransparency false in
/-- The actual image factorization is surjective. Thus its affine section map
is faithfully flat, including when the image is empty. -/
theorem etaleImageRestriction_faithfullyFlat (S : Scheme.{u}) (V : S.Etale)
    [IsAffine V.left] (himage : IsAffineOpen (etaleOpenImage V)) :
    ((etaleImageRestriction S).app (Opposite.op V)).hom.FaithfullyFlat := by
  let g : V.left ⟶ ((etaleImageToZariski S).obj V).left :=
    ((etaleImageSiteAdjunction S).unit.app V).left
  letI : IsAffine ((etaleImageToZariski S).obj V).left := himage
  letI : Etale g := inferInstanceAs (Etale ((etaleImageSiteAdjunction S).unit.app V).left)
  letI : Flat g := ((Etale.iff_flat_and_formallyUnramified (f := g)).mp inferInstance).1
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := y.property
    refine ⟨v, Subtype.ext ?_⟩
    exact (congrArg (fun k : V.left ⟶ S ↦ k v)
      (MorphismProperty.Over.w ((etaleImageSiteAdjunction S).unit.app V))).trans hv
  letI : Surjective g := ⟨hsurj⟩
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := g)).mp
    ⟨inferInstance, inferInstance⟩

/-- The commutative coefficient map of the actual small-site inclusion. -/
def etaleZariskiCommRingMap (S : Scheme.{u}) :
    (Scheme.smallZariskiToScheme S).op ⋙ Scheme.Γ ⟶
      (smallZariskiToSmallEtale S).op ⋙ (Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ :=
  Functor.whiskerRight (NatTrans.op (𝟙 (Scheme.smallZariskiToScheme S))) Scheme.Γ

set_option backward.isDefEq.respectTransparency false in
/-- Its mate is the section restriction along the specified open-image factorization. -/
theorem etaleImage_coefficientMap (S : Scheme.{u}) :
    PresheafOfModules.SiteAdjunctionPullback.coefficientMap
        (etaleImageSiteAdjunction S) (etaleZariskiCommRingMap S) =
      etaleImageRestriction S := by
  ext V x
  rfl

/-- The raw inverse image in the original module universe, with value
`Γ(V, O) ⊗ F(image V)`. Its restrictions are the canonical tensor restrictions. -/
def etaleImageModulePullback (S : Scheme.{u}) :
    _root_.PresheafOfModules.{u} (Zariski.Small.structureSheaf S).obj ⥤
      _root_.PresheafOfModules.{u} (Etale.Small.structureSheaf S).obj :=
  PresheafOfModules.SiteAdjunctionPullback.functor
    (etaleImageSiteAdjunction S) (etaleZariskiCommRingMap S)

set_option backward.isDefEq.respectTransparency false in
/-- The raw tensor inverse image is adjoint to the actual small-site module
pushforward. The coefficient map is the given structure map, component by component. -/
def etaleImageModulePullbackAdjunction (S : Scheme.{u}) :
    etaleImageModulePullback S ⊣
      PresheafOfModules.pushforward.{u} (smallEtaleToZariski S).structureSheafMap.hom :=
  PresheafOfModules.SiteAdjunctionPullback.adjunction
    (etaleImageSiteAdjunction S) (etaleZariskiCommRingMap S)

/-- Comparison with the existing inverse image uses the units of the two
implemented adjunctions. -/
def etaleImageModulePullbackIso (S : Scheme.{u}) :
    PresheafOfModules.pullback.{u} (smallEtaleToZariski S).structureSheafMap.hom ≅
      etaleImageModulePullback S :=
  (PresheafOfModules.pullbackPushforwardAdjunction
    (smallEtaleToZariski S).structureSheafMap.hom).leftAdjointUniq
      (etaleImageModulePullbackAdjunction S)

/-- The actual inverse image is the sheafification of the original-universe
open-image tensor presheaf. -/
def etaleImageModuleSheafificationIso (S : Scheme.{u}) :
    (smallEtaleToZariski S).modulePullback.{u} ≅
      SheafOfModules.forget.{u} (Zariski.Small.structureSheaf S) ⋙
        etaleImageModulePullback S ⋙
          PresheafOfModules.sheafification.{u} (𝟙 (Etale.Small.structureSheaf S).obj) := by
  letI : (smallEtaleToZariski S).base.IsContinuous
      S.smallZariskiTopology S.smallEtaleTopology :=
    (smallEtaleToZariski S).base_isContinuous
  letI : Presheaf.IsLocallyInjective S.smallEtaleTopology
      (𝟙 (Etale.Small.structureSheaf S).obj) :=
    Presheaf.isLocallyInjective_of_injective _ _ (fun _ ↦ Function.injective_id)
  letI : Presheaf.IsLocallySurjective S.smallEtaleTopology
      (𝟙 (Etale.Small.structureSheaf S).obj) :=
    Presheaf.isLocallySurjective_of_surjective _ _ (fun _ ↦ Function.surjective_id)
  let L : _root_.PresheafOfModules.{u} (Etale.Small.structureSheaf S).obj ⥤
      SheafOfModules.{u} (Etale.Small.structureSheaf S) :=
    PresheafOfModules.sheafification.{u} (𝟙 (Etale.Small.structureSheaf S).obj)
  exact SheafOfModules.pullbackIso.{u} (smallEtaleToZariski S).structureSheafMap ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.forget.{u} (Zariski.Small.structureSheaf S))
      (Functor.isoWhiskerRight (etaleImageModulePullbackIso S) L)

/-- A point lies in an affine étale object with affine image over its given
object. Extracting a generator of the covering sieve is only an existential proof. -/
theorem etale_affineImage_covering_point (S : Scheme.{u}) (V : S.Etale) (v : V.left) :
    ∃ (W : S.Etale) (g : W ⟶ V) (w : W.left),
      IsAffine W.left ∧ IsAffineOpen (etaleOpenImage W) ∧ g.left w = v := by
  have hc := etale_affineImage_covering S V
  rw [Scheme.smallEtaleTopology,
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl] at hc
  obtain ⟨W, k, w, hk, _, hw⟩ :=
    (Scheme.mem_toGrothendieck_smallPretopology _ _).mp hc v
  obtain ⟨Z, a, b, ⟨hZ, hi⟩, hab⟩ := hk
  refine ⟨Z, b, a.left w, hZ, hi, ?_⟩
  exact (congrArg (fun q : W ⟶ V ↦ q.left w) hab).trans hw

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the associated module sheaf makes every raw tensor section
locally zero. This uses local injectivity of the sheafification unit. -/
theorem etaleImageModulePullback_locally_zero (S : Scheme.{u})
    (M : _root_.PresheafOfModules.{u} (Zariski.Small.structureSheaf S).obj)
    (hz : IsZero ((PresheafOfModules.sheafification.{u}
      (𝟙 (Etale.Small.structureSheaf S).obj)).obj ((etaleImageModulePullback S).obj M)))
    (V : S.Etale) (x : ((etaleImageModulePullback S).obj M).obj (Opposite.op V)) :
    Presheaf.equalizerSieve (F := ((etaleImageModulePullback S).obj M).presheaf) x 0 ∈
      S.smallEtaleTopology V := by
  let P := (etaleImageModulePullback S).obj M
  let A := (PresheafOfModules.sheafification.{u} (𝟙 (Etale.Small.structureSheaf S).obj)).obj P
  let η := CategoryTheory.toSheafify S.smallEtaleTopology P.presheaf
  letI : Subsingleton (A.val.obj (Opposite.op V)) :=
    ModuleCat.subsingleton_of_isZero
      ((SheafOfModules.evaluation.{u} (Etale.Small.structureSheaf S) (Opposite.op V)).map_isZero hz)
  have hx : η.app (Opposite.op V) x = η.app (Opposite.op V) 0 := by
    change (_ : A.val.obj (Opposite.op V)) = _
    exact Subsingleton.elim _ _
  exact Presheaf.equalizerSieve_mem S.smallEtaleTopology η
    (X := Opposite.op V) x 0 hx

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism from the small étale ringed site of a scheme to its small
Zariski ringed site is flat. -/
theorem smallEtaleToZariski_isFlat (S : Scheme.{u}) :
    RingedSite.Hom.IsFlat.{u} (smallEtaleToZariski S) := by
  let E := SheafOfModules.reindexEquivalence S.smallZariskiTopology
    S.smallZariskiOpenEquivalence.symm (Zariski.Small.structureSheaf S)
  letI : Abelian (RingedSite.ModuleCat.{u} (Zariski.Small.ringedSite S)) :=
    abelianOfEquivalence E.functor
  let L := SheafOfModules.forget.{u} (Zariski.Small.structureSheaf S) ⋙
    etaleImageModulePullback S ⋙
      PresheafOfModules.sheafification.{u} (𝟙 (Etale.Small.structureSheaf S).obj)
  let adj := ((smallEtaleToZariski S).modulePullbackPushforwardAdjunction).ofNatIsoLeft
    (etaleImageModuleSheafificationIso S)
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : L.Additive := adj.left_adjoint_additive
  letI : L.PreservesMonomorphisms := ⟨by
    intro M N f hf
    apply PresheafOfModules.sheafification_map_mono_of_locally_injective
      (𝟙 (Etale.Small.structureSheaf S).obj) ((etaleImageModulePullback S).map f.val)
    intro U
    obtain ⟨T, hT, hflat⟩ := etaleImageRestriction_locally_flat S U
    refine ⟨T, hT, ?_⟩
    intro V g hg
    let β := PresheafOfModules.SiteAdjunctionPullback.coefficientMap
      (etaleImageSiteAdjunction S) (etaleZariskiCommRingMap S)
    have hβ : (β.app (Opposite.op V)).hom.Flat := by
      simpa only [β, etaleImage_coefficientMap] using hflat g hg
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hβ
    letI : Mono (f.val.app ((etaleImageToZariski S).op.obj (Opposite.op V))) := by
      change Mono ((SheafOfModules.evaluation.{u} (Zariski.Small.structureSheaf S)
        ((etaleImageToZariski S).op.obj (Opposite.op V))).map f)
      infer_instance
    exact (ModuleCat.mono_iff_injective
      ((ModuleCat.extendScalars (β.app (Opposite.op V)).hom).map
        (f.val.app ((etaleImageToZariski S).op.obj (Opposite.op V))))).mp inferInstance⟩
  letI : L.PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels L
  letI : PreservesFiniteLimits L := Functor.preservesFiniteLimits_of_preservesHomology L
  letI : PreservesFiniteLimits (smallEtaleToZariski S).modulePullback.{u} :=
    preservesFiniteLimits_of_natIso (etaleImageModuleSheafificationIso S).symm
  refine @RingedSite.Hom.IsFlat.mk.{u, u + 1, u, u + 1, u, u}
    (Etale.Small.ringedSite S) (Zariski.Small.ringedSite S) (smallEtaleToZariski S)
    (smallEtaleToZariski_modulePushforward_isRightAdjoint S) inferInstance ?_
  change PreservesFiniteLimits (smallEtaleToZariski S).modulePullback.{u} ∧
    PreservesFiniteColimits (smallEtaleToZariski S).modulePullback.{u}
  exact ⟨inferInstance, inferInstance⟩

/-- Module pullback from the small Zariski site to the small étale site is exact. -/
theorem smallEtaleToZariski_modulePullback_exact (X : Scheme.{u}) :
    CategoryTheory.exactFunctor
      (RingedSite.ModuleCat.{u} (Zariski.Small.ringedSite X))
      (RingedSite.ModuleCat.{u} (Etale.Small.ringedSite X))
      (smallEtaleToZariski X).modulePullback.{u} :=
  (smallEtaleToZariski_isFlat X).exact_pullback

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A module on the small Zariski site is zero if its pullback to the small étale site
is zero. -/
theorem smallEtaleToZariski_modulePullback_reflects_isZero
    (X : Scheme.{u}) (F : RingedSite.ModuleCat.{u} (Zariski.Small.ringedSite X)) :
    IsZero ((smallEtaleToZariski X).modulePullback.{u}.obj F) → IsZero F := by
  intro hz
  have hz' := ((etaleImageModuleSheafificationIso X).app F).isZero_iff.mp hz
  apply (IsZero.iff_id_eq_zero F).mpr
  ext U m
  change m = 0
  let H := smallZariskiToSmallEtale X
  let G := etaleImageToZariski X
  let h := etaleImageSiteAdjunction X
  let A := (Scheme.smallZariskiToScheme X).op ⋙ Scheme.Γ
  let B := (Scheme.smallEtaleToScheme X).op ⋙ Scheme.Γ
  let β := PresheafOfModules.SiteAdjunctionPullback.coefficientMap h
    (etaleZariskiCommRingMap X)
  let P := (etaleImageModulePullback X).obj F.val
  let V := H.obj U.unop
  let x : P.obj (Opposite.op V) :=
    (1 : B.obj (Opposite.op V)) ⊗ₜ[A.obj (G.op.obj (Opposite.op V)),
      (β.app (Opposite.op V)).hom] (F.val.map (h.counit.app U.unop).op m)
  let T := Presheaf.equalizerSieve (F := P.presheaf) x 0
  have hT : T ∈ X.smallEtaleTopology V :=
    etaleImageModulePullback_locally_zero X F.val hz' V x
  let E := Presheaf.equalizerSieve (F := F.val.presheaf) m 0
  have hE : E ∈ X.smallZariskiTopology U.unop := by
    rw [Scheme.smallZariskiTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr
    intro u
    have hc := hT
    rw [Scheme.smallEtaleTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl] at hc
    obtain ⟨W, k, w, hk, _, hw⟩ :=
      (Scheme.mem_toGrothendieck_smallPretopology _ _).mp hc u
    obtain ⟨Z, j, z, hZ, hi, hj⟩ := etale_affineImage_covering_point X W w
    letI : IsAffine Z.left := hZ
    let a : G.obj Z ⟶ U.unop := (h.homEquiv Z U.unop).symm (j ≫ k)
    have hraw : P.map (j ≫ k).op x = 0 := by
      have he := T.downward_closed hk j
      change P.map (j ≫ k).op x = P.map (j ≫ k).op 0 at he
      simpa only [map_zero] using he
    have htensor :
        (1 : B.obj (Opposite.op Z)) ⊗ₜ[A.obj (G.op.obj (Opposite.op Z)),
          (β.app (Opposite.op Z)).hom]
            (show F.val.obj (G.op.obj (Opposite.op Z)) from
              F.val.map (G.op.map (j ≫ k).op) (F.val.map (h.counit.app U.unop).op m)) = 0 := by
      exact (PresheafOfModules.SiteAdjunctionPullback.map_one_tmul h
        (etaleZariskiCommRingMap X) F.val (j ≫ k).op
        (F.val.map (h.counit.app U.unop).op m)).symm.trans hraw
    letI : Algebra (A.obj (G.op.obj (Opposite.op Z))) (B.obj (Opposite.op Z)) :=
      (β.app (Opposite.op Z)).hom.toAlgebra
    letI : Module.FaithfullyFlat (A.obj (G.op.obj (Opposite.op Z))) (B.obj (Opposite.op Z)) := by
      change (β.app (Opposite.op Z)).hom.FaithfullyFlat
      simpa only [β, h, etaleImage_coefficientMap] using
        etaleImageRestriction_faithfullyFlat X Z hi
    have hm : F.val.map a.op m = 0 := by
      have hm' := (Module.FaithfullyFlat.one_tmul_eq_zero_iff
        (R := A.obj (G.op.obj (Opposite.op Z)))
        (A := B.obj (Opposite.op Z)) (M := F.val.obj (G.op.obj (Opposite.op Z)))
        (F.val.map (G.op.map (j ≫ k).op) (F.val.map (h.counit.app U.unop).op m))).mp htensor
      exact (PresheafOfModules.SiteAdjunctionPullback.map_transpose h (S := A) F.val (j ≫ k) m).trans hm'
    have ha : h.unit.app Z ≫ H.map a = j ≫ k := by
      exact (h.homEquiv_unit Z U.unop a).symm.trans
        ((h.homEquiv Z U.unop).apply_symm_apply (j ≫ k))
    refine ⟨G.obj Z, a, (h.unit.app Z).left z, ?_, ?_, ?_⟩
    · change F.val.map a.op m = F.val.map a.op 0
      simpa only [map_zero] using hm
    · letI : IsOpenImmersion U.unop.hom := U.unop.prop
      letI : IsOpenImmersion (a.left ≫ U.unop.hom) := by
        rw [MorphismProperty.Over.w a]
        exact (G.obj Z).prop
      exact IsOpenImmersion.of_comp a.left U.unop.hom
    · exact (congrArg (fun q : Z ⟶ V ↦ q.left z) ha).trans
        ((congrArg (fun p : W.left ↦ k.left p) hj).trans hw)
  letI : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.adj.rightAdjoint_preservesLimits
  have hs : Presieve.IsSheaf X.smallZariskiTopology
      (F.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u}) F.isSheaf)
  exact (hs E hE).isSeparatedFor.ext (fun _ a ha ↦ ha)

/-- The kernel of module pullback along `smallEtaleToZariski` consists of zero objects. -/
theorem smallEtaleToZariski_modulePullback_kernel_le_isZero (X : Scheme.{u}) :
    (smallEtaleToZariski X).modulePullback.{u}.kernel ≤ IsZero := by
  intro F hF
  exact smallEtaleToZariski_modulePullback_reflects_isZero X F hF

/-- A Zariski module vanishes if and only if its pullback along `smallEtaleToZariski` vanishes. -/
theorem smallEtaleToZariski_modulePullback_isZero_iff
    (X : Scheme.{u}) (F : RingedSite.ModuleCat.{u} (Zariski.Small.ringedSite X)) :
    IsZero ((smallEtaleToZariski X).modulePullback.{u}.obj F) ↔ IsZero F := by
  constructor
  · exact smallEtaleToZariski_modulePullback_reflects_isZero X F
  · intro hF
    exact (smallEtaleToZariski X).modulePullback.map_isZero hF

end AlgebraicGeometry.Scheme.SiteRestriction
