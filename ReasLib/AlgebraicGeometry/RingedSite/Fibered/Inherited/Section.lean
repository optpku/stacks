module

public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.AmbientSquare
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Action
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Cartesian
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint

/-!
# Sections of localized inherited projections

For a fibred category with its inherited topology, the projection on a slice
has a section induced by cartesian pullback.  A morphism of fibred categories
preserves these sections.  This file records the resulting topos-level
statements without depending on a chapter-specific presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.LocalizedSection

variable {D : RingedSite.{u, v}}

section Projection

variable (P : FiberedCategoryOver.{u, v, u, v} D.carrier) (U : P.total)
/-- Cartesian pullback into a slice is cocontinuous for the localized inherited topology. -/
theorem slicePullback_isCocontinuous :
    (Functor.Cleavage.SliceSection.Pullback.functor P.chosenCleavage U).IsCocontinuous
      (D.siteTopology.over (P.p.obj U)) ((P.p.inheritedTopology D.siteTopology).over U) := by
  let F := Functor.Cleavage.SliceSection.cartesian P.toBasedCategory P.chosenCleavage
    (P.p.obj U) (Functor.Cleavage.SliceSection.Pullback.fiber U)
  let V := Functor.Cleavage.SliceSection.Pullback.functor P.chosenCleavage U
  letI : F.toFunctor.IsCocontinuous
      (D.siteTopology.over (P.p.obj U)) (P.p.inheritedTopology D.siteTopology) := by
    rw [← Functor.inheritedTopology.overForget]
    exact CartesianBasedFunctor.inheritedTopology.isCocontinuous F D.siteTopology
  constructor
  intro A S hS
  have h := F.toFunctor.cover_lift
    (D.siteTopology.over (P.p.obj U)) (P.p.inheritedTopology D.siteTopology)
    ((P.p.inheritedTopology D.siteTopology).mem_over_iff S |>.mp hS)
  have he := congrArg (fun R : Sieve (V.obj A) => R.functorPullback V)
    ((Sieve.overEquiv (V.obj A)).symm_apply_apply S)
  rw [← he]
  exact h

variable [IsMorphismOfSites (P.p.inheritedTopology D.siteTopology) D.siteTopology P.p]
variable [HasWeakSheafify (D.siteTopology.over (P.p.obj U)) (Type (max u v))]
variable [∀ Q : (Over U)ᵒᵖ ⥤ Type (max u v), (Over.post P.p).op.HasLeftKanExtension Q]
variable [PreservesFiniteLimits
  ((Over.post P.p).sheafPullback
    (Type (max u v))
    ((P.p.inheritedTopology D.siteTopology).over U)
    (D.siteTopology.over (P.p.obj U)))]

/-- The localized projection morphism of topoi for an object of a fibred category. -/
@[stacks 08P9 "localized inherited projection"]
noncomputable def projection : MorphismOfTopoiIn
    ((D.localization (P.p.obj U)).siteTopology)
    ((P.p.inheritedRingedSite.localization U).siteTopology) :=
  letI : P.p.IsCocontinuous (P.p.inheritedTopology D.siteTopology) D.siteTopology :=
    Functor.inheritedTopology.isCocontinuous P.p D.siteTopology
  (Over.post P.p).morphismOfTopoiInOfCocontinuous
    ((P.p.inheritedTopology D.siteTopology).over U)
    (D.siteTopology.over (P.p.obj U))

/-- The source-level certificate for a section of the localized projection. -/
@[stacks 08P9 "localized projection section predicate"]
def IsSection
    (σ : MorphismOfTopoiIn
      ((P.p.inheritedRingedSite.localization U).siteTopology)
      ((D.localization (P.p.obj U)).siteTopology)) : Prop :=
  Nonempty ((MorphismOfTopoiIn.comp (projection P U) σ).inverseImage ≅
      (MorphismOfTopoiIn.id ((D.localization (P.p.obj U)).siteTopology)).inverseImage) ∧
    Nonempty (σ⁻¹ ≅ projection P U _*)

/-- The retraction component of a localized projection section. -/
@[stacks 08P9 "localized projection section retraction"]
theorem IsSection.projection_comp
    {σ : MorphismOfTopoiIn
      ((P.p.inheritedRingedSite.localization U).siteTopology)
      ((D.localization (P.p.obj U)).siteTopology)}
    (hσ : IsSection P U σ) :
    Nonempty ((MorphismOfTopoiIn.comp (projection P U) σ).inverseImage ≅
      (MorphismOfTopoiIn.id ((D.localization (P.p.obj U)).siteTopology)).inverseImage) := hσ.1

/-- The inverse-image component of a localized projection section. -/
@[stacks 08P9 "localized projection section inverse image"]
theorem IsSection.inverseImage_eq_projectionPushforward
    {σ : MorphismOfTopoiIn
      ((P.p.inheritedRingedSite.localization U).siteTopology)
      ((D.localization (P.p.obj U)).siteTopology)}
    (hσ : IsSection P U σ) :
    Nonempty (σ⁻¹ ≅ projection P U _*) := hσ.2

/-- Lemma 21.38.2 (08P9): the localized projection of an inherited site has a
section whose inverse image is the projection direct image. -/
@[stacks 08P9]
theorem projection_exists :
    ∃ σ : MorphismOfTopoiIn
        ((P.p.inheritedRingedSite.localization U).siteTopology)
        ((D.localization (P.p.obj U)).siteTopology),
      IsSection P U σ := by
  let J := (P.p.inheritedTopology D.siteTopology).over U
  let K := D.siteTopology.over (P.p.obj U)
  let V := Functor.Cleavage.SliceSection.Pullback.functor P.chosenCleavage U
  let adj := Functor.Cleavage.SliceSection.Pullback.adjunction P.chosenCleavage U
  letI : P.p.IsCocontinuous (P.p.inheritedTopology D.siteTopology) D.siteTopology :=
    Functor.inheritedTopology.isCocontinuous P.p D.siteTopology
  letI : (Over.post P.p).IsContinuous J K :=
    Functor.inheritedProjectionRingedSiteHom.localization_isContinuous P.p U
  letI : V.IsContinuous K J := adj.isContinuous_of_isCocontinuous J K
  letI : V.IsCocontinuous K J := slicePullback_isCocontinuous P U
  let σ := V.morphismOfTopoiInOfCocontinuous K J
  let eσ : σ.inverseImage ≅ V.sheafPushforwardContinuous (Type (max u v)) K J :=
    Functor.CocontinuousPullback.comparisonIso V K J
  let eπ : (projection P U).inverseImage ≅
      (Over.post P.p).sheafPushforwardContinuous (Type (max u v)) J K :=
    Functor.CocontinuousPullback.comparisonIso (Over.post P.p) J K
  refine ⟨σ, ⟨?_, ?_⟩⟩
  · letI := Functor.isContinuous_comp V (Over.post P.p) K J K
    exact ⟨Functor.isoWhiskerRight eπ σ.inverseImage ≪≫
      Functor.isoWhiskerLeft
        ((Over.post P.p).sheafPushforwardContinuous (Type (max u v)) J K) eσ ≪≫
      Functor.sheafPushforwardContinuousComp V (Over.post P.p) (Type (max u v)) K J K ≪≫
      Functor.sheafPushforwardContinuousId'
        (Functor.Cleavage.SliceSection.Pullback.postIso P.chosenCleavage U)
        (Type (max u v)) K⟩
  · exact ⟨eσ ≪≫ Functor.ContinuousRightAdjoint.pushforwardContinuousIso
      (Over.post P.p) V (Type (max u v)) adj⟩

end Projection

section Comparison

universe uB vB uS vS

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A functor of slices formed by cartesian lifts, with maps over the displayed
base arrows, is naturally isomorphic to the chosen cleavage pullback. This
uniqueness statement does not require a topology or a bundled fibred category. -/
theorem cleavagePullback_unique {B : Type uB} [Category.{vB} B] {S : Type uS} [Category.{vS} S]
    (p : S ⥤ B) (χ : p.Cleavage) (U : S) (Q : Over (p.obj U) ⥤ Over U)
    (hobj : ∀ A, p.IsStronglyCartesian A.hom (Q.obj A).hom)
    (hmap : ∀ {A B : Over (p.obj U)} (g : A ⟶ B), p.IsHomLift g.left (Q.map g).left) :
    Nonempty (Q ≅ Functor.Cleavage.SliceSection.Pullback.functor χ U) := by
  let V := Functor.Cleavage.SliceSection.Pullback.functor χ U
  let δ (A : Over (p.obj U)) : (Q.obj A).left ≅ (V.obj A).left :=
    @Functor.IsStronglyCartesian.domainIsoOfBaseIso _ _ _ _ p _ _ _ _ _ _ _ _
      (Iso.refl A.left) (Category.id_comp A.hom).symm
      (V.obj A).hom (Q.obj A).hom
      (Functor.Cleavage.SliceSection.Pullback.obj_hom_isStronglyCartesian χ U A)
      (hobj A)
  have hδ (A : Over (p.obj U)) : (δ A).hom ≫ (V.obj A).hom = (Q.obj A).hom := by
    letI := hobj A
    letI : p.IsStronglyCartesian A.hom (V.obj A).hom :=
      Functor.Cleavage.SliceSection.Pullback.obj_hom_isStronglyCartesian χ U A
    exact Functor.IsStronglyCartesian.fac p A.hom (V.obj A).hom
      (Category.id_comp A.hom).symm (Q.obj A).hom
  let e (A : Over (p.obj U)) : Q.obj A ≅ V.obj A := Over.isoMk (δ A) (hδ A)
  have he (A : Over (p.obj U)) : p.IsHomLift (𝟙 A.left) (e A).hom.left := by
    letI := hobj A
    letI : p.IsStronglyCartesian A.hom (V.obj A).hom :=
      Functor.Cleavage.SliceSection.Pullback.obj_hom_isStronglyCartesian χ U A
    change p.IsHomLift (𝟙 A.left) (δ A).hom
    dsimp [δ]
    infer_instance
  refine ⟨NatIso.ofComponents e ?_⟩
  intro A B g
  apply Over.OverMorphism.ext
  change (Q.map g).left ≫ (e B).hom.left = (e A).hom.left ≫ (V.map g).left
  letI := hmap g
  letI := he A
  letI := he B
  letI : p.IsHomLift g.left (V.map g).left :=
    Functor.Cleavage.SliceSection.map_isHomLift χ
      (Functor.Cleavage.SliceSection.Pullback.fiber (p := p) U) g
  letI : p.IsStronglyCartesian B.hom (V.obj B).hom :=
    Functor.Cleavage.SliceSection.Pullback.obj_hom_isStronglyCartesian χ U B
  apply Functor.IsStronglyCartesian.ext p B.hom (V.obj B).hom g.left
  rw [Category.assoc, Over.w, Over.w, Category.assoc, Over.w, Over.w]

variable {C C' : FiberedCategoryOver.{u, v, u, v} D.carrier}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of fibred categories sends the source cleavage pullback to a
cartesian lift in the target, after transporting the base slice along the
projection compatibility equality. Its maps lift the underlying slice maps. -/
theorem cleavagePullback_comparison_cartesian (f : C' ⟶ C) (U' : C'.total) :
    let E := Functor.inheritedRingedSiteHom.projection_obj
      (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U'
    let Q := Over.map (eqToHom E) ⋙
      Functor.Cleavage.SliceSection.Pullback.functor C'.chosenCleavage U' ⋙
      Over.post (FiberedCategoryOver.toFunctor f)
    (∀ A, C.p.IsStronglyCartesian A.hom (Q.obj A).hom) ∧
      (∀ {A B : Over (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))} (g : A ⟶ B),
        C.p.IsHomLift g.left (Q.map g).left) := by
  let F := FiberedCategoryOver.toCartesianBasedFunctor f
  let E := Functor.inheritedRingedSiteHom.projection_obj
    (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U'
  let Q := Over.map (eqToHom E) ⋙
    Functor.Cleavage.SliceSection.Pullback.functor C'.chosenCleavage U' ⋙
    Over.post (FiberedCategoryOver.toFunctor f)
  have overMap {R T : D.carrier} {a b : C.total} {k : R ⟶ T} {φ : a ⟶ b}
      (h : C.p.IsStronglyCartesian k φ) : C.p.IsStronglyCartesian (C.p.map φ) φ := by
    cases h.toIsHomLift
    exact h
  have transport {R T : D.carrier} {a b : C.total} {k : R ⟶ T} {φ : a ⟶ b}
      (h : C.p.IsStronglyCartesian (C.p.map φ) φ) (l : C.p.IsHomLift k φ) :
      C.p.IsStronglyCartesian k φ := by
    cases l
    exact h
  constructor
  · intro A
    have hs : C.p.IsStronglyCartesian (A.hom ≫ eqToHom E) (Q.obj A).hom :=
      CartesianBasedFunctor.Map.stronglyCartesianOfLift F _ _
        (Functor.Cleavage.SliceSection.Pullback.obj_hom_isStronglyCartesian
          C'.chosenCleavage U' ((Over.map (eqToHom E)).obj A))
    have hl : C.p.IsHomLift A.hom (Q.obj A).hom :=
      (IsHomLift.lift_comp_eqToHom_iff C.p A.hom (Q.obj A).hom E).mp hs.toIsHomLift
    exact transport (overMap hs) hl
  · intro A B g
    exact (CartesianBasedFunctor.Map.stronglyCartesianOfLift F g.left _
      (Functor.Cleavage.SliceSection.map_isStronglyCartesian C'.chosenCleavage
        (Functor.Cleavage.SliceSection.Pullback.fiber (p := C'.p) U')
        ((Over.map (eqToHom E)).map g))).toIsHomLift

variable (f : C' ⟶ C) (U' : C'.total)
variable [IsMorphismOfSites (C'.p.inheritedTopology D.siteTopology) D.siteTopology C'.p]
variable [IsMorphismOfSites (C.p.inheritedTopology D.siteTopology) D.siteTopology C.p]
variable [HasWeakSheafify (D.siteTopology.over (C'.p.obj U')) (Type (max u v))]
variable [IsMorphismOfSites
  (C'.p.inheritedTopology D.siteTopology)
  (C.p.inheritedTopology D.siteTopology)
  (FiberedCategoryOver.toFunctor f)]
variable [∀ Q : (Over U')ᵒᵖ ⥤ Type (max u v),
  (Over.post C'.p).op.HasLeftKanExtension Q]
variable [∀ Q : (Over ((FiberedCategoryOver.toFunctor f).obj U'))ᵒᵖ ⥤ Type (max u v),
  (Over.post C.p).op.HasLeftKanExtension Q]
variable [∀ Q : (Over U')ᵒᵖ ⥤ Type (max u v),
  (Over.post (FiberedCategoryOver.toFunctor f)).op.HasLeftKanExtension Q]
variable [PreservesFiniteLimits
  ((Over.post C'.p).sheafPullback
    (Type (max u v))
    ((C'.p.inheritedTopology D.siteTopology).over U')
    (D.siteTopology.over (C'.p.obj U')))]
variable [PreservesFiniteLimits
  ((Over.post C.p).sheafPullback
    (Type (max u v))
    ((C.p.inheritedTopology D.siteTopology).over ((FiberedCategoryOver.toFunctor f).obj U'))
    (D.siteTopology.over (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))))]
variable [PreservesFiniteLimits
  ((Over.post (FiberedCategoryOver.toFunctor f)).sheafPullback
    (Type (max u v))
    ((C'.p.inheritedTopology D.siteTopology).over U')
    ((C.p.inheritedTopology D.siteTopology).over ((FiberedCategoryOver.toFunctor f).obj U')))]

/-- The localized morphism of inherited topoi induced by a morphism of fibred categories. -/
@[stacks 08PB "localized inherited comparison"]
noncomputable def comparison : MorphismOfTopoiIn
    ((C.p.inheritedRingedSite.localization ((FiberedCategoryOver.toFunctor f).obj U')).siteTopology)
    ((C'.p.inheritedRingedSite.localization U').siteTopology) :=
  let F := FiberedCategoryOver.toCartesianBasedFunctor f
  letI : F.toFunctor.IsCocontinuous
      (C'.p.inheritedTopology D.siteTopology)
      (C.p.inheritedTopology D.siteTopology) :=
    CartesianBasedFunctor.inheritedTopology.isCocontinuous F D.siteTopology
  (Over.post F.toFunctor).morphismOfTopoiInOfCocontinuous
    ((C'.p.inheritedTopology D.siteTopology).over U')
    ((C.p.inheritedTopology D.siteTopology).over (F.toFunctor.obj U'))

/-- Transport between the two localizations of the base identified by projection compatibility. -/
@[stacks 08PB "base relocalization"]
noncomputable def baseRelocalization : MorphismOfTopoiIn
    ((D.localization (C'.p.obj U')).siteTopology)
    ((D.localization (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))).siteTopology) :=
  (Over.Site.morphismOfTopoi D.siteTopology
    (eqToHom (Functor.inheritedRingedSiteHom.projection_obj
      (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U')))

/-- The section at the target induced by a compatible section at the source. -/
@[stacks 08PB "induced target section"]
noncomputable def targetSection
    (σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)) :
    MorphismOfTopoiIn
      ((C.p.inheritedRingedSite.localization ((FiberedCategoryOver.toFunctor f).obj U')).siteTopology)
      ((D.localization (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))).siteTopology) :=
  MorphismOfTopoiIn.comp (comparison f U')
    (MorphismOfTopoiIn.comp σ' (baseRelocalization f U'))

/-- The four source conditions for a localized section and its induced target section. Keeping this
predicate named makes the retraction and inverse-image data reusable without exposing a positional
conjunction as the primary API. -/
@[stacks 08PB "localized section compatibility predicate"]
def IsCompatible
    (σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)) : Prop :=
  Nonempty ((MorphismOfTopoiIn.comp (projection C' U') σ').inverseImage ≅
      (MorphismOfTopoiIn.id ((D.localization (C'.p.obj U')).siteTopology)).inverseImage) ∧
    Nonempty ((MorphismOfTopoiIn.comp (projection C ((FiberedCategoryOver.toFunctor f).obj U'))
        (targetSection f U' σ')).inverseImage ≅
      (MorphismOfTopoiIn.id
        ((D.localization (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))).siteTopology)).inverseImage) ∧
    Nonempty (σ'⁻¹ ≅ projection C' U' _*) ∧
    Nonempty ((targetSection f U' σ')⁻¹ ≅
      projection C ((FiberedCategoryOver.toFunctor f).obj U') _*)

/-- The localized source section is a right inverse to the source projection. -/
@[stacks 08PB "source section retraction"]
theorem IsCompatible.projection_comp
    {σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)}
    (hσ : IsCompatible f U' σ') :
    Nonempty ((MorphismOfTopoiIn.comp (projection C' U') σ').inverseImage ≅
      (MorphismOfTopoiIn.id ((D.localization (C'.p.obj U')).siteTopology)).inverseImage) := hσ.1

/-- The induced target section is a right inverse to the target projection. -/
@[stacks 08PB "target section retraction"]
theorem IsCompatible.target_projection_comp
    {σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)}
    (hσ : IsCompatible f U' σ') :
    Nonempty ((MorphismOfTopoiIn.comp (projection C ((FiberedCategoryOver.toFunctor f).obj U'))
        (targetSection f U' σ')).inverseImage ≅
      (MorphismOfTopoiIn.id
        ((D.localization (C.p.obj ((FiberedCategoryOver.toFunctor f).obj U'))).siteTopology)).inverseImage) := hσ.2.1

/-- The inverse image of a compatible source section is the canonical projection pushforward. -/
@[stacks 08PB "source section inverse image"]
theorem IsCompatible.inverseImage_eq_projectionPushforward
    {σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)}
    (hσ : IsCompatible f U' σ') :
    Nonempty (σ'⁻¹ ≅ projection C' U' _*) := hσ.2.2.1

/-- The inverse image of the induced target section is the target projection pushforward. -/
@[stacks 08PB "target section inverse image"]
theorem IsCompatible.targetInverseImage_eq_projectionPushforward
    {σ' : MorphismOfTopoiIn
      ((C'.p.inheritedRingedSite.localization U').siteTopology)
      ((D.localization (C'.p.obj U')).siteTopology)}
    (hσ : IsCompatible f U' σ') :
    Nonempty ((targetSection f U' σ')⁻¹ ≅
      projection C ((FiberedCategoryOver.toFunctor f).obj U') _*) := hσ.2.2.2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 21.38.4 (08PB): the localized section attached to the source of a
morphism of fibred categories also gives the compatible localized section at
its target. -/
@[stacks 08PB]
theorem comparison_exists :
    ∃ σ' : MorphismOfTopoiIn
        ((C'.p.inheritedRingedSite.localization U').siteTopology)
        ((D.localization (C'.p.obj U')).siteTopology),
      IsCompatible f U' σ' := by
  let U := (FiberedCategoryOver.toFunctor f).obj U'
  let V' := Functor.Cleavage.SliceSection.Pullback.functor C'.chosenCleavage U'
  let V := Functor.Cleavage.SliceSection.Pullback.functor C.chosenCleavage U
  let J' := (C'.p.inheritedTopology D.siteTopology).over U'
  let J := (C.p.inheritedTopology D.siteTopology).over U
  let K' := D.siteTopology.over (C'.p.obj U')
  let K := D.siteTopology.over (C.p.obj U)
  let E := Functor.inheritedRingedSiteHom.projection_obj
    (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U'
  let Q := Over.map (eqToHom E) ⋙ V' ⋙ Over.post (FiberedCategoryOver.toFunctor f)
  let F := FiberedCategoryOver.toCartesianBasedFunctor f
  letI : C'.p.IsCocontinuous (C'.p.inheritedTopology D.siteTopology) D.siteTopology :=
    Functor.inheritedTopology.isCocontinuous C'.p D.siteTopology
  letI : C.p.IsCocontinuous (C.p.inheritedTopology D.siteTopology) D.siteTopology :=
    Functor.inheritedTopology.isCocontinuous C.p D.siteTopology
  letI : (FiberedCategoryOver.toFunctor f).IsCocontinuous
      (C'.p.inheritedTopology D.siteTopology) (C.p.inheritedTopology D.siteTopology) :=
    CartesianBasedFunctor.inheritedTopology.isCocontinuous F D.siteTopology
  letI : (Over.post C'.p).IsContinuous J' K' :=
    Functor.inheritedProjectionRingedSiteHom.localization_isContinuous (D := D) C'.p U'
  letI : (Over.post C.p).IsContinuous J K :=
    Functor.inheritedProjectionRingedSiteHom.localization_isContinuous (D := D) C.p U
  letI : (Over.post (FiberedCategoryOver.toFunctor f)).IsContinuous J' J :=
    Functor.inheritedRingedSiteHom.overPost_isContinuous (D := D)
      (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U'
  letI : V'.IsContinuous K' J' :=
    (Functor.Cleavage.SliceSection.Pullback.adjunction C'.chosenCleavage U').isContinuous_of_isCocontinuous J' K'
  letI : V.IsContinuous K J :=
    (Functor.Cleavage.SliceSection.Pullback.adjunction C.chosenCleavage U).isContinuous_of_isCocontinuous J K
  letI : (V' ⋙ Over.post (FiberedCategoryOver.toFunctor f)).IsContinuous K' J :=
    Functor.isContinuous_comp _ _ K' J' J
  letI : Q.IsContinuous K J := Functor.isContinuous_comp _ _ K K' J
  obtain ⟨σ', hσ'⟩ := projection_exists C' U'
  obtain ⟨eSource⟩ := hσ'.2
  have eSourceCont : σ'.inverseImage ≅ V'.sheafPushforwardContinuous (Type (max u v)) K' J' :=
    eSource ≪≫ (Functor.ContinuousRightAdjoint.pushforwardContinuousIso
      (Over.post C'.p) V' (Type (max u v))
      (Functor.Cleavage.SliceSection.Pullback.adjunction C'.chosenCleavage U')).symm
  letI : F.toFunctor.IsCocontinuous
      (C'.p.inheritedTopology D.siteTopology) (C.p.inheritedTopology D.siteTopology) :=
    CartesianBasedFunctor.inheritedTopology.isCocontinuous F D.siteTopology
  letI : (Over.post F.toFunctor).IsContinuous J' J :=
    Functor.inheritedRingedSiteHom.overPost_isContinuous (D := D)
      (FiberedCategoryOver.toFunctor f) (FiberedCategoryOver.comm f) U'
  have eComp : (comparison f U').inverseImage ≅
      (Over.post (FiberedCategoryOver.toFunctor f)).sheafPushforwardContinuous
        (Type (max u v)) J' J :=
    Functor.CocontinuousPullback.comparisonIso
      (Over.post (FiberedCategoryOver.toFunctor f)) J' J
  have eTargetQ : (targetSection f U' σ').inverseImage ≅
      Q.sheafPushforwardContinuous (Type (max u v)) K J :=
    Functor.isoWhiskerRight eComp _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight eSourceCont
        (baseRelocalization f U').inverseImage)
  have hQ := cleavagePullback_comparison_cartesian f U'
  obtain ⟨eQ⟩ := cleavagePullback_unique C.p C.chosenCleavage U Q hQ.1 hQ.2
  have eTargetV : (targetSection f U' σ').inverseImage ≅
      V.sheafPushforwardContinuous (Type (max u v)) K J :=
    eTargetQ ≪≫ Functor.sheafPushforwardContinuousIso eQ (Type (max u v)) K J
  have eπ : (projection C U).inverseImage ≅
      (Over.post C.p).sheafPushforwardContinuous (Type (max u v)) J K :=
    Functor.CocontinuousPullback.comparisonIso _ J K
  refine ⟨σ', hσ'.1, ?_, ⟨eSource⟩, ?_⟩
  · exact ⟨Functor.isoWhiskerRight eπ (targetSection f U' σ').inverseImage ≪≫
      Functor.isoWhiskerLeft _ eTargetV ≪≫
      Functor.sheafPushforwardContinuousComp'
        (A := Type (max u v)) (J := K) (K := J) (L := K)
        (eFG := Functor.Cleavage.SliceSection.Pullback.postIso C.chosenCleavage U) ≪≫
      Functor.sheafPushforwardContinuousId (Type (max u v)) K⟩
  · exact ⟨eTargetV ≪≫ Functor.ContinuousRightAdjoint.pushforwardContinuousIso
      (Over.post C.p) V (Type (max u v))
      (Functor.Cleavage.SliceSection.Pullback.adjunction C.chosenCleavage U)⟩

end Comparison

-- These morphisms use the canonical site constructions directly. In particular, base
-- relocalization only needs the underlying slice topos morphism, not a ring-structure lift.

end CategoryTheory.FiberedCategoryOver.LocalizedSection
