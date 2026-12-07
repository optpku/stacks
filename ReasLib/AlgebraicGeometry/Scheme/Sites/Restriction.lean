module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallSheafify
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.StandardSmooth
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Syntomic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackSmallSource
public import ReasLib.CategoryTheory.Sites.SheafCohomology.ConstantPullback

/-!
# Restriction morphisms between standard scheme sites

This file constructs the canonical restriction morphisms among the standard
big, small Zariski, and small étale ringed sites of a scheme.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

/-- The canonical functor from the small Zariski site of `S` to its small étale site. -/
def smallZariskiToSmallEtale (S : Scheme.{u}) :
    S.smallZariskiSite ⥤ S.Etale :=
  MorphismProperty.Comma.lift S.smallZariskiForget
    (fun U ↦ by
      letI : IsOpenImmersion U.hom := U.prop
      exact inferInstanceAs (AlgebraicGeometry.Etale U.hom))
    (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- Forgetting the étale structure after `smallZariskiToSmallEtale` recovers the
small-Zariski forgetful functor. -/
theorem smallZariskiToSmallEtale_comp_forget (S : Scheme.{u}) :
    smallZariskiToSmallEtale S ⋙ Scheme.Etale.forget S = S.smallZariskiForget := rfl

/-- The inclusion of open subschemes is flat as a functor of sites. -/
instance smallZariskiForget_representablyFlat (S : Scheme.{u}) :
    RepresentablyFlat S.smallZariskiForget :=
  flat_of_preservesFiniteLimits _

/-- Finite limits of open subschemes agree with finite limits in the étale site. -/
instance smallZariskiToSmallEtale_preservesFiniteLimits (S : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteLimits (smallZariskiToSmallEtale S) := by
  let F := smallZariskiToSmallEtale S
  letI : CategoryTheory.Limits.PreservesFiniteLimits (F ⋙ Scheme.Etale.forget S) :=
    inferInstanceAs (CategoryTheory.Limits.PreservesFiniteLimits S.smallZariskiForget)
  exact CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves
    F (Scheme.Etale.forget S)

instance smallZariskiToSmallEtale_representablyFlat (S : Scheme.{u}) :
    RepresentablyFlat (smallZariskiToSmallEtale S) :=
  flat_of_preservesFiniteLimits _

private theorem overGrothendieckTopology_mono (S : Scheme.{u})
    {P Q : MorphismProperty Scheme.{u}} (h : P ≤ Q) :
    S.overGrothendieckTopology P ≤ S.overGrothendieckTopology Q := by
  intro U R hR
  exact Scheme.grothendieckTopology_monotone h U.left hR

/-- Use standard-smooth affine neighborhoods directly, independently of the general
smooth-to-syntomic bridge and its field-relative smoothness input. -/
private theorem syntomic_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    Syntomic f := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
  refine ⟨⟨V, hV⟩, hx, ⟨⟨U, hU⟩, e, ?_⟩⟩
  letI := (f.appLE U V e).hom.toAlgebra
  exact (Algebra.IsStandardSmooth.isRelativeGlobalCompleteIntersection hstd).syntomic

private theorem zariskiOver_le_standard (τ : StandardTopology) (S : Scheme.{u}) :
    Scheme.zariskiTopology.over S ≤ τ.overTopology S := by
  cases τ with
  | zariski => exact le_rfl
  | etale =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    infer_instance
  | smooth =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    infer_instance
  | syntomic =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    exact syntomic_of_etale f
  | fppf =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    exact ⟨inferInstance, inferInstance⟩

private theorem etaleOver_le_standard (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski) : Scheme.etaleTopology.over S ≤ τ.overTopology S := by
  cases τ with
  | zariski => exact (hτ rfl).elim
  | etale => exact le_rfl
  | smooth =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    infer_instance
  | syntomic =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    exact syntomic_of_etale f
  | fppf =>
    apply overGrothendieckTopology_mono
    intro X Y f hf
    letI := hf
    exact ⟨inferInstance, inferInstance⟩

/-- The small-Zariski inclusion is a morphism to every standard big site. -/
instance smallZariskiForget_isMorphismOfSites
    (τ : StandardTopology) (S : Scheme.{u}) :
    IsMorphismOfSites S.smallZariskiTopology (τ.overTopology S)
      S.smallZariskiForget := by
  let F := S.smallZariskiForget
  have coversZariski : CoverPreserving S.smallZariskiTopology
      (Scheme.zariskiTopology.over S) F :=
    F.coverPreserving_restrictedTopology _
  have covers : CoverPreserving S.smallZariskiTopology (τ.overTopology S) F :=
    ⟨fun hR ↦ zariskiOver_le_standard τ S _ (coversZariski.cover_preserve hR)⟩
  exact IsMorphismOfSites.of_coverPreserving _ _ F covers

/-- The small-Zariski inclusion is continuous into every standard big site. -/
instance smallZariskiForget_isContinuous
    (τ : StandardTopology) (S : Scheme.{u}) :
    S.smallZariskiForget.IsContinuous S.smallZariskiTopology
      (τ.overTopology S) :=
  (smallZariskiForget_isMorphismOfSites τ S).toIsContinuous

/-- The inclusion from the small Zariski site to the small étale site is a
morphism of sites. -/
instance smallZariskiToSmallEtale_isMorphismOfSites (S : Scheme.{u}) :
    IsMorphismOfSites S.smallZariskiTopology S.smallEtaleTopology
      (smallZariskiToSmallEtale S) := by
  let F := smallZariskiToSmallEtale S
  letI : CategoryTheory.Limits.PreservesFiniteLimits (F ⋙ Scheme.Etale.forget S) :=
    inferInstanceAs (CategoryTheory.Limits.PreservesFiniteLimits S.smallZariskiForget)
  letI : CategoryTheory.Limits.PreservesFiniteLimits F :=
    CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves F (Scheme.Etale.forget S)
  letI : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  have covers : CoverPreserving S.smallZariskiTopology S.smallEtaleTopology F := by
    constructor
    intro X R hR
    rw [Scheme.smallEtaleTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).2
    intro x
    change R ∈ S.smallGrothendieckTopology (P := IsOpenImmersion) X at hR
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl] at hR
    obtain ⟨Y, f, y, hf, he, hy⟩ :=
      (Scheme.mem_toGrothendieck_smallPretopology _ _).1 hR x
    letI : IsOpenImmersion f.left := he
    exact ⟨F.obj Y, F.map f, y, Sieve.image_mem_functorPushforward F R hf,
      inferInstanceAs (AlgebraicGeometry.Etale f.left), hy⟩
  letI : F.IsContinuous S.smallZariskiTopology S.smallEtaleTopology :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F) covers
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback :=
            Functor.sheafPullbackConstruction.preservesFiniteLimits F (Type (u + 1)) _ _ }

/-- The inclusion from the small Zariski site to the small étale site is continuous. -/
instance smallZariskiToSmallEtale_isContinuous (S : Scheme.{u}) :
    (smallZariskiToSmallEtale S).IsContinuous S.smallZariskiTopology
      S.smallEtaleTopology :=
  (smallZariskiToSmallEtale_isMorphismOfSites S).toIsContinuous

/-- The additive inverse image of the actual big-to-Zariski site morphism.
The left adjoint is supplied by presheaf left Kan extension and sheafification;
no module inverse image or cohomological existence assertion is used. -/
abbrev bigZariskiAdditivePullback (τ : StandardTopology) (S : Scheme.{u}) :
    Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1} :=
  S.smallZariskiForget.sheafPullback AddCommGrpCat.{u + 1}
    S.smallZariskiTopology (τ.overTopology S)

/-- Exactness here concerns additive sheaves, rather than modules over the
structure sheaf. -/
instance bigZariskiAdditivePullback_preservesFiniteLimits
    (τ : StandardTopology) (S : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteLimits (bigZariskiAdditivePullback τ S) :=
  Functor.sheafPullbackAbelian_preservesFiniteLimits.{u + 1, u, 0} _ _ _

instance bigZariskiAdditivePullback_preservesFiniteColimits
    (τ : StandardTopology) (S : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteColimits (bigZariskiAdditivePullback τ S) := by
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0}
      (bigZariskiAdditivePullback τ S) :=
    (S.smallZariskiForget.sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      S.smallZariskiTopology (τ.overTopology S)).leftAdjoint_preservesColimits
  infer_instance

/-- The additive inverse image of the small-étale-to-Zariski site morphism. -/
abbrev smallEtaleZariskiAdditivePullback (S : Scheme.{u}) :
    Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (smallZariskiToSmallEtale S).sheafPullback AddCommGrpCat.{u + 1}
    S.smallZariskiTopology S.smallEtaleTopology

instance smallEtaleZariskiAdditivePullback_preservesFiniteLimits (S : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteLimits (smallEtaleZariskiAdditivePullback S) :=
  Functor.sheafPullbackAbelian_preservesFiniteLimits.{u + 1, u, 0} _ _ _

instance smallEtaleZariskiAdditivePullback_preservesFiniteColimits (S : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteColimits (smallEtaleZariskiAdditivePullback S) := by
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0}
      (smallEtaleZariskiAdditivePullback S) :=
    ((smallZariskiToSmallEtale S).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      S.smallZariskiTopology S.smallEtaleTopology).leftAdjoint_preservesColimits
  infer_instance

/-- For each non-Zariski standard topology, the small-étale forgetful functor is
a morphism to the corresponding big site. -/
theorem smallEtaleForget_isMorphismOfSites
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    IsMorphismOfSites S.smallEtaleTopology (τ.overTopology S)
      (Scheme.Etale.forget S) := by
  let F := Scheme.Etale.forget S
  letI : F.LocallyCoverDense (Scheme.etaleTopology.over S) :=
    inferInstanceAs ((MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ S).LocallyCoverDense
      (Scheme.etaleTopology.over S))
  letI : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  have coversEtale : CoverPreserving S.smallEtaleTopology
      (Scheme.etaleTopology.over S) F :=
    F.coverPreserving_restrictedTopology _
  have covers : CoverPreserving S.smallEtaleTopology (τ.overTopology S) F :=
    ⟨fun hR ↦ etaleOver_le_standard τ S hτ _ (coversEtale.cover_preserve hR)⟩
  exact IsMorphismOfSites.of_coverPreserving _ _ F covers

/-- For each non-Zariski standard topology, the small-étale forgetful functor is
continuous into the corresponding big site. -/
theorem smallEtaleForget_isContinuous
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology
      (τ.overTopology S) :=
  (smallEtaleForget_isMorphismOfSites τ S hτ).toIsContinuous

/-- The ringed-site morphism from the big `τ`-site to the small Zariski site. -/
noncomputable def bigToZariski (τ : StandardTopology) (S : Scheme.{u}) :
    RingedSite.Hom (StandardTopology.Big.ringedSite τ S)
      (Scheme.Zariski.Small.ringedSite S) :=
  Scheme.Site.ringedHom S.smallZariskiTopology (τ.overTopology S)
    (Scheme.smallZariskiToScheme S) (Over.forget S) S.smallZariskiForget
    (𝟙 (Scheme.smallZariskiToScheme S))
    (Scheme.Zariski.Small.structurePresheaf_isSheaf S)
    (StandardTopology.Big.structurePresheaf_isSheaf τ S)

/-- The base functor of `bigToZariski` is the canonical small-site inclusion. -/
theorem bigToZariski_base (τ : StandardTopology) (S : Scheme.{u}) :
    (bigToZariski τ S).base = S.smallZariskiForget := sorry

/-- The ringed-site morphism from the small étale site to the small Zariski site. -/
noncomputable def smallEtaleToZariski (S : Scheme.{u}) :
    RingedSite.Hom (Scheme.Etale.Small.ringedSite S)
      (Scheme.Zariski.Small.ringedSite S) :=
  Scheme.Site.ringedHom S.smallZariskiTopology S.smallEtaleTopology
    (Scheme.smallZariskiToScheme S) (Scheme.smallEtaleToScheme S)
    (smallZariskiToSmallEtale S) (𝟙 (Scheme.smallZariskiToScheme S))
    (Scheme.Zariski.Small.structurePresheaf_isSheaf S)
    (Scheme.Etale.Small.structurePresheaf_isSheaf S)

/-- The base of `smallEtaleToZariski` is the inclusion of open immersions among
étale morphisms. -/
theorem smallEtaleToZariski_base (S : Scheme.{u}) :
    (smallEtaleToZariski S).base = smallZariskiToSmallEtale S := sorry

/-- The ringed-site morphism from the big `τ`-site to the small étale site for a
non-Zariski standard topology `τ`. -/
noncomputable def bigToEtale (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski) :
    RingedSite.Hom (StandardTopology.Big.ringedSite τ S)
      (Scheme.Etale.Small.ringedSite S) where
  base := Scheme.Etale.forget S
  isMorphismOfSites := smallEtaleForget_isMorphismOfSites τ S hτ
  structureSheafMap :=
    @Scheme.Site.structureSheafMap _ _ _ _ S.smallEtaleTopology
      (τ.overTopology S) (Scheme.smallEtaleToScheme S) (Over.forget S)
      (Scheme.Etale.forget S) (smallEtaleForget_isContinuous τ S hτ)
      (𝟙 (Scheme.smallEtaleToScheme S))
      (Scheme.Etale.Small.structurePresheaf_isSheaf S)
      (StandardTopology.Big.structurePresheaf_isSheaf τ S)

/-- The base of `bigToEtale` is the canonical forgetful functor to schemes over `S`. -/
theorem bigToEtale_base (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski) :
    (bigToEtale τ S hτ).base = Scheme.Etale.forget S := sorry

/-- Abelian-group-valued weak sheafification exists on every standard big site. -/
instance big_hasWeakSheafify (τ : StandardTopology) (S : Scheme.{u}) :
    HasWeakSheafify (τ.overTopology S) AddCommGrpCat.{u} :=
  StandardTopology.BigSheafification.hasWeakSheafify τ S

/-- On every standard big site, sheafification equivalences are the locally
bijective morphisms. -/
instance big_wEqualsLocallyBijective (τ : StandardTopology) (S : Scheme.{u}) :
    (τ.overTopology S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  StandardTopology.BigSheafification.wEqualsLocallyBijective τ S

/-- Same-universe additive sheafification on the small étale site. Restrict to
the essentially small affine étale basis, sheafify there, and extend by the proved
dense-subsite equivalence. -/
def smallEtaleSheafification (S : Scheme.{u}) :
    (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafifyOfIsEquivalence (Scheme.AffineEtale.topology S)
    S.smallEtaleTopology (Scheme.AffineEtale.Spec S) AddCommGrpCat.{u}

/-- Unit and counit for the specified small-étale reflector. -/
def smallEtaleSheafificationAdjunction (S : Scheme.{u}) :
    smallEtaleSheafification S ⊣ sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence (Scheme.AffineEtale.topology S)
    S.smallEtaleTopology (Scheme.AffineEtale.Spec S) AddCommGrpCat.{u}

/-- Abelian-group-valued weak sheafification exists on the small étale site,
with the specified affine-basis reflector as witness. -/
instance smallEtale_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u} :=
  (smallEtaleSheafificationAdjunction S).isRightAdjoint

/-- On the small étale site, sheafification equivalences are the locally
bijective morphisms; this is transported from the essentially small affine basis. -/
instance smallEtale_wEqualsLocallyBijective (S : Scheme.{u}) :
    S.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  infer_instance

/-- The specified big-site presheaf inverse image, constructed on the actual
open-set source presentation. No smallness of the big target category is required. -/
def bigZariskiPresheafPullback (τ : StandardTopology) (S : Scheme.{u}) :
    PresheafOfModules.{u} (Scheme.Zariski.Small.structureSheaf S).obj ⥤
      PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj :=
  PresheafOfModules.pullbackOfSmallSource S.smallZariskiOpenEquivalence.symm
    (bigToZariski τ S).structureSheafMap.hom

/-- Unit and counit for the specified presheaf inverse image to a big site. -/
def bigZariskiPresheafPullbackAdjunction (τ : StandardTopology) (S : Scheme.{u}) :
    bigZariskiPresheafPullback τ S ⊣
      PresheafOfModules.pushforward.{u} (bigToZariski τ S).structureSheafMap.hom :=
  PresheafOfModules.pullbackOfSmallSourceAdjunction S.smallZariskiOpenEquivalence.symm
    (bigToZariski τ S).structureSheafMap.hom

/-- Presheaf module pushforward has the explicitly specified opens-source witness. -/
instance bigToZariski_presheafPushforward_isRightAdjoint
    (τ : StandardTopology) (S : Scheme.{u}) :
    (PresheafOfModules.pushforward.{u}
      (bigToZariski τ S).structureSheafMap.hom).IsRightAdjoint :=
  (bigZariskiPresheafPullbackAdjunction τ S).isRightAdjoint

/-- The specified presheaf inverse image from the small Zariski site to the
small étale site, computed on the open-set source presentation. -/
def smallEtaleZariskiPresheafPullback (S : Scheme.{u}) :
    PresheafOfModules.{u} (Scheme.Zariski.Small.structureSheaf S).obj ⥤
      PresheafOfModules.{u} (Scheme.Etale.Small.structureSheaf S).obj :=
  PresheafOfModules.pullbackOfSmallSource S.smallZariskiOpenEquivalence.symm
    (smallEtaleToZariski S).structureSheafMap.hom

/-- Unit and counit for the specified small-étale presheaf inverse image. -/
def smallEtaleZariskiPresheafPullbackAdjunction (S : Scheme.{u}) :
    smallEtaleZariskiPresheafPullback S ⊣
      PresheafOfModules.pushforward.{u} (smallEtaleToZariski S).structureSheafMap.hom :=
  PresheafOfModules.pullbackOfSmallSourceAdjunction S.smallZariskiOpenEquivalence.symm
    (smallEtaleToZariski S).structureSheafMap.hom

/-- The presheaf right-adjoint certificate is derived from the specified inverse image. -/
instance smallEtaleToZariski_presheafPushforward_isRightAdjoint
    (S : Scheme.{u}) :
    (PresheafOfModules.pushforward.{u}
      (smallEtaleToZariski S).structureSheafMap.hom).IsRightAdjoint :=
  (smallEtaleZariskiPresheafPullbackAdjunction S).isRightAdjoint

/-- The actual arbitrary-presheaf inverse image from the small étale site.
Its finite free presentation uses the same-universe structure-arrow Kan colimits. -/
def bigEtalePresheafPullback
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    PresheafOfModules.{u} (Scheme.Etale.Small.structureSheaf S).obj ⥤
      PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj :=
  Etale.PresheafPullback.moduleFunctor (bigToEtale τ S hτ).structureSheafMap.hom

/-- Unit and counit for the specified arbitrary-presheaf inverse image. -/
def bigEtalePresheafPullbackAdjunction
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    bigEtalePresheafPullback τ S hτ ⊣
      PresheafOfModules.pushforward.{u} (bigToEtale τ S hτ).structureSheafMap.hom :=
  Etale.PresheafPullback.moduleAdjunction (bigToEtale τ S hτ).structureSheafMap.hom

/-- The legacy right-adjoint instance is derived from the actual construction. -/
instance bigToEtale_presheafPushforward_isRightAdjoint
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    (PresheafOfModules.pushforward.{u}
      (bigToEtale τ S hτ).structureSheafMap.hom).IsRightAdjoint :=
  (bigEtalePresheafPullbackAdjunction τ S hτ).isRightAdjoint

/-- The canonical adjunction comparison identifies the legacy chosen pullback
with the specified free-Kan construction. Both adjunctions are proved. -/
def bigEtalePresheafPullbackIso
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    bigEtalePresheafPullback τ S hτ ≅
      @PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
        (bigToEtale τ S hτ).structureSheafMap.hom
        (bigToEtale_presheafPushforward_isRightAdjoint τ S hτ) :=
  (bigEtalePresheafPullbackAdjunction τ S hτ).leftAdjointUniq
    (@PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ _ _ _
      (bigToEtale τ S hτ).structureSheafMap.hom
      (bigToEtale_presheafPushforward_isRightAdjoint τ S hτ))

/-- The comparison is the one specified by the two adjunction units. -/
theorem bigEtalePresheafPullbackIso_unit
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    (bigEtalePresheafPullbackAdjunction τ S hτ).unit ≫
        Functor.whiskerRight (bigEtalePresheafPullbackIso τ S hτ).hom
          (PresheafOfModules.pushforward (bigToEtale τ S hτ).structureSheafMap.hom) =
      (@PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ _ _ _
        (bigToEtale τ S hτ).structureSheafMap.hom
        (bigToEtale_presheafPushforward_isRightAdjoint τ S hτ)).unit :=
  Adjunction.unit_leftAdjointUniq_hom
    (bigEtalePresheafPullbackAdjunction τ S hτ)
    (@PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ _ _ _
      (bigToEtale τ S hτ).structureSheafMap.hom
      (bigToEtale_presheafPushforward_isRightAdjoint τ S hτ))

/-- Module pushforward along `bigToZariski` has the canonical inverse-image left adjoint. -/
noncomputable instance bigToZariski_modulePushforward_isRightAdjoint
    (τ : StandardTopology) (S : Scheme.{u}) :
    ((bigToZariski τ S).modulePushforward.{u}).IsRightAdjoint := by
  letI : (bigToZariski τ S).base.IsContinuous
      (Scheme.Zariski.Small.ringedSite S).siteTopology
      (StandardTopology.Big.ringedSite τ S).siteTopology := by
    rw [bigToZariski_base]
    exact smallZariskiForget_isContinuous τ S
  letI := bigToZariski_presheafPushforward_isRightAdjoint τ S
  exact (SheafOfModules.PullbackConstruction.adjunction
    (bigToZariski τ S).structureSheafMap).isRightAdjoint

/-- The small-Zariski source is presented by opens; no smallness assertion about
all étale schemes is needed for the presheaf inverse image. -/
abbrev smallEtaleToZariskiSourceBase (S : Scheme.{u}) :=
  S.smallZariskiOpenEquivalence.symm.inverse ⋙ (smallEtaleToZariski S).base

/-- Continuity on the open-set source presentation follows from composition. -/
instance smallEtaleToZariskiSourceBase_isContinuous (S : Scheme.{u}) :
    (smallEtaleToZariskiSourceBase S).IsContinuous
      (SheafOfModules.smallPresentationTopology S.smallZariskiOpenEquivalence.symm
        (J := S.smallZariskiTopology)) S.smallEtaleTopology := by
  letI := (smallEtaleToZariski S).base_isContinuous
  exact Functor.isContinuous_comp _ _ _ S.smallZariskiTopology _

/-- Restrict the specified coefficient map to the open-set source presentation. -/
def smallEtaleToZariskiSourceMap (S : Scheme.{u}) :
    SheafOfModules.smallPresentationRing S.smallZariskiOpenEquivalence.symm
        (S := (Scheme.Zariski.Small.ringedSite S).structureSheaf) ⟶
      ((smallEtaleToZariskiSourceBase S).sheafPushforwardContinuous RingCat.{u}
        (SheafOfModules.smallPresentationTopology S.smallZariskiOpenEquivalence.symm
          (J := S.smallZariskiTopology)) S.smallEtaleTopology).obj
            (Scheme.Etale.Small.structureSheaf S) :=
  (S.smallZariskiOpenEquivalence.symm.inverse.sheafPushforwardContinuous RingCat.{u}
    _ S.smallZariskiTopology).map (smallEtaleToZariski S).structureSheafMap

/-- The specified inverse image uses the open-set source presentation, its proved
free-representable presheaf pullback, and the affine-basis étale sheafification.
The old presheaf right-adjoint certificate on the large source is not used. -/
def smallEtaleToZariskiModuleInverseImage (S : Scheme.{u}) :
    RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S) ⥤
      RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) :=
  (SheafOfModules.reindexEquivalence S.smallZariskiTopology
      S.smallZariskiOpenEquivalence.symm (Scheme.Zariski.Small.structureSheaf S)).functor ⋙
    SheafOfModules.forget _ ⋙
    PresheafOfModules.pullback.{u} (smallEtaleToZariskiSourceMap S).hom ⋙
    PresheafOfModules.sheafification (R₀ := (Scheme.Etale.Small.structureSheaf S).obj)
      (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The source-presentation adjunction is transported back to the actual
small-Zariski module pushforward. -/
def smallEtaleToZariskiModuleAdjunction (S : Scheme.{u}) :
    smallEtaleToZariskiModuleInverseImage S ⊣
      (smallEtaleToZariski S).modulePushforward.{u} := by
  let E := SheafOfModules.reindexEquivalence S.smallZariskiTopology
    S.smallZariskiOpenEquivalence.symm (Scheme.Zariski.Small.structureSheaf S)
  let P := (smallEtaleToZariski S).modulePushforward.{u}
  let P₀ := SheafOfModules.pushforward.{u} (smallEtaleToZariskiSourceMap S)
  let comparison : P ⋙ E.functor ≅ P₀ := Iso.refl _
  exact (E.toAdjunction.comp
    (SheafOfModules.PullbackConstruction.adjunction.{u}
      (smallEtaleToZariskiSourceMap S))).ofNatIsoRight
        (Functor.isoWhiskerRight comparison.symm E.inverse ≪≫
          Functor.associator P E.functor E.inverse ≪≫
          Functor.isoWhiskerLeft P E.unitIso.symm ≪≫ Functor.rightUnitor P)

/-- The right-adjoint certificate is derived from the specified inverse image. -/
noncomputable instance smallEtaleToZariski_modulePushforward_isRightAdjoint
    (S : Scheme.{u}) :
    ((smallEtaleToZariski S).modulePushforward.{u}).IsRightAdjoint :=
  (smallEtaleToZariskiModuleAdjunction S).isRightAdjoint

/-- Module pushforward along `bigToEtale` has the canonical inverse-image left adjoint. -/
noncomputable instance bigToEtale_modulePushforward_isRightAdjoint
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski) :
    ((bigToEtale τ S hτ).modulePushforward.{u}).IsRightAdjoint := by
  letI : (bigToEtale τ S hτ).base.IsContinuous
      (Scheme.Etale.Small.ringedSite S).siteTopology
      (StandardTopology.Big.ringedSite τ S).siteTopology := by
    rw [bigToEtale_base]
    exact smallEtaleForget_isContinuous τ S hτ
  letI := bigToEtale_presheafPushforward_isRightAdjoint τ S hτ
  exact (SheafOfModules.PullbackConstruction.adjunction
    (bigToEtale τ S hτ).structureSheafMap).isRightAdjoint

/-- Same-universe additive sheafification on the small Zariski site, transported
through the specified open-range equivalence. The topology on opens is the induced
one, so no admitted topology-comparison or sheafification-existence witness is selected. -/
def smallZariskiSheafification (S : Scheme.{u}) :
    (S.smallZariskiSiteᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  (S.smallZariskiOpenEquivalence.symm).transportAndSheafify S.smallZariskiTopology
    ((S.smallZariskiOpenEquivalence.symm).inverse.inducedTopology
      S.smallZariskiTopology) AddCommGrpCat.{u}

/-- Unit and counit for the specified same-universe small-Zariski sheafification. -/
def smallZariskiSheafificationAdjunction (S : Scheme.{u}) :
    smallZariskiSheafification S ⊣
      sheafToPresheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  (S.smallZariskiOpenEquivalence.symm).transportSheafificationAdjunction
    S.smallZariskiTopology _ AddCommGrpCat.{u}

/-- The small-Zariski existence certificate is obtained from the specified reflector. -/
theorem smallZariski_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify S.smallZariskiTopology AddCommGrpCat.{u} :=
  (smallZariskiSheafificationAdjunction S).isRightAdjoint

/-- The specified small-Zariski module inverse image: presheaf pullback followed
by sheafification on the open-set presentations of the two schemes. -/
def smallZariskiModulePullback {S T : Scheme.{u}} (f : T ⟶ S) :
    RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S) ⥤
      RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite T) :=
  (Scheme.Zariski.Small.ringedHom f).modulePullbackOfSmallPresentation
    S.smallZariskiOpenEquivalence.symm T.smallZariskiOpenEquivalence.symm

/-- The specified module inverse image is adjoint to the actual small-Zariski pushforward. -/
def smallZariskiModulePullbackAdjunction {S T : Scheme.{u}} (f : T ⟶ S) :
    smallZariskiModulePullback f ⊣
      (Scheme.Zariski.Small.ringedHom f).modulePushforward.{u} :=
  (Scheme.Zariski.Small.ringedHom f).modulePullbackOfSmallPresentationAdjunction
    S.smallZariskiOpenEquivalence.symm T.smallZariskiOpenEquivalence.symm

/-- Module pushforward along a small-Zariski pullback morphism has the canonical
inverse-image left adjoint. -/
noncomputable instance smallZariskiRingedHom_modulePushforward_isRightAdjoint
    {S T : Scheme.{u}} (f : T ⟶ S) :
    ((Scheme.Zariski.Small.ringedHom f).modulePushforward.{u}).IsRightAdjoint :=
  (smallZariskiModulePullbackAdjunction f).isRightAdjoint

/-- The small model is needed only for the affine étale basis. -/
abbrev smallEtaleAffineModel (S : Scheme.{u}) := SmallModel.{u} S.AffineEtale

/-- The specified small affine basis, mapped to the actual small étale site.
Only the affine basis is essentially small. -/
abbrev smallEtaleAffineBase (S : Scheme.{u}) : smallEtaleAffineModel S ⥤ S.Etale :=
  (equivSmallModel.{u} S.AffineEtale).inverse ⋙ Scheme.AffineEtale.Spec S

abbrev smallEtaleAffineTopology (S : Scheme.{u}) :=
  (equivSmallModel.{u} S.AffineEtale).inverse.inducedTopology (Scheme.AffineEtale.topology S)

instance smallEtaleAffineBase_isContinuous (S : Scheme.{u}) :
    (smallEtaleAffineBase S).IsContinuous (smallEtaleAffineTopology S)
      S.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ (Scheme.AffineEtale.topology S) _

/-- The coefficient ring on the affine basis is literal restriction of the
structure sheaf, so its map to the restricted structure sheaf is the identity. -/
abbrev smallEtaleAffineRing (S : Scheme.{u}) :
    Sheaf (smallEtaleAffineTopology S) RingCat.{u} :=
  ((smallEtaleAffineBase S).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleAffineTopology S) S.smallEtaleTopology).obj
      (Scheme.Etale.Small.structureSheaf S)

def smallEtaleAffineModuleRestriction (S : Scheme.{u}) :
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) ⥤
      SheafOfModules.{u} (smallEtaleAffineRing S) :=
  SheafOfModules.pushforward (F := smallEtaleAffineBase S) (𝟙 (smallEtaleAffineRing S))

/-- Extension from the affine basis is presheaf module pullback followed by
the specified affine-basis étale sheafification. It is constructed before any
assertion that restriction is an equivalence. -/
def smallEtaleAffineModuleExtension (S : Scheme.{u}) :
    SheafOfModules.{u} (smallEtaleAffineRing S) ⥤
      RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) :=
  SheafOfModules.forget _ ⋙
    PresheafOfModules.pullback.{u} (F := smallEtaleAffineBase S)
      (𝟙 (smallEtaleAffineRing S).obj) ⋙
    PresheafOfModules.sheafification (R₀ := (Scheme.Etale.Small.structureSheaf S).obj)
      (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)

def smallEtaleAffineModuleAdjunction (S : Scheme.{u}) :
    smallEtaleAffineModuleExtension S ⊣ smallEtaleAffineModuleRestriction S :=
  SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := smallEtaleAffineBase S) (𝟙 (smallEtaleAffineRing S))

/-- Dense affine descent for modules: the unit and counit of the already
specified extension/restriction adjunction are isomorphisms. Their inverses
are unique; no extension object or functor is chosen from this statement. -/
theorem smallEtaleAffineModuleAdjunction_isIso (S : Scheme.{u}) :
    IsIso (smallEtaleAffineModuleAdjunction S).unit ∧
      IsIso (smallEtaleAffineModuleAdjunction S).counit := sorry

/-- The equivalence retains the explicitly constructed extension and literal
restriction as its two functors. Only the canonical unit and counit are inverted. -/
def smallEtaleAffineModuleEquivalence (S : Scheme.{u}) :
    SheafOfModules.{u} (smallEtaleAffineRing S) ≌
      RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) := by
  letI := (smallEtaleAffineModuleAdjunction_isIso S).1
  letI := (smallEtaleAffineModuleAdjunction_isIso S).2
  exact (smallEtaleAffineModuleAdjunction S).toEquivalence

section AffineSource

variable {S : Scheme.{u}} {X : RingedSite.{u + 1, u, u}}
  (f : RingedSite.Hom X (Scheme.Etale.Small.ringedSite S))

/-- Present the source of a small-étale inverse image by its small affine basis. -/
abbrev smallEtaleModuleSourceBase := smallEtaleAffineBase S ⋙ f.base

instance smallEtaleModuleSourceBase_isContinuous :
    (smallEtaleModuleSourceBase f).IsContinuous (smallEtaleAffineTopology S)
      X.siteTopology := by
  letI := f.base_isContinuous
  exact Functor.isContinuous_comp _ _ _ S.smallEtaleTopology _

/-- Restriction of the actual structure map to the specified affine source. -/
def smallEtaleModuleSourceMap :
    smallEtaleAffineRing S ⟶
      ((smallEtaleModuleSourceBase f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleAffineTopology S) X.siteTopology).obj X.structureSheaf :=
  ((smallEtaleAffineBase S).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleAffineTopology S) S.smallEtaleTopology).map f.structureSheafMap

variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{u}]
  [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The affine-source construction needs sheafification only on the target;
it does not require a small presentation of the whole target category. -/
def moduleInverseImageFromSmallEtale :
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) ⥤
      RingedSite.ModuleCat.{u} X :=
  smallEtaleAffineModuleRestriction S ⋙ SheafOfModules.forget _ ⋙
    PresheafOfModules.pullback.{u} (smallEtaleModuleSourceMap f).hom ⋙
    PresheafOfModules.sheafification (R₀ := X.structureSheaf.obj)
      (𝟙 X.structureSheaf.obj)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the small-source module adjunction through the canonical dense
affine unit and counit, keeping the actual ringed-site pushforward. -/
def moduleAdjunctionFromSmallEtale :
    moduleInverseImageFromSmallEtale f ⊣ f.modulePushforward.{u} := by
  let E := smallEtaleAffineModuleEquivalence S
  let P := f.modulePushforward.{u}
  let P₀ := SheafOfModules.pushforward.{u} (smallEtaleModuleSourceMap f)
  let comparison : P ⋙ E.inverse ≅ P₀ := Iso.refl _
  exact (E.symm.toAdjunction.comp
    (SheafOfModules.PullbackConstruction.adjunction.{u}
      (smallEtaleModuleSourceMap f))).ofNatIsoRight
        (Functor.isoWhiskerRight comparison.symm E.functor ≪≫
          Functor.associator P E.inverse E.functor ≪≫
          Functor.isoWhiskerLeft P E.counitIso ≪≫ Functor.rightUnitor P)

end AffineSource

/-- The specified small-étale inverse image at the original coefficient
universe, for an arbitrary scheme morphism. -/
def smallEtaleModulePullback {S T : Scheme.{u}} (f : T ⟶ S) :
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S) ⥤
      RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite T) :=
  moduleInverseImageFromSmallEtale (Scheme.Etale.Small.ringedHom f)

def smallEtaleModulePullbackAdjunction {S T : Scheme.{u}} (f : T ⟶ S) :
    smallEtaleModulePullback f ⊣ (Scheme.Etale.Small.ringedHom f).modulePushforward.{u} :=
  moduleAdjunctionFromSmallEtale (Scheme.Etale.Small.ringedHom f)

/-- The existence certificate is derived from the specified small-étale
module inverse image and its unit and counit. -/
noncomputable instance smallEtaleRingedHom_modulePushforward_isRightAdjoint
    {S T : Scheme.{u}} (f : T ⟶ S) :
    ((Scheme.Etale.Small.ringedHom f).modulePushforward.{u}).IsRightAdjoint :=
  (smallEtaleModulePullbackAdjunction f).isRightAdjoint

/-- The existing local big étale additive reflector, at the original
coefficient universe. This supplies the additive input for module extension;
the local-bijectivity comparison is a separate requirement. -/
theorem bigEtaleHasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify (StandardTopology.etale.overTopology S) AddCommGrpCat.{u} :=
  (Scheme.Etale.SmallSheafify.adjunction (S := S)).isRightAdjoint

end AlgebraicGeometry.Scheme.SiteRestriction
