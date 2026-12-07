module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RepresentablePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TopologicalInvariance.Proof

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- If `f : X ⟶ Y` is an integral, universally injective, and surjective morphism
of algebraic spaces, base change along `f` induces an equivalence from the
spaces-étale site of `Y` to the spaces-étale site of `X`. -/
instance spacesEtalePullback.isEquivalence
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).IsEquivalence where
  faithful := spacesEtalePullback_faithful f
  full := spacesEtalePullback_full f
  essSurj := EtalePullbackDescent.spacesEtalePullback_essSurj f

/-- An integral, universally injective, surjective base change is faithful by
reflection through the étale equalizer open immersion (Stacks, Tag 05ZH). -/
instance spacesEtalePullback.faithful
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).Faithful :=
  spacesEtalePullback_faithful f

/-- An integral, universally injective, surjective base change is full by
open graph descent (Stacks, Tag 05ZH). -/
instance spacesEtalePullback.full
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).Full :=
  spacesEtalePullback_full f

set_option backward.isDefEq.respectTransparency false in
/-- The inverse equivalence preserves generating covers. The projection from
base change is surjective, and its naturality identifies the images of points.
The inverse equivalence is used only inside this proposition. -/
theorem spacesEtalePullback.inverse_precoverage_cover
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {U : spacesEtaleSite X} {R : Presieve U} (hR : R ∈ spacesEtalePrecoverage X U) :
    (Sieve.generate R).functorPushforward (Functor.asEquivalence (spacesEtalePullback f)).inverse ∈
      spacesEtaleTopology Y ((Functor.asEquivalence (spacesEtalePullback f)).inverse.obj U) := by
  let e := Functor.asEquivalence (spacesEtalePullback f)
  obtain ⟨I, hI, W, g, rfl, h⟩ := hR
  have cover : Presieve.ofArrows (fun i ↦ e.inverse.obj (W i))
      (fun i ↦ e.inverse.map (g i)) ∈ spacesEtalePrecoverage Y (e.inverse.obj U) := by
    refine ⟨I, hI, _, _, rfl, Set.eq_univ_of_forall fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := Surjective.spec f (Points.map (e.inverse.obj U).hom y)
    obtain ⟨t, ht, _⟩ := Points.exists_of_map_eq
      (CategoryTheory.IsPullback.of_hasPullback (e.inverse.obj U).hom f) y x hx.symm
    have hit : Points.map (e.counit.app U).left t ∈
        ⋃ i, Set.range (Points.map (g i).left) := by rw [h]; trivial
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hit
    let qU := CategoryTheory.Limits.pullback.fst (e.inverse.obj U).hom f
    let qW := CategoryTheory.Limits.pullback.fst (e.inverse.obj (W i)).hom f
    have w : (e.counitInv.app (W i)).left ≫ qW ≫ (e.inverse.map (g i)).left =
        (g i).left ≫ (e.counitInv.app U).left ≫ qU := by
      rw [← (spacesEtalePullback.projection_isPullback f (e.inverse.map (g i))).w]
      change (e.counitInv.app (W i)).left ≫ (e.functor.map (e.inverse.map (g i))).left ≫ qU = _
      have hn := congrArg (fun k ↦ k.left) (e.counitInv.naturality (g i))
      simpa only [Functor.id_map, Functor.comp_map, MorphismProperty.Comma.comp_left,
        Category.assoc] using! congrArg (fun k ↦ k ≫ qU) hn.symm
    refine Set.mem_iUnion.mpr ⟨i, Points.map qW
      (Points.map (e.counitInv.app (W i)).left z), ?_⟩
    have hi : Points.map (e.counitInv.app U).left
        (Points.map (e.counit.app U).left t) = t := by
      rw [← Points.map_comp]
      have hh : (e.counit.app U).left ≫ (e.counitInv.app U).left = 𝟙 _ := by
        rw [← MorphismProperty.Comma.comp_left, e.counitIso.hom_inv_id_app]
        rfl
      rw [hh, Points.map_id]
    have hw := congrArg (fun k ↦ Points.map k z) w
    simp only [Points.map_comp] at hw
    rw [hz, hi] at hw
    exact hw.trans ht
  apply (spacesEtaleTopology Y).superset_covering _
    (Precoverage.generate_mem_toGrothendieck cover)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro V a ⟨i⟩
  exact Sieve.image_mem_functorPushforward _ _ (Sieve.le_generate _ _ _ ⟨i⟩)

/-- An integral, universally injective, surjective base change preserves and
reflects covering sieves of the original point-generated topologies. -/
theorem spacesEtalePullback.covering_iff
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {U : spacesEtaleSite Y} (R : Sieve U) :
    R.functorPushforward (spacesEtalePullback f) ∈
      spacesEtaleTopology X ((spacesEtalePullback f).obj U) ↔
        R ∈ spacesEtaleTopology Y U := by
  let e := Functor.asEquivalence (spacesEtalePullback f)
  have le : spacesEtaleTopology X ≤ e.inverse.restrictedTopology (spacesEtaleTopology Y) := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro V T hT
    exact Functor.mem_restrictedTopology_of_functorPushforward_mem
      (spacesEtalePullback.inverse_precoverage_cover f hT)
  have cp : CoverPreserving (spacesEtaleTopology X) (spacesEtaleTopology Y) e.inverse :=
    ⟨fun hT ↦ Functor.mem_restrictedTopology_iff.mp (le _ hT)⟩
  constructor
  · intro hR
    have hc := (spacesEtaleTopology Y).pullback_stable (e.unit.app U) (cp.cover_preserve hR)
    change Sieve.pullback (e.unit.app U)
      ((R.functorPushforward e.functor).functorPushforward e.inverse) ∈
        spacesEtaleTopology Y U at hc
    rw [Sieve.pullback_functorPushforward_equivalence_eq e R] at hc
    exact hc
  · exact (spacesEtalePullback.coverPreserving f).cover_preserve

/-- Base change is a dense comparison of the original étale topologies. -/
instance spacesEtalePullback.isDenseSubsite
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).IsDenseSubsite (spacesEtaleTopology Y) (spacesEtaleTopology X) where
  functorPushforward_mem_iff := spacesEtalePullback.covering_iff f _

/-- Continuous restriction along this base change is an equivalence for arbitrary
coefficient categories. -/
instance spacesEtalePullback.sheafPushforward_isEquivalence
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (A : Type*) [Category* A] :
    ((spacesEtalePullback f).sheafPushforwardContinuous A
      (spacesEtaleTopology Y) (spacesEtaleTopology X)).IsEquivalence := by
  let e := Functor.asEquivalence (spacesEtalePullback f)
  letI : e.functor.IsCocontinuous (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
    inferInstanceAs ((spacesEtalePullback f).IsCocontinuous
      (spacesEtaleTopology Y) (spacesEtaleTopology X))
  letI : e.inverse.IsCocontinuous (spacesEtaleTopology X) (spacesEtaleTopology Y) :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving
      (spacesEtaleTopology X) (spacesEtaleTopology Y)).mpr
        (spacesEtalePullback.coverPreserving f)
  letI : e.inverse.IsDenseSubsite (spacesEtaleTopology X) (spacesEtaleTopology Y) :=
    e.isDenseSubsite_inverse_of_isCocontinuous (spacesEtaleTopology Y) (spacesEtaleTopology X)
  change (e.sheafCongr (spacesEtaleTopology Y) (spacesEtaleTopology X) A).inverse.IsEquivalence
  infer_instance

/-- An integral morphism of algebraic spaces is relatively representable. -/
theorem IsIntegralHom.relativelyRepresentable {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] : yoneda.relativelyRepresentable f :=
  sorry

/-- An object of the spaces-étale site is a scheme if and only if its base change
along an integral, universally injective, surjective morphism is a scheme. -/
theorem spacesEtalePullback.obj_isScheme_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (V : spacesEtaleSite Y) :
    IsScheme V.left ↔ IsScheme ((spacesEtalePullback f).obj V).left :=
  sorry

/-- An object of the spaces-étale site is affine if and only if its base change
along an integral, universally injective, surjective morphism is affine. -/
theorem spacesEtalePullback.obj_isAffine_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (V : spacesEtaleSite Y) :
    IsAffine V.left ↔ IsAffine ((spacesEtalePullback f).obj V).left :=
  sorry

/-- Base change along an integral, universally injective, surjective morphism
of algebraic spaces induces an equivalence of small étale sites. -/
instance smallEtalePullback.isEquivalence {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (smallEtalePullback f (IsIntegralHom.relativelyRepresentable f)).IsEquivalence :=
  sorry

/-- Base change along an integral morphism sends affine objects of the small
étale site to affine objects of the small étale site. -/
theorem affineEtaleObjects.map_smallEtalePullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIntegralHom f]
    (hf : yoneda.relativelyRepresentable f) (U : affineEtaleSite Y) :
    affineEtaleObjects X ((affineEtaleInclusion Y ⋙ smallEtalePullback f hf).obj U) :=
  sorry

/-- Base change along an integral morphism as a functor of affine étale sites. -/
def affineEtalePullback {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] (hf : yoneda.relativelyRepresentable f) :
    affineEtaleSite Y ⥤ affineEtaleSite X :=
  (affineEtaleObjects X).lift (affineEtaleInclusion Y ⋙ smallEtalePullback f hf)
    (affineEtaleObjects.map_smallEtalePullback f hf)

/-- Affine étale pullback commutes with the inclusions into the small étale sites
up to the canonical natural isomorphism. -/
def affineEtalePullback.comp_inclusion {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] (hf : yoneda.relativelyRepresentable f) :
    affineEtalePullback f hf ⋙ affineEtaleInclusion X ≅
      affineEtaleInclusion Y ⋙ smallEtalePullback f hf :=
  (affineEtaleObjects X).liftCompιIso (affineEtaleInclusion Y ⋙ smallEtalePullback f hf)
    (affineEtaleObjects.map_smallEtalePullback f hf)

/-- Base change along an integral, universally injective, surjective morphism
of algebraic spaces induces an equivalence of affine étale sites. -/
instance affineEtalePullback.isEquivalence {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (affineEtalePullback f (IsIntegralHom.relativelyRepresentable f)).IsEquivalence :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
