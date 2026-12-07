module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.CohomologyComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.H
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison

/-!
# Slice topologies of chosen big h sites

This module defines the topology induced on a slice of a chosen presentation
of the big h site, and restriction of ambient h sheaves to that slice.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

universe u v w t

namespace AlgebraicGeometry.ChosenBigHSite

/-- The big h topology over a represented base is the slice topology of the
chosen big h site. -/
def bigTopology (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    GrothendieckTopology (Over S) :=
  X.toGrothendieck.over S

/-- The big h topology over `S` is the slice of the chosen ambient topology. -/
theorem bigTopology_def (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    bigTopology X S = X.toGrothendieck.over S := rfl

/-- The chosen presentation sends covering sieves to ambient h covering sieves. -/
theorem toScheme_coverPreserving (X : ChosenBigHSite.{u, v}) :
    CoverPreserving X.toGrothendieck Scheme.hPrecoverage.toGrothendieck X.toScheme := by
  constructor
  intro U R hR
  obtain ⟨Q, hQ, hQR⟩ := hR
  obtain ⟨𝒰, h𝒰⟩ := X.spec.covering_exists_cover hQ
  apply Scheme.hPrecoverage.toGrothendieck.superset_covering _
    (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀)
  change Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ≤ _
  rw [← h𝒰]
  calc
    Sieve.generate (Q.map X.toScheme) ≤
        Sieve.generate (R.arrows.map X.toScheme) :=
      Sieve.generate_mono (Presieve.map_monotone hQR)
    _ = R.functorPushforward X.toScheme := by
      rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_sieve]

/-- The canonical inclusion of the chosen slice into the ambient scheme slice
is continuous. In particular, restriction of an ambient h sheaf is a sheaf. -/
theorem overPost_isContinuous (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    (Over.post (X := S) X.toScheme).IsContinuous (bigTopology X S)
      (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI : X.toScheme.PreservesOneHypercovers.{max u v}
      X.toGrothendieck Scheme.hPrecoverage.toGrothendieck :=
    Functor.PreservesOneHypercovers.of_coverPreserving (toScheme_coverPreserving X)
  change (Over.post (X := S) X.toScheme).IsContinuous (X.toGrothendieck.over S) _
  exact Functor.isContinuous_of_preservesOneHypercovers.{max u v} _ _ _

/-- Ambient h covering sieves pull back to covering sieves in the chosen
presentation, by the covering-refinement law of `ChosenBigSite`. -/
theorem toScheme_isCocontinuous (X : ChosenBigHSite.{u, v}) :
    X.toScheme.IsCocontinuous X.toGrothendieck Scheme.hPrecoverage.toGrothendieck := by
  constructor
  intro U R hR
  obtain ⟨Q, hQ, hQR⟩ :=
    Precoverage.HasFactoringPullbacks.exists_generate_le hR
  obtain ⟨ι, family, rfl, hfamily⟩ := hQ
  let 𝒰 : Scheme.Cover.{u} Scheme.hPrecoverage (X.toScheme.obj U) :=
    { I₀ := ι
      X := fun i ↦ (family i).left
      f := fun i ↦ (family i).hom
      mem₀ := ⟨ι, family, rfl, hfamily⟩ }
  obtain ⟨𝒱, h𝒱, ⟨φ⟩⟩ := X.spec.covering_exists_refinement 𝒰
  refine ⟨𝒱.toPresieve, h𝒱, ?_⟩
  rintro V f ⟨i⟩
  change R (X.toScheme.map (𝒱.obj i).hom)
  have hi : R (family (φ.f i)).hom :=
    hQR _ (Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (φ.f i)))
  have hw := Over.w (φ.φ i)
  change (φ.φ i).left ≫ (family (φ.f i)).hom =
    X.toScheme.map (𝒱.obj i).hom at hw
  rw [← hw]
  exact R.downward_closed hi _

/-- The canonical inclusion of slices also lifts ambient covering sieves. -/
theorem overPost_isCocontinuous (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    (Over.post (X := S) X.toScheme).IsCocontinuous (bigTopology X S)
      (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) := by
  letI := toScheme_isCocontinuous X
  change (Over.post (X := S) X.toScheme).IsCocontinuous (X.toGrothendieck.over S) _
  infer_instance

/-- The chosen slice has exactly the covering sieves detected by the ambient
h topology under the canonical inclusion of slices. -/
theorem bigTopology_cover_iff (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    {U : Over S} (R : Sieve U) :
    R ∈ bigTopology X S U ↔
      R.functorPushforward (Over.post X.toScheme) ∈
        Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)
          ((Over.post X.toScheme).obj U) := by
  letI := overPost_isContinuous X S
  letI := overPost_isCocontinuous X S
  letI := X.fullyFaithful.full
  letI := X.fullyFaithful.faithful
  constructor
  · exact (CoverPreserving.of_isContinuous _ _ _).cover_preserve
  · intro hR
    have h := (Over.post X.toScheme).cover_lift (bigTopology X S)
      (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) hR
    simpa only [Sieve.functorPullback_functorPushforward_eq] using h

/-- Canonical restriction along `Over.post X.toScheme`. This uses the existing
ambient h topology, with no choice of a comparison equivalence. -/
def restrict (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (A : Type w) [Category.{t} A] :
    Sheaf (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) A ⥤
      Sheaf (bigTopology X S) A :=
  letI := overPost_isContinuous X S
  (Over.post X.toScheme).sheafPushforwardContinuous A _ _

/-- Restriction is precomposition on underlying presheaves. -/
theorem restrict_obj (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    {A : Type w} [Category.{t} A]
    (F : Sheaf (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) A) :
    ((restrict X S A).obj F).obj = (Over.post X.toScheme).op ⋙ F.obj := rfl

/-- Sections at a represented object are unchanged by restriction. -/
theorem restrict_obj_obj (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    {A : Type w} [Category.{t} A]
    (F : Sheaf (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S)) A)
    (U : Over S) :
    ((restrict X S A).obj F).obj.obj (.op U) =
      F.obj.obj (.op ((Over.post X.toScheme).obj U)) := rfl

/-- The small-to-big h inverse image on a chosen slice.  The first two factors
are the canonical ambient small-to-big and h-comparison inverse images; the
last factor restricts that ambient h sheaf along `Over.post X.toScheme`.
This keeps the chosen presentation tied to the ambient construction rather
than introducing a second inverse-image model. -/
noncomputable def hInverseImage (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf (bigTopology X S) (Type (u + 1)) :=
  (AlgebraicGeometry.Scheme.Etale.SmallToBig.siteMorphismOfTopoi
      (X.toScheme.obj S))⁻¹ ⋙
    (AlgebraicGeometry.Scheme.HComparison.epsilon (X.toScheme.obj S))⁻¹ ⋙
      restrict X S (Type (u + 1))

/-- Restriction computes the chosen h inverse image on a slice object by
evaluation of the ambient h inverse image at its postcomposition. -/
theorem hInverseImage_obj_obj (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (F : Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1))) (U : Over S) :
    ((hInverseImage X S).obj F).obj.obj (.op U) =
      (((AlgebraicGeometry.Scheme.HComparison.epsilon (X.toScheme.obj S))⁻¹).obj
        (((AlgebraicGeometry.Scheme.Etale.SmallToBig.siteMorphismOfTopoi
          (X.toScheme.obj S))⁻¹).obj F)).obj.obj
        (.op ((Over.post X.toScheme).obj U)) := rfl

/-- The restricted small-to-big inverse image is a sheaf for the chosen h
topology. -/
theorem hInverseImage_isSheaf (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (F : Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1))) :
    Presheaf.IsSheaf (bigTopology X S) ((hInverseImage X S).obj F).1 := by
  exact (hInverseImage X S).obj F |>.property

/-- The h-comparison unit used in the chosen inverse image is invertible on
small-to-big étale coefficients. -/
theorem hInverseImage_unit_isIso (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (F : Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1))) :
    IsIso ((AlgebraicGeometry.Scheme.HComparison.epsilon (X.toScheme.obj S)).adjunction.unit.app
      (((AlgebraicGeometry.Scheme.Etale.SmallToBig.siteMorphismOfTopoi
        (X.toScheme.obj S))⁻¹).obj F)) := by
  infer_instance

/-- The canonical sections comparison for a chosen slice object.  It is the
ambient small-to-big comparison followed by the h-comparison unit and then
identified with the restricted h sheaf by `hInverseImage_obj_obj`. -/
noncomputable def sectionsComparison (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (U : Over S) (F : Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1))) :
    ((AlgebraicGeometry.Scheme.Etale.SmallToBig.smallMorphism
      (X.toScheme.map U.hom))⁻¹.obj F).obj.obj
        (Opposite.op (MorphismProperty.Over.mk _ (𝟙 _) inferInstance)) →
      ((hInverseImage X S).obj F).obj.obj (Opposite.op U) := by
  intro s
  exact ((AlgebraicGeometry.Scheme.HComparison.epsilon (X.toScheme.obj S)).adjunction.unit.app
      (((AlgebraicGeometry.Scheme.Etale.SmallToBig.siteMorphismOfTopoi
        (X.toScheme.obj S))⁻¹).obj F)).hom.app
      (Opposite.op ((Over.post X.toScheme).obj U))
      (AlgebraicGeometry.Scheme.Etale.SmallToBig.sectionsComparison
        (X.toScheme.map U.hom) F s)

/-- The chosen sections comparison is bijective, transporting the ambient
small-to-big comparison to every represented object of the chosen slice. -/
theorem sectionsComparison_bijective (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (U : Over S) (F : Sheaf (X.toScheme.obj S).smallEtaleTopology (Type (u + 1))) :
    Function.Bijective (sectionsComparison X S U F) := by
  change Function.Bijective (fun s ↦
    ((AlgebraicGeometry.Scheme.HComparison.epsilon (X.toScheme.obj S)).adjunction.unit.app
      (((AlgebraicGeometry.Scheme.Etale.SmallToBig.siteMorphismOfTopoi
        (X.toScheme.obj S))⁻¹).obj F)).hom.app
      (Opposite.op ((Over.post X.toScheme).obj U))
      (AlgebraicGeometry.Scheme.Etale.SmallToBig.sectionsComparison
        (X.toScheme.map U.hom) F s))
  exact (ConcreteCategory.bijective_of_isIso _).comp
    (AlgebraicGeometry.Scheme.Etale.SmallToBig.sectionsComparison_bijective
      (X.toScheme.map U.hom) F)

/-- The canonical abelian small-to-h inverse image on a chosen slice. -/
noncomputable def aInverseImage (X : ChosenBigHSite.{u, v}) (S : X.carrier) :
    Sheaf (X.toScheme.obj S).smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf (bigTopology X S) AddCommGrpCat.{u + 1} :=
  AlgebraicGeometry.Scheme.HComparison.aInverseImage (X.toScheme.obj S) ⋙
    restrict X S AddCommGrpCat.{u + 1}

/-- Restriction computes the chosen abelian h inverse image objectwise from
the ambient abelian h inverse image. -/
theorem aInverseImage_obj_obj (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (F : Sheaf (X.toScheme.obj S).smallEtaleTopology AddCommGrpCat.{u + 1})
    (U : Over S) :
    ((aInverseImage X S).obj F).obj.obj (.op U) =
      ((AlgebraicGeometry.Scheme.HComparison.aInverseImage (X.toScheme.obj S)).obj F).obj.obj
        (.op ((Over.post X.toScheme).obj U)) := rfl

/-- The h/étale cohomology comparison transported to the chosen h slice. -/
theorem cohomology_aInverseImage (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    (F : Sheaf (X.toScheme.obj S).smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (q : ℕ)
    [HasSheafify (bigTopology X S) AddCommGrpCat.{u + 1}]
    [HasInjectiveResolutions (Sheaf (bigTopology X S) AddCommGrpCat.{u + 1})] :
    IsIsomorphic
      (((siteAbelianSectionsFunctor (X.toScheme.obj S).smallEtaleTopology
          (AlgebraicGeometry.Scheme.Etale.globalEtale (X.toScheme.obj S))).rightDerived q).obj F)
      (((siteAbelianSectionsFunctor (bigTopology X S)
          (Over.mk (𝟙 S))).rightDerived q).obj ((aInverseImage X S).obj F)) := by
  sorry

/-- Derived restriction along the canonical inclusion of the chosen slice
preserves sections at every represented object. The derived inverse image is
the existing site-level construction, rather than a chosen comparison model. -/
theorem restrict_derivedSections (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    [HasSheafify (bigTopology X S) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (bigTopology X S) AddCommGrpCat.{u + 1})]
    (U : Over S)
    (M : DerivedCategory
      (Sheaf (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S))
        AddCommGrpCat.{u + 1})) :
    letI := overPost_isContinuous X S
    letI := overPost_isCocontinuous X S
    IsIsomorphic
      ((siteAbelianSectionsDerived (bigTopology X S) U).obj
        ((siteAbelianInverseImageDerived (bigTopology X S)
          (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S))
          (Over.post X.toScheme)).obj M))
      ((siteAbelianSectionsDerived
        (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S))
        ((Over.post X.toScheme).obj U)).obj M) := by
  letI := overPost_isContinuous X S
  letI := overPost_isCocontinuous X S
  exact SiteAbelianSectionsDerived.inverseImageIso (Over.post X.toScheme) U M

/-- The bounded-below h/étale comparison on the chosen slice, including
complexes with locally torsion cohomology sheaves (Stacks, Tag 0EWH (2)).
The ambient inverse image is transported by the canonical derived restriction
along `Over.post X.toScheme`. -/
theorem plusCohomology_aInverseImage (X : ChosenBigHSite.{u, v}) (S : X.carrier)
    [HasSheafify (bigTopology X S) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (bigTopology X S) AddCommGrpCat.{u + 1})]
    (K : DerivedCategory.Plus
      (Sheaf (X.toScheme.obj S).smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion (X.toScheme.obj S).smallEtaleTopology) K) (q : ℤ) :
    letI := overPost_isContinuous X S
    letI := overPost_isCocontinuous X S
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((siteAbelianSectionsDerived (X.toScheme.obj S).smallEtaleTopology
          (AlgebraicGeometry.Scheme.Etale.globalEtale (X.toScheme.obj S))).obj
          (DerivedCategory.Plus.ι.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((siteAbelianSectionsDerived (bigTopology X S) (Over.mk (𝟙 S))).obj
          ((siteAbelianInverseImageDerived (bigTopology X S)
            (Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S))
            (Over.post X.toScheme)).obj
            (DerivedCategory.Plus.ι.obj
              ((AlgebraicGeometry.Scheme.HComparison.plusAInverseImage
                (X.toScheme.obj S)).obj K))))) := by
  letI := overPost_isContinuous X S
  letI := overPost_isCocontinuous X S
  have h := SiteAbelianSectionsDerived.homologyIso
    (JC := bigTopology X S)
    (JD := Scheme.hPrecoverage.toGrothendieck.over (X.toScheme.obj S))
    (Over.post X.toScheme)
    (Over.mk (𝟙 S))
    ((AlgebraicGeometry.Scheme.HComparison.plusAInverseImage (X.toScheme.obj S)).obj K) q
  have hbase : (Over.post (X := S) X.toScheme).obj (Over.mk (𝟙 S)) =
      Over.mk (𝟙 (X.toScheme.obj S)) := by
    change Over.mk (X.toScheme.map (𝟙 S)) = _
    exact congrArg (fun f : X.toScheme.obj S ⟶ X.toScheme.obj S ↦ Over.mk f)
      (X.toScheme.map_id S)
  rw [hbase] at h
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.HComparison.plusCohomology_aInverseImage K hK q
  obtain ⟨e'⟩ := h
  exact ⟨e ≪≫ e'.symm⟩

end AlgebraicGeometry.ChosenBigHSite
