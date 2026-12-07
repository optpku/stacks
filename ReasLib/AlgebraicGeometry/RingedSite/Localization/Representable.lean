module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.AmbientSquare
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
public import ReasLib.CategoryTheory.Sites.Localization.Representable.BaseChange
public import ReasLib.CategoryTheory.Sites.Localization.Representable.LowerShriek
public import ReasLib.CategoryTheory.Sites.Localization.Representable.Relocalization
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable comparison for localized morphisms of ringed topoi

This leaf relates the localization of a site-presented morphism at an arrow
`c : U ⟶ f.base.obj V` to localization of its inverse-image adjunction at the corresponding
map of sheafified representables.  The canonical parameter and the slice-topos ambient square
are concrete data.  Compatibility with the forgotten structure maps is exposed separately.

The representable-localization comparison is built from a canonical pullback isomorphism, so
none of the interfaces below ask callers to supply auxiliary `IsIso` witnesses. The site/topos
agreement is a proposition asserting a comparison with specified coherence equations; no
comparison data is selected from its deferred proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.RepresentableLocalization

noncomputable section

universe u v

namespace RingedSite.Localization.Representable

section StructureObject

variable (Z : RingedSite.{u, v}) (W : Z.carrier)
variable [Z.siteTopology.HasSheafCompose (forget RingCat.{max u v})]
variable [∀ P : Functor (Over W)ᵒᵖ (Type (max u v)),
  (Over.forget W).op.HasLeftKanExtension P]

/-- The explicit representable-localization comparison identifies restriction of the forgotten
structure sheaf to `Z / W` with the slice-product structure object over `h_W^#`. -/
@[stacks 04J3 "localized structure object", stacks 04J9 "structure identification"]
theorem structureObjectComparison_isIso :
    IsIso
      ((GrothendieckTopology.RepresentableLocalization.lowerShriekOverPullbackComparison
        (J := Z.siteTopology) W).app
          (RingedSite.Hom.underlyingStructureSheaf Z)) := by
  letI := lowerShriekOverPullbackComparison_isIso (J := Z.siteTopology) W
  infer_instance

/-- The canonical 04J3 restriction comparison, including the change from the cocontinuous
presentation of the ambient localization morphism to ordinary restriction. This uses only
adjoint uniqueness and the explicit lower-shriek comparison, never `asIso` of a deferred proof. -/
noncomputable def ambientRestrictionComparison :
    (Localization.toAmbient Z W).toTopos.inverseImage ⋙ comparison Z.siteTopology W ⟶
      Over.star (Z.siteTopology.sheafifiedRepresentable W) :=
  Functor.whiskerRight (Z.siteTopology.overForgetInverseImageIso W).hom
      (comparison Z.siteTopology W) ≫
    lowerShriekOverPullbackComparison (J := Z.siteTopology) W

end StructureObject

variable {X Y : RingedSite.{u, v}}
variable (f : X.Hom Y)
variable {V : Y.carrier} {U : X.carrier} (c : U ⟶ f.base.obj V)

/-- The map `h_U^# ⟶ f⁻¹(h_V^#)` induced by `c : U ⟶ f.base.obj V`. -/
@[stacks 04J9 "representable parameter"]
noncomputable abbrev parameter :
    X.siteTopology.sheafifiedRepresentable U ⟶
      (f.sheafPullback (A := Type (max u v))).obj
        (Y.siteTopology.sheafifiedRepresentable V) :=
  @GrothendieckTopology.RepresentableLocalization.baseChangeMap
    X.carrier Y.carrier _ _ X.siteTopology Y.siteTopology f.base
    f.base_isContinuous _ _ _ V U c

/-- The explicit inverse-image `2`-cell of the slice-topos ambient square for the representable
parameter induced by `c`. -/
@[stacks 04J9 "slice-topos square"]
noncomputable def ambientIso :
    Over.star (Y.siteTopology.sheafifiedRepresentable V) ⋙
        ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f (f.baseSheafPullbackPreservesFiniteLimits)).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (C := Sheaf X.siteTopology (Type (max u v))) (parameter f c) ≅
      (@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f (f.baseSheafPullbackPreservesFiniteLimits)).inverseImage ⋙
        Over.star (X.siteTopology.sheafifiedRepresentable U) :=
  @RingedSite.Hom.localizedAmbientIso X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _ (parameter f c)

section StructureCompatibility

variable [X.siteTopology.HasSheafCompose (forget RingCat.{max u v})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{max u v})]

/-- The explicit slice-topos square comparison carries
the ambient structure map to the localized structure map at the representable parameter. -/
@[stacks 04J9 "structure compatibility"]
theorem ambientIso_structure :
    (ambientIso f c).hom.app (RingedSite.Hom.underlyingStructureSheaf Y) ≫
        (Over.star (X.siteTopology.sheafifiedRepresentable U)).map
          (@RingedSite.Hom.underlyingInverseImageMap X Y inferInstance inferInstance
            inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits) =
      (@RingedSite.Hom.localizedUnderlyingInverseImageMap X Y inferInstance inferInstance
          inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _
          (parameter f c)) := by
  exact @RingedSite.Hom.localizedAmbientIso_structure X Y inferInstance inferInstance
    inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _ (parameter f c)

end StructureCompatibility

section Functoriality

variable {V' : Y.carrier} {U' : X.carrier}
variable (b : V' ⟶ V) (a : U' ⟶ U)
variable (c' : U' ⟶ f.base.obj V')
variable (h : c' ≫ f.base.map b = a ≫ c)

include h

/-- The representable parameters associated to a commuting square in the two sites form the
commuting square required to localize the inverse-image adjunction. -/
@[stacks 04J9 "representable parameter square"]
theorem parameter_naturality :
    parameter f c' ≫
        (f.sheafPullback (A := Type (max u v))).map
            (Y.siteTopology.sheafifiedRepresentableMap b) =
      X.siteTopology.sheafifiedRepresentableMap a ≫ parameter f c := by
  letI := f.base_isContinuous
  exact baseChangeMap_naturality f.base c b a c' h

section StructureCompatibility

variable [X.siteTopology.HasSheafCompose (forget RingCat.{max u v})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{max u v})]

/-- The canonical base-change isomorphism
for the representable parameter square respects the two localized underlying structure maps.
`localizedInverseImage` additionally identifies these with the site-localized structure maps. -/
@[stacks 04J9 "base-change structure compatibility"]
theorem structureMap_commSq :
    CommSq
      ((LeftExactAdjunction.Localization.inverseImageBaseChangeIso
          (@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f (f.baseSheafPullbackPreservesFiniteLimits))
          (Y.siteTopology.sheafifiedRepresentableMap b)
          (X.siteTopology.sheafifiedRepresentableMap a)
          (parameter f c) (parameter f c')
          (parameter_naturality f c b a c' h)).hom.app
        ((Over.star (Y.siteTopology.sheafifiedRepresentable V)).obj
          (RingedSite.Hom.underlyingStructureSheaf Y)))
      ((((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f (f.baseSheafPullbackPreservesFiniteLimits)).localization
          (Y.siteTopology.sheafifiedRepresentable V')).inverseImage ⋙
            Over.pullback (C := Sheaf X.siteTopology (Type (max u v))) (parameter f c')).map
          (((Over.starPullbackIsoStar
            (Y.siteTopology.sheafifiedRepresentableMap b)).app
              (RingedSite.Hom.underlyingStructureSheaf Y)).hom) ≫
        (@RingedSite.Hom.localizedUnderlyingInverseImageMap X Y inferInstance inferInstance
          inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _
          (parameter f c')))
      ((Over.pullback (X.siteTopology.sheafifiedRepresentableMap a)).map
          ((@RingedSite.Hom.localizedUnderlyingInverseImageMap X Y inferInstance inferInstance
          inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _
          (parameter f c))) ≫
        ((Over.starPullbackIsoStar
          (X.siteTopology.sheafifiedRepresentableMap a)).app
            (RingedSite.Hom.underlyingStructureSheaf X)).hom)
      (𝟙 ((Over.star (X.siteTopology.sheafifiedRepresentable U')).obj
        (RingedSite.Hom.underlyingStructureSheaf X))) := by
  exact @RingedSite.Hom.localizedUnderlyingInverseImageMap_commSq X Y
    inferInstance inferInstance inferInstance inferInstance f
    f.baseSheafPullbackPreservesFiniteLimits _ _ _ _
    (Y.siteTopology.sheafifiedRepresentableMap b)
    (X.siteTopology.sheafifiedRepresentableMap a) (parameter f c) (parameter f c')
    (parameter_naturality f c b a c' h)

end StructureCompatibility

end Functoriality

section SiteComparison

variable [∀ P : Functor Y.carrierᵒᵖ (Type (max u v)), f.base.op.HasLeftKanExtension P]
variable [∀ P : Functor (Over V)ᵒᵖ (Type (max u v)),
  (Over.forget V).op.HasLeftKanExtension P]
variable [∀ P : Functor (Over U)ᵒᵖ (Type (max u v)),
  (Over.forget U).op.HasLeftKanExtension P]

section LocalizedMorphism

variable [X.siteTopology.HasSheafCompose (forget RingCat.{max u v})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{max u v})]

/-- Agreement means equality of the specified 04J1/04J8 ambient cells, together with equality
of the site-localized and slice-localized structure maps under 04J3. It is a property of a
comparison, not extra comparison data or an assumption containing the desired conclusion. -/
def ComparisonAgreement
    (β : (f.localizationAt V c).toTopos.inverseImage ⋙ comparison X.siteTopology U ≅
      comparison Y.siteTopology V ⋙
        ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (parameter f c)) : Prop :=
  (∀ H : Sheaf Y.siteTopology (Type (max u v)),
    (comparison X.siteTopology U).map
        ((Localization.AmbientSquare.inverseImageComparison f c).app H) ≫
      (ambientRestrictionComparison X U).app
        ((f.toToposHom).toTopos.inverseImage.obj H) =
    β.hom.app ((Localization.toAmbient Y V).toTopos.inverseImage.obj H) ≫
      (((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
        X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (parameter f c)).map
          ((ambientRestrictionComparison Y V).app H) ≫
      (ambientIso f c).hom.app H) ∧
  ((comparison X.siteTopology U).map (f.localizationAt V c).underlyingMap ≫
      (lowerShriekOverPullbackComparison (J := X.siteTopology) U).app
        (RingedSite.Hom.underlyingStructureSheaf X) =
    β.hom.app (RingedSite.Hom.underlyingStructureSheaf (Y.localization V)) ≫
      (((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
        X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (parameter f c)).map
          ((lowerShriekOverPullbackComparison (J := Y.siteTopology) V).app
            (RingedSite.Hom.underlyingStructureSheaf Y)) ≫
      (@RingedSite.Hom.localizedUnderlyingInverseImageMap X Y inferInstance inferInstance
        inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits _ _
        (parameter f c)))

/-- The site-localized inverse image agrees with the slice-localized inverse image through a
comparison satisfying both the specified ambient-cell equation and the structure-map equation.
In particular, the structure-map equation compares the actual map of `f.localizationAt V c`,
not two maps constructed entirely in the slice topos. -/
@[stacks 04J9 "localized morphism and ringed agreement"]
theorem localizedInverseImage :
    ∃ β : (f.localizationAt V c).toTopos.inverseImage ⋙ comparison X.siteTopology U ≅
      comparison Y.siteTopology V ⋙
        ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (parameter f c),
      ComparisonAgreement f c β := sorry

end LocalizedMorphism

/-- The ambient 04J1 cell, transported by 04J3, is the specified 04J8 cell. The equation in
`ComparisonAgreement` uses the inverse-image mate of `AmbientSquare.comparison`, namely
`AmbientSquare.inverseImageComparison`, rather than an unspecified isomorphism of paths. -/
@[stacks 04J9 "ambient square comparison"]
theorem ambientSquare :
    ∃ β : (f.localizationAt V c).toTopos.inverseImage ⋙ comparison X.siteTopology U ≅
      comparison Y.siteTopology V ⋙
        ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
          X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
          (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
        Over.pullback (parameter f c),
      ∀ H : Sheaf Y.siteTopology (Type (max u v)),
        (comparison X.siteTopology U).map
            ((Localization.AmbientSquare.inverseImageComparison f c).app H) ≫
          (ambientRestrictionComparison X U).app
            ((f.toToposHom).toTopos.inverseImage.obj H) =
        β.hom.app ((Localization.toAmbient Y V).toTopos.inverseImage.obj H) ≫
          (((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
            X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
              (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
            Over.pullback (parameter f c)).map
              ((ambientRestrictionComparison Y V).app H) ≫
          (ambientIso f c).hom.app H := by
  obtain ⟨β, hβ⟩ := localizedInverseImage f c
  exact ⟨β, hβ.1⟩

end SiteComparison

section SiteFunctoriality

variable [X.siteTopology.HasSheafCompose (forget RingCat.{max u v})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{max u v})]

variable {V' : Y.carrier} {U' : X.carrier}
variable (b : V' ⟶ V) (a : U' ⟶ U)
variable (c' : U' ⟶ f.base.obj V')
variable (h : c' ≫ f.base.map b = a ≫ c)
variable [∀ P : Functor Y.carrierᵒᵖ (Type (max u v)), f.base.op.HasLeftKanExtension P]
variable [∀ P : Functor (Over V')ᵒᵖ (Type (max u v)),
  (Over.forget V').op.HasLeftKanExtension P]
variable [∀ P : Functor (Over U')ᵒᵖ (Type (max u v)),
  (Over.forget U').op.HasLeftKanExtension P]

include h

/-- For a commuting square, coherent comparisons at `c` and `c'` identify the inverse-image
mate of the specified 04J1 relocalization cell with the specified 04J8 base-change cell.
The horizontal edge transports are the canonical 04J5 comparisons. Both vertical comparisons
also satisfy the ambient and ringed agreements, so these are agreements of the same diagrams. -/
@[stacks 04J9 "relocalization square comparison"]
theorem relocalizationSquare :
    ∃ (β : (f.localizationAt V c).toTopos.inverseImage ⋙ comparison X.siteTopology U ≅
        comparison Y.siteTopology V ⋙
          ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
            X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
            (Y.siteTopology.sheafifiedRepresentable V)).inverseImage ⋙
          Over.pullback (parameter f c))
      (β' : (f.localizationAt V' c').toTopos.inverseImage ⋙ comparison X.siteTopology U' ≅
        comparison Y.siteTopology V' ⋙
          ((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
            X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
            (Y.siteTopology.sheafifiedRepresentable V')).inverseImage ⋙
          Over.pullback (parameter f c')),
      ComparisonAgreement f c β ∧ ComparisonAgreement f c' β' ∧
      ∀ H : Sheaf (Y.siteTopology.over V) (Type (max u v)),
        (comparison X.siteTopology U').map
            (((conjugateEquiv
              (Localization.RelocalizationSquare.upperRight f c a).toTopos.adjunction
              (Localization.RelocalizationSquare.leftLower f b c').toTopos.adjunction).symm
                (Localization.RelocalizationSquare.comparison f c b a c' h).hom).app H) ≫
          (relocalizationInverseImageOverPullback X.siteTopology a).app
            ((f.localizationAt V c).toTopos.inverseImage.obj H) ≫
          (Over.pullback (X.siteTopology.sheafifiedRepresentableMap a)).map
            (β.hom.app H) =
        β'.hom.app ((Localization.relocalization Y b).toTopos.inverseImage.obj H) ≫
          (((@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
            X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits).localization
              (Y.siteTopology.sheafifiedRepresentable V')).inverseImage ⋙
            Over.pullback (parameter f c')).map
              ((relocalizationInverseImageOverPullback Y.siteTopology b).app H) ≫
          (LeftExactAdjunction.Localization.inverseImageBaseChangeIso
            (@RingedSite.Hom.toMorphismOfTopoi.{u, v, u, v, max u v, max u v}
              X Y inferInstance inferInstance f f.baseSheafPullbackPreservesFiniteLimits)
            (Y.siteTopology.sheafifiedRepresentableMap b)
            (X.siteTopology.sheafifiedRepresentableMap a)
            (parameter f c) (parameter f c')
            (parameter_naturality f c b a c' h)).hom.app
              ((comparison Y.siteTopology V).obj H) := sorry

end SiteFunctoriality

end RingedSite.Localization.Representable
