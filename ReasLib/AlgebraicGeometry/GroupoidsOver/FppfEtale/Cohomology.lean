module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FppfEtale.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Comparison
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Absolute
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.FppfEtale

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
variable (F : etaleModules X) [IsLocallyQuasiCoherent F]
variable (h_comparison : HasFlatLfpModuleComparison F)

/-- The canonical degree-zero comparison from ordinary étale restriction to the total
right-derived restriction.  Its direction is the one supplied by the ordinary-to-derived
comparison owner; the inverse direction is the arrow displayed by `pushforward_single`. -/
noncomputable def pushforward_single_comparison
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :
    RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
        ((etaleFppfHom X).modulePushforward.{u + 1}.obj
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F hF))) ⟶
      (epsilonPushforwardDerived X).obj
        (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F hF))) :=
  letI := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived.{u + 1}
    (etaleFppfHom X)
  RingedSite.Hom.ordinaryToRightDerived (etaleFppfHom X)
    (RingedSite.Module.carrierLift (ringedSite X)
      (toFppfModule F hF))
    ((etaleFppfHom X).modulePushforward.{u + 1}.obj
      (RingedSite.Module.carrierLift (ringedSite X)
        (toFppfModule F hF)))
    (𝟙 _)

/-- The canonical degree-zero restriction comparison is invertible under the flat locally
finitely presented comparison hypothesis. -/
theorem pushforward_single_comparison_isIso :
    IsIso (pushforward_single_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)) := sorry

/-- Derived restriction to the étale topology of a locally quasi-coherent module with
flat locally finitely presented comparisons is its ordinary restriction in degree zero. -/
theorem pushforward_single :
    IsIsomorphic
      ((epsilonPushforwardDerived X).obj
        (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)))))
      (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
        ((etaleFppfHom X).modulePushforward.{u + 1}.obj
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison))))) := by
  letI := pushforward_single_comparison_isIso F h_comparison
  exact ⟨(asIso (pushforward_single_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison))).symm⟩

/-- Étale restriction of the fppf coefficient is the original étale coefficient,
also after localization at `x`.  The isomorphism is the identity on presheaves. -/
noncomputable def cohomologyAt_coefficientIso
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) (x : X.total) :
    (etaleAbelianSheaf F).over x ≅
      (GrothendieckTopology.comparisonTopologyPushforward AddCommGrpCat.{u + 1}
        (etaleTopology_le_fppfTopology X) x).obj
          ((fppfAbelianSheaf F hF).over x) :=
  (fullyFaithfulSheafToPresheaf (X.etaleTopology.over x)
    AddCommGrpCat.{u + 1}).preimageIso (Iso.refl _)

/-- The coefficient identification acts as the identity on the underlying presheaf. -/
@[simp] theorem cohomologyAt_coefficientIso_hom
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) (x : X.total) :
    (cohomologyAt_coefficientIso F hF x).hom.hom =
      𝟙 ((etaleAbelianSheaf F).over x).obj := rfl

/-- The canonical étale-to-fppf comparison on objectwise sheaf cohomology.  On the
slice over `x` this is the exact inverse-image map on `Ext`, followed by the
topology-comparison counit.  Thus the coefficient on the fine site is the given
fppf module itself, rather than an independently selected isomorphic sheaf.

This uses the sheaf-cohomology presentation of sections over `x`; the
module-valued derived-sections presentation in `cohomologyAt` is kept separately. -/
noncomputable def cohomologyAt_sheaf_comparison
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf)
    (p : ℕ) (x : X.total) :=
  letI : HasExt.{u + 1} (Sheaf (X.fppfTopology.over x) AddCommGrpCat.{u + 1}) :=
    IsGrothendieckAbelian.hasExt _
  letI : HasExt.{u + 1} (Sheaf (X.etaleTopology.over x) AddCommGrpCat.{u + 1}) :=
    IsGrothendieckAbelian.hasExt _
  (Sheaf.cohomologyOverObjectFunctor (X.etaleTopology.over x)
    (Over.mk (𝟙 x)) p).map (cohomologyAt_coefficientIso F hF x).hom ≫
  GrothendieckTopology.TopologyComparison.Cohomology.edgeMap.{u + 1, u, u + 1}
    (etaleTopology_le_fppfTopology X) x
    ((fppfAbelianSheaf F hF).over x) p

include h_comparison in
/-- Under the hypotheses of Stacks 075R, the canonical comparison on the
localized sheaf cohomology groups is invertible in every nonnegative degree. -/
theorem cohomologyAt_sheaf_comparison_isIso (p : ℕ) (x : X.total) :
    IsIso (cohomologyAt_sheaf_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) p x) := sorry

/-- The canonical comparison on derived global sections is invertible under 075R. -/
theorem derivedGlobalSections_comparison_isIso :
    IsIso (derivedGlobalSections_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)) := sorry

/-- The canonical comparison on derived sections over an object is invertible under 075R. -/
theorem derivedSections_comparison_isIso (x : X.total) :
    IsIso (derivedSections_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) x) := sorry

/-- Global cohomology comparison is the homology of the canonical derived comparison. -/
theorem cohomology_comparison_isIso (p : ℕ) :
    IsIso (cohomology_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) p) := by
  letI := derivedGlobalSections_comparison_isIso F h_comparison
  exact Functor.map_isIso _ _

/-- Objectwise cohomology comparison is the homology of the canonical derived comparison. -/
theorem cohomologyAt_comparison_isIso (p : ℕ) (x : X.total) :
    IsIso (cohomologyAt_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) p x) := by
  exact @Functor.map_isIso _ _ _ _ _ _
    ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x))) (p : ℤ)) ⋙
      forget₂ (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x)))
        AddCommGrpCat.{u + 1})
    (derivedSections_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) x)
    (derivedSections_comparison_isIso F h_comparison x)

/-- Derived global sections agree in the fppf and étale topologies for locally quasi-coherent
modules with invertible flat locally finitely presented comparisons. -/
theorem derivedGlobalSections :
    IsIsomorphic
      ((RingedSite.Hom.moduleGlobalSectionsDerived.{u + 1} (ringedSite X)).obj
        (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)))))
      ((RingedSite.Hom.moduleGlobalSectionsDerived.{u + 1} (etaleRingedSite X)).obj
        (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
          (RingedSite.Module.carrierLift (etaleRingedSite X) F)))  := by
  letI := derivedGlobalSections_comparison_isIso F h_comparison
  exact ⟨(asIso (derivedGlobalSections_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison))).symm⟩

/-- Derived sections over every object agree in the fppf and étale topologies for locally
quasi-coherent modules with invertible flat locally finitely presented comparisons. -/
theorem derivedSections (x : X.total) :
    IsIsomorphic
      ((RingedSite.Hom.moduleSectionsDerived.{u + 1} (ringedSite X) x).obj
        (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)))))
      ((RingedSite.Hom.moduleSectionsDerived.{u + 1} (etaleRingedSite X) x).obj
        (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
          (RingedSite.Module.carrierLift (etaleRingedSite X) F)))  := by
  letI := derivedSections_comparison_isIso F h_comparison x
  exact ⟨(asIso (derivedSections_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) x)).symm⟩

/-- Global cohomology agrees in every nonnegative degree between the fppf and étale topologies
for locally quasi-coherent modules with invertible flat locally finitely presented comparisons. -/
theorem cohomology (p : ℕ) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (p : ℤ)).obj
        ((RingedSite.Hom.moduleGlobalSectionsDerived.{u + 1} (ringedSite X)).obj
          (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
            (RingedSite.Module.carrierLift (ringedSite X)
              (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison))))))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (p : ℤ)).obj
        ((RingedSite.Hom.moduleGlobalSectionsDerived.{u + 1} (etaleRingedSite X)).obj
          (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
            (RingedSite.Module.carrierLift (etaleRingedSite X) F))))  := by
  letI := cohomology_comparison_isIso F h_comparison p
  exact ⟨(asIso (cohomology_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) p)).symm⟩

/-- Objectwise cohomology groups agree in every nonnegative degree between the fppf and étale
topologies for locally quasi-coherent modules with flat locally finitely presented comparisons. -/
theorem cohomologyAt (p : ℕ) (x : X.total) :
    IsIsomorphic
      ((forget₂ (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x)))
          AddCommGrpCat.{u + 1}).obj
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x))) (p : ℤ)).obj
          ((RingedSite.Hom.moduleSectionsDerived.{u + 1} (ringedSite X) x).obj
            (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
              (RingedSite.Module.carrierLift (ringedSite X)
                (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)))))))
      ((forget₂ (ModuleCat.{u + 1} ((etaleRingedSite X).structureSheaf.obj.obj (op x)))
          AddCommGrpCat.{u + 1}).obj
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u + 1} ((etaleRingedSite X).structureSheaf.obj.obj (op x))) (p : ℤ)).obj
          ((RingedSite.Hom.moduleSectionsDerived.{u + 1} (etaleRingedSite X) x).obj
            (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
              (RingedSite.Module.carrierLift (etaleRingedSite X) F)))))  := by
  letI := cohomologyAt_comparison_isIso F h_comparison p x
  exact ⟨(asIso (cohomologyAt_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) p x)).symm⟩

/-- The canonical comparison from sheafified étale higher direct image is invertible. -/
theorem higherDirectImage_comparison_isIso {Y : GroupoidsOver S} (f : X ⟶ Y) (i : ℕ) :
    IsIso (higherDirectImage_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) f i) := sorry

/-- The canonical comparison between the two derived inverse images is invertible. -/
theorem derivedPullback_comparison_isIso {Z : GroupoidsOver S} (g : Z ⟶ X) :
    IsIso (derivedPullback_comparison F
      (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) g) := sorry

/-- Higher fppf direct images of locally quasi-coherent modules with flat locally finitely
presented comparisons are the fppf sheafifications of their étale higher direct images. -/
theorem higherDirectImage {Y : GroupoidsOver S} (f : X ⟶ Y) (i : ℕ) :
    IsIsomorphic
      (GroupoidsOver.higherDirectImage f .fppf
        (fppfAbelianSheaf F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)) i)
      ((GrothendieckTopology.TopologyComparison.pullback AddCommGrpCat.{u + 1}
          (etaleTopology_le_fppfTopology Y)).obj
        (GroupoidsOver.higherDirectImage f .etale (etaleAbelianSheaf F) i))  := by
  letI := higherDirectImage_comparison_isIso F h_comparison f i
  exact ⟨(asIso (higherDirectImage_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) f i)).symm⟩

/-- Derived fppf inverse image agrees with derived étale inverse image followed by derived
topology-change pullback for locally quasi-coherent modules with flat lfp comparisons. -/
theorem derivedPullback {Z : GroupoidsOver S} (g : Z ⟶ X) :
    IsIsomorphic
      ((fppfInverseImageDerived g).obj
        (RingedSite.Module.singleDerived.{u + 1} (ringedSite X)
          (RingedSite.Module.carrierLift (ringedSite X)
            (toFppfModule F (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison)))))
      ((epsilonPullbackDerived Z).obj
        ((etaleInverseImageDerived g).obj
          (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
            (RingedSite.Module.carrierLift (etaleRingedSite X) F))))  := by
  letI := derivedPullback_comparison_isIso F h_comparison g
  exact ⟨(asIso (derivedPullback_comparison F
    (isSheaf_fppf_of_isLocallyQuasiCoherent F h_comparison) g)).symm⟩

end AlgebraicGeometry.GroupoidsOver.FppfEtale
