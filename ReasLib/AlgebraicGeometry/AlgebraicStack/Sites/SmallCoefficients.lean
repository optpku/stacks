module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Inclusion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Basic
public import ReasLib.CategoryTheory.Sites.Cohomology.UniverseComparison
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# A faithful coefficient model for algebraic-stack sites

The geometric universe `u` is unchanged. The canonical coefficient lift embeds
the original sheaves fully faithfully into coefficients in `u + 1`, where
sheafification, Kan extensions, and Ext are supplied by the size of the actual
site. The comparison with original sheaves is given by explicit section
equivalences and restriction squares, rather than an identification of the two
entire sheaf categories.

The original-coefficient section below lowers sheafification on these same
sites and their slices. The canonical endpoints use the proved section-size
bounds from the fixed pointed charts. The ambient étale and inherited-fppf
sites and their slices use the existing scheme-local sites and their specified
distinguished-point isomorphisms, for both sets and abelian groups.
The earlier interfaces also retain
explicit small local sites as inputs for other applications. The lifted model does not supply the
original-universe derived comparison or the original-universe Kan extensions
required by `Sites.Topos`.

The `original*` cohomology endpoints instead use the derived localization of
the original coefficient category, with output groups in `u + 1`. They need
original sheafification, but no caller-supplied `HasExt`. The all-degree comparisons with the
lifted model invert the specified coefficient-lifting maps; their named
invertibility obligations are owned by `UniverseComparison`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Sheaf
open scoped MorphismOfTopoiIn
open Opposite

universe u

namespace AlgebraicGeometry.AlgebraicStack.SmallCoefficients

variable {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]

/-- Lower the proved upper reflector using the actual inherited-fppf
section-size certificate. No unproved existence of a small reflector is used. -/
instance canonicalInheritedFppfHasSheafify :
    HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u} := by
  letI := GroupoidsOver.Sheafification.certifiedUpperFppf X
  exact GroupoidsOver.Sheafification.lowerHasSheafify (inheritedFppfTopology X)
    (GroupoidsOver.Sheafification.stackUpperSectionsSmall X)

section OriginalLisseEtale

open AlgebraicGeometry.GroupoidsOver.Sheafification

/- Retain the general interface with caller-supplied small local sites. -/
variable (D : lisseEtaleSite X → Type u) [∀ x, Category.{u} (D x)]
  (G : ∀ x, D x ⥤ lisseEtaleSite X) (J : ∀ x, GrothendieckTopology (D x))
  [∀ x, (G x).IsContinuous (J x) (lisseEtaleTopology X)]
  [∀ x, (G x).IsCocontinuous (J x) (lisseEtaleTopology X)]
  (d : ∀ x, D x) (hd : ∀ x, (G x).obj (d x) = x)

include J hd in
/-- Original-coefficient sheafification from genuine small local sites. -/
theorem lisseEtaleHasWeakSheafify :
    HasWeakSheafify (lisseEtaleTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (lisseEtaleTopology X)
  exact lowerHasWeakSheafify _
    (upperSectionsSmall_of_localSites (lisseEtaleTopology X) D G J d hd)

include J hd in
/-- The same original-coefficient certificate on the unchanged slice site,
for arbitrary slice presheaves. -/
theorem lisseEtaleHasWeakSheafifyOver (x : lisseEtaleSite X)
    (hSlice : ∀ y, (Over.post (X := d y) (G y)).IsContinuous
      ((J y).over (d y)) ((lisseEtaleTopology X).over ((G y).obj (d y)))) :
    HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((lisseEtaleTopology X).over x)
  exact lowerHasWeakSheafify _
    (upperSectionsSmallOver_of_localSites (lisseEtaleTopology X) D G J d hd x hSlice)

/-- The explicit original-coefficient object, obtained by shrinking only
sections whose size is certified by the given local sites. -/
abbrev lisseEtaleSheafificationObj (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (lisseEtaleTopology X)
  exact lowerSheafificationObj _
    (upperSectionsSmall_of_localSites (lisseEtaleTopology X) D G J d hd) P

/-- The explicit original-coefficient object on the actual slice. -/
abbrev lisseEtaleSheafificationObjOver (x : lisseEtaleSite X)
    (hSlice : ∀ y, (Over.post (X := d y) (G y)).IsContinuous
      ((J y).over (d y)) ((lisseEtaleTopology X).over ((G y).obj (d y))))
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((lisseEtaleTopology X).over x)
  exact lowerSheafificationObj _
    (upperSectionsSmallOver_of_localSites (lisseEtaleTopology X) D G J d hd x hSlice) P

end OriginalLisseEtale

section OriginalFlatFppf

open AlgebraicGeometry.GroupoidsOver.Sheafification

/- Retain the general interface with caller-supplied small local sites. -/
variable (D : flatFppfSite X → Type u) [∀ x, Category.{u} (D x)]
  (G : ∀ x, D x ⥤ flatFppfSite X) (J : ∀ x, GrothendieckTopology (D x))
  [∀ x, (G x).IsContinuous (J x) (flatFppfTopology X)]
  [∀ x, (G x).IsCocontinuous (J x) (flatFppfTopology X)]
  (d : ∀ x, D x) (hd : ∀ x, (G x).obj (d x) = x)

include J hd in
/-- Original-coefficient sheafification from genuine small local sites. -/
theorem flatFppfHasWeakSheafify :
    HasWeakSheafify (flatFppfTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (flatFppfTopology X)
  exact lowerHasWeakSheafify _
    (upperSectionsSmall_of_localSites (flatFppfTopology X) D G J d hd)

include J hd in
/-- The same original-coefficient certificate on the unchanged slice site,
for arbitrary slice presheaves. -/
theorem flatFppfHasWeakSheafifyOver (x : flatFppfSite X)
    (hSlice : ∀ y, (Over.post (X := d y) (G y)).IsContinuous
      ((J y).over (d y)) ((flatFppfTopology X).over ((G y).obj (d y)))) :
    HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((flatFppfTopology X).over x)
  exact lowerHasWeakSheafify _
    (upperSectionsSmallOver_of_localSites (flatFppfTopology X) D G J d hd x hSlice)

/-- The explicit original-coefficient object, obtained by shrinking only
sections whose size is certified by the given local sites. -/
abbrev flatFppfSheafificationObj (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (flatFppfTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (flatFppfTopology X)
  exact lowerSheafificationObj _
    (upperSectionsSmall_of_localSites (flatFppfTopology X) D G J d hd) P

/-- The explicit original-coefficient object on the actual slice. -/
abbrev flatFppfSheafificationObjOver (x : flatFppfSite X)
    (hSlice : ∀ y, (Over.post (X := d y) (G y)).IsContinuous
      ((J y).over (d y)) ((flatFppfTopology X).over ((G y).obj (d y))))
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf ((flatFppfTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((flatFppfTopology X).over x)
  exact lowerSheafificationObj _
    (upperSectionsSmallOver_of_localSites (flatFppfTopology X) D G J d hd x hSlice) P

end OriginalFlatFppf

/-- The original conditional interface for right extension, retained for other
choices of testing charts. The testing charts must cover each source object mapping to the given
target; this geometric input is separate from the size argument. -/
def lisseEtaleAbelianRightExtensionObjOfCharts
    (D : X.total → Type u) [∀ x, Category.{u} (D x)]
    (G : ∀ x, D x ⥤ lisseEtaleSite X)
    (hcover : ∀ (x : X.total) (Y : lisseEtaleSite X)
      (_ : (lisseEtaleInclusion X).obj Y ⟶ x),
      Sieve.coverByImage (G x) Y ∈ lisseEtaleTopology X Y)
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) :
    Sheaf X.etaleTopology AddCommGrpCat.{u} :=
  GroupoidsOver.Sheafification.abelianSheafRightExtensionObj (lisseEtaleInclusion X)
    (lisseEtaleTopology X) X.etaleTopology D G hcover H

/-- Right extension of a lisse-étale abelian sheaf in the original coefficient
universe. The finite-type testing graph and its covering proof are supplied by
geometry at every total target, including targets which are not lisse. -/
def lisseEtaleAbelianRightExtensionObj
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) :
    Sheaf X.etaleTopology AddCommGrpCat.{u} :=
  GroupoidsOver.Sheafification.abelianSheafRightExtensionObj
    (lisseEtaleInclusion X) (lisseEtaleTopology X) X.etaleTopology
    (SmallSectionCharts.lisseRightExtensionCharts X)
    (SmallSectionCharts.lisseRightExtensionChartsToSite X)
    (SmallSectionCharts.lisseRightExtensionCharts_coverByImage X) H

/-- Evaluation at the identity arrow is the counit of the actual right extension. -/
def lisseEtaleAbelianRightExtensionCounit
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) :
    (lisseEtaleInclusion X).op ⋙ (lisseEtaleAbelianRightExtensionObj X H).obj ⟶ H.obj :=
  GroupoidsOver.Sheafification.abelianSheafRightExtensionCounit
    (lisseEtaleInclusion X) (lisseEtaleTopology X) X.etaleTopology
    (SmallSectionCharts.lisseRightExtensionCharts X)
    (SmallSectionCharts.lisseRightExtensionChartsToSite X)
    (SmallSectionCharts.lisseRightExtensionCharts_coverByImage X) H

/-- The actual extension and its specified counit satisfy the pointwise right
Kan extension universal property at all total objects. -/
def lisseEtaleAbelianRightExtensionIsPointwiseRightKanExtension
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) :
    (Functor.RightExtension.mk _
      (lisseEtaleAbelianRightExtensionCounit X H)).IsPointwiseRightKanExtension :=
  GroupoidsOver.Sheafification.abelianSheafRightExtensionIsPointwiseRightKanExtension
    (lisseEtaleInclusion X) (lisseEtaleTopology X) X.etaleTopology
    (SmallSectionCharts.lisseRightExtensionCharts X)
    (SmallSectionCharts.lisseRightExtensionChartsToSite X)
    (SmallSectionCharts.lisseRightExtensionCharts_coverByImage X) H

/-- The constructed presheaf satisfies the ambient étale sheaf condition. -/
theorem lisseEtaleAbelianRightExtension_isSheaf
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) :
    Presheaf.IsSheaf X.etaleTopology (lisseEtaleAbelianRightExtensionObj X H).obj :=
  (lisseEtaleAbelianRightExtensionObj X H).property

/-- Right extension of an original-coefficient flat-fppf abelian sheaf,
using all arrows from the supplied small testing charts. -/
def flatFppfAbelianRightExtensionObj
    (D : X.total → Type u) [∀ x, Category.{u} (D x)]
    (G : ∀ x, D x ⥤ flatFppfSite X)
    (hcover : ∀ (x : X.total) (Y : flatFppfSite X)
      (_ : (flatFppfInclusion X).obj Y ⟶ x),
      Sieve.coverByImage (G x) Y ∈ flatFppfTopology X Y)
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) :
    Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u} :=
  GroupoidsOver.Sheafification.abelianSheafRightExtensionObj (flatFppfInclusion X)
    (flatFppfTopology X) (inheritedFppfTopology X) D G hcover H

/-- A genuine morphism of topoi on the fixed geometric sites, with coefficients
large enough for their object universe. -/
def lisseEtaleToposHom :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u + 1}
      X.etaleTopology (lisseEtaleTopology X) :=
  (lisseEtaleInclusion X).morphismOfTopoiInOfCocontinuous.{u + 1}
    (lisseEtaleTopology X) X.etaleTopology

/-- The flat-fppf analogue, on the original geometric sites. -/
def flatFppfToposHom :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u + 1}
      (inheritedFppfTopology X) (flatFppfTopology X) :=
  (flatFppfInclusion X).morphismOfTopoiInOfCocontinuous.{u + 1}
    (flatFppfTopology X) (inheritedFppfTopology X)

/-- Inverse image in the lifted model is actual restriction. -/
def lisseEtaleInverseImageIso :
    (lisseEtaleToposHom X).inverseImage ≅
      (lisseEtaleInclusion X).sheafPushforwardContinuous (Type (u + 1))
        (lisseEtaleTopology X) X.etaleTopology :=
  Functor.CocontinuousPullback.comparisonIso.{u + 1} (lisseEtaleInclusion X)
    (lisseEtaleTopology X) X.etaleTopology

/-- Flat-fppf inverse image in the lifted model is restriction. -/
def flatFppfInverseImageIso :
    (flatFppfToposHom X).inverseImage ≅
      (flatFppfInclusion X).sheafPushforwardContinuous (Type (u + 1))
        (flatFppfTopology X) (inheritedFppfTopology X) :=
  Functor.CocontinuousPullback.comparisonIso.{u + 1} (flatFppfInclusion X)
    (flatFppfTopology X) (inheritedFppfTopology X)

/-- The left adjoint to set-valued restriction, supplied by actual Kan
extension and sheafification in the fixed upper coefficient universe. -/
abbrev lisseEtaleLowerShriek :=
  (lisseEtaleInclusion X).sheafPullback (Type (u + 1))
    (lisseEtaleTopology X) X.etaleTopology

abbrev lisseEtaleLowerShriekAdjunction :=
  (lisseEtaleInclusion X).sheafAdjunctionContinuous (Type (u + 1))
    (lisseEtaleTopology X) X.etaleTopology

/-- The corresponding set-valued flat-fppf left adjoint. -/
abbrev flatFppfLowerShriek :=
  (flatFppfInclusion X).sheafPullback (Type (u + 1))
    (flatFppfTopology X) (inheritedFppfTopology X)

abbrev flatFppfLowerShriekAdjunction :=
  (flatFppfInclusion X).sheafAdjunctionContinuous (Type (u + 1))
    (flatFppfTopology X) (inheritedFppfTopology X)

/-- The lifted abelian left adjoint also needs no endpoint existence input. -/
abbrev lisseEtaleAbelianLowerShriek :=
  (lisseEtaleInclusion X).sheafPullback AddCommGrpCat.{u + 1}
    (lisseEtaleTopology X) X.etaleTopology

abbrev lisseEtaleAbelianLowerShriekAdjunction :=
  (lisseEtaleInclusion X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (lisseEtaleTopology X) X.etaleTopology

/-- The lifted abelian flat-fppf left adjoint. -/
abbrev flatFppfAbelianLowerShriek :=
  (flatFppfInclusion X).sheafPullback AddCommGrpCat.{u + 1}
    (flatFppfTopology X) (inheritedFppfTopology X)

abbrev flatFppfAbelianLowerShriekAdjunction :=
  (flatFppfInclusion X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (flatFppfTopology X) (inheritedFppfTopology X)

/-- The set-valued restriction square retains all original sheaves. -/
def lisseEtaleTypesRestrictionIso :=
  CoefficientUniverse.typesRestrictionIso.{u, u + 1, u, u + 1, u + 1, u}
    (lisseEtaleTopology X) (lisseEtaleInclusion X) X.etaleTopology

/-- The set-valued flat-fppf restriction square. -/
def flatFppfTypesRestrictionIso :=
  CoefficientUniverse.typesRestrictionIso.{u, u + 1, u, u + 1, u + 1, u}
    (flatFppfTopology X) (flatFppfInclusion X) (inheritedFppfTopology X)

/-- The additive restriction square retains every original abelian sheaf. -/
def lisseEtaleAbelianRestrictionIso :=
  CoefficientUniverse.abelianRestrictionIso.{u, u + 1, u, u + 1, u + 1, u}
    (lisseEtaleTopology X) (lisseEtaleInclusion X) X.etaleTopology

/-- The additive flat-fppf restriction square. -/
def flatFppfAbelianRestrictionIso :=
  CoefficientUniverse.abelianRestrictionIso.{u, u + 1, u, u + 1, u + 1, u}
    (flatFppfTopology X) (flatFppfInclusion X) (inheritedFppfTopology X)

/-- The source global cohomology endpoint for a given original étale sheaf. -/
abbrev etaleCohomology (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (p : ℕ) :=
  CoefficientUniverse.cohomology X.etaleTopology F p

/-- The lisse-étale global cohomology endpoint for an original sheaf. -/
abbrev lisseEtaleCohomology
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) (p : ℕ) :=
  CoefficientUniverse.cohomology (lisseEtaleTopology X) F p

/-- The source fppf cohomology endpoint for an original sheaf. -/
abbrev fppfCohomology (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :=
  CoefficientUniverse.cohomology (inheritedFppfTopology X) F p

/-- The flat-fppf cohomology endpoint for an original sheaf. -/
abbrev flatFppfCohomology
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :=
  CoefficientUniverse.cohomology (flatFppfTopology X) F p

/-- Localized source étale cohomology in the same coefficient model. -/
abbrev etaleCohomologyOver
    (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (x : X.total) (p : ℕ) :=
  CoefficientUniverse.cohomology (X.etaleTopology.over x) (F.over x) p

/-- Localized source fppf cohomology in the same coefficient model. -/
abbrev fppfCohomologyOver
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : X.total) (p : ℕ) :=
  CoefficientUniverse.cohomology ((inheritedFppfTopology X).over x) (F.over x) p

/-- The lisse-étale slice endpoint retains the original sheaf and object. -/
abbrev lisseEtaleCohomologyOver
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u})
    (x : lisseEtaleSite X) (p : ℕ) :=
  CoefficientUniverse.cohomology ((lisseEtaleTopology X).over x) (F.over x) p

/-- The flat-fppf slice endpoint retains the original sheaf and object. -/
abbrev flatFppfCohomologyOver
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u})
    (x : flatFppfSite X) (p : ℕ) :=
  CoefficientUniverse.cohomology ((flatFppfTopology X).over x) (F.over x) p

/-- Original étale coefficients, with the standard derived output in `u + 1`. -/
abbrev originalEtaleCohomology [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (p : ℕ) : AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomology X.etaleTopology F p

/-- Original lisse-étale coefficients; Ext is supplied by standard localization. -/
abbrev originalLisseEtaleCohomology
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomology (lisseEtaleTopology X) F p

/-- Original fppf coefficients, with no additional Ext existence premise. -/
abbrev originalFppfCohomology
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomology (inheritedFppfTopology X) F p

/-- Original flat-fppf coefficients, with output groups in `u + 1`. -/
abbrev originalFlatFppfCohomology
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomology (flatFppfTopology X) F p

/-- Original coefficients on the specified étale slice. Only slice
sheafification is required, independently of global sheafification. -/
abbrev originalEtaleCohomologyOver
    (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (x : X.total)
    [HasSheafify (X.etaleTopology.over x) AddCommGrpCat.{u}] (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomologyOver X.etaleTopology F x p

/-- Original coefficients on an arbitrary lisse-étale slice. -/
abbrev originalLisseEtaleCohomologyOver
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) (x : lisseEtaleSite X)
    [HasSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u}] (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomologyOver (lisseEtaleTopology X) F x p

/-- Original coefficients on the specified fppf slice. -/
abbrev originalFppfCohomologyOver
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : X.total)
    [HasSheafify ((inheritedFppfTopology X).over x) AddCommGrpCat.{u}] (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomologyOver (inheritedFppfTopology X) F x p

/-- Original coefficients on an arbitrary flat-fppf slice. -/
abbrev originalFlatFppfCohomologyOver
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X)
    [HasSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u}] (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  CoefficientUniverse.originalCohomologyOver (flatFppfTopology X) F x p

section CanonicalOriginalEndpoints

open AlgebraicGeometry.AlgebraicStack.SmallSectionCharts
open AlgebraicGeometry.GroupoidsOver.Sheafification

/- The fixed pointed chart at each site object supplies the section-size
   certificate without exposing a local-site family to callers. -/
theorem canonicalLisseEtaleSectionSmall
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (lisseEtaleSite X)ᵒᵖ) :
    Small.{u} ((sheafify (lisseEtaleTopology X)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  simpa only [op_unop] using
    (lissePointed_sectionSmall X V.unop P)

/- The slice certificate uses the arrow carried by the given slice object,
   so no representative or auxiliary slice continuity input is selected. -/
theorem canonicalLisseEtaleSectionSmallOver (x : lisseEtaleSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((lisseEtaleTopology X).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  have h := lissePointedOver_sectionSmall X V.unop.left x P V.unop.hom
  let e : Over.mk V.unop.hom ≅ V.unop :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _ ≫ V.unop.hom) = V.unop.hom
      simp)
  let i := (sheafify ((lisseEtaleTopology X).over x)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso e.op
  letI : Small.{u} ((sheafify ((lisseEtaleTopology X).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (op (Over.mk V.unop.hom))) := h
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

theorem canonicalFlatFppfSectionSmall
    (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (flatFppfSite X)ᵒᵖ) :
    Small.{u} ((sheafify (flatFppfTopology X)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  simpa only [op_unop] using
    (flatPointed_sectionSmall X V.unop P)

theorem canonicalFlatFppfSectionSmallOver (x : flatFppfSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((flatFppfTopology X).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  have h := flatPointedOver_sectionSmall X V.unop.left x P V.unop.hom
  let e : Over.mk V.unop.hom ≅ V.unop :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _ ≫ V.unop.hom) = V.unop.hom
      simp)
  let i := (sheafify ((flatFppfTopology X).over x)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso e.op
  letI : Small.{u} ((sheafify ((flatFppfTopology X).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (op (Over.mk V.unop.hom))) := h
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

theorem canonicalLisseEtaleHasWeakSheafify :
    HasWeakSheafify (lisseEtaleTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (lisseEtaleTopology X)
  exact lowerHasWeakSheafify _ (canonicalLisseEtaleSectionSmall X)

theorem canonicalLisseEtaleHasWeakSheafifyOver (x : lisseEtaleSite X) :
    HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((lisseEtaleTopology X).over x)
  exact lowerHasWeakSheafify _ (canonicalLisseEtaleSectionSmallOver X x)

theorem canonicalFlatFppfHasWeakSheafify :
    HasWeakSheafify (flatFppfTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (flatFppfTopology X)
  exact lowerHasWeakSheafify _ (canonicalFlatFppfSectionSmall X)

theorem canonicalFlatFppfHasWeakSheafifyOver (x : flatFppfSite X) :
    HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((flatFppfTopology X).over x)
  exact lowerHasWeakSheafify _ (canonicalFlatFppfSectionSmallOver X x)

/- These instances apply only at the original coefficient universe. The
larger-coefficient instances in Sites.Inclusion retain their general `z` interface. -/
attribute [instance] canonicalLisseEtaleHasWeakSheafify
  canonicalLisseEtaleHasWeakSheafifyOver canonicalFlatFppfHasWeakSheafify
  canonicalFlatFppfHasWeakSheafifyOver

/-- Finite limits descend from upper sheafification on the original lisse site. -/
instance canonicalLisseEtaleHasSheafify :
    HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u} := by
  exact lowerHasSheafify _ (canonicalLisseEtaleSectionSmall X)

/-- Strong sheafification on every actual lisse slice, for arbitrary presheaves. -/
instance canonicalLisseEtaleHasSheafifyOver (x : lisseEtaleSite X) :
    HasSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} := by
  exact lowerHasSheafify _ (canonicalLisseEtaleSectionSmallOver X x)

/-- Finite limits descend from upper sheafification on the original flat site. -/
instance canonicalFlatFppfHasSheafify :
    HasSheafify (flatFppfTopology X) AddCommGrpCat.{u} := by
  exact lowerHasSheafify _ (canonicalFlatFppfSectionSmall X)

/-- Strong sheafification on every actual flat slice, for arbitrary presheaves. -/
instance canonicalFlatFppfHasSheafifyOver (x : flatFppfSite X) :
    HasSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u} := by
  exact lowerHasSheafify _ (canonicalFlatFppfSectionSmallOver X x)

/-- The chosen lisse unit inherits local injectivity through the unit comparison. -/
theorem canonicalLisseEtaleToSheafify_isLocallyInjective
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective (lisseEtaleTopology X)
      (toSheafify (lisseEtaleTopology X) P) := by
  exact lowerToSheafify_isLocallyInjective _ (canonicalLisseEtaleSectionSmall X) P

/-- The chosen lisse unit inherits local surjectivity through the unit comparison. -/
theorem canonicalLisseEtaleToSheafify_isLocallySurjective
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective (lisseEtaleTopology X)
      (toSheafify (lisseEtaleTopology X) P) := by
  exact lowerToSheafify_isLocallySurjective _ (canonicalLisseEtaleSectionSmall X) P

/-- The chosen flat unit inherits local injectivity through the unit comparison. -/
theorem canonicalFlatFppfToSheafify_isLocallyInjective
    (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective (flatFppfTopology X)
      (toSheafify (flatFppfTopology X) P) := by
  exact lowerToSheafify_isLocallyInjective _ (canonicalFlatFppfSectionSmall X) P

/-- The chosen flat unit inherits local surjectivity through the unit comparison. -/
theorem canonicalFlatFppfToSheafify_isLocallySurjective
    (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective (flatFppfTopology X)
      (toSheafify (flatFppfTopology X) P) := by
  exact lowerToSheafify_isLocallySurjective _ (canonicalFlatFppfSectionSmall X) P

/-- Local injectivity also holds for arbitrary presheaves on a lisse slice. -/
theorem canonicalLisseEtaleToSheafifyOver_isLocallyInjective (x : lisseEtaleSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective ((lisseEtaleTopology X).over x)
      (toSheafify ((lisseEtaleTopology X).over x) P) := by
  exact lowerToSheafify_isLocallyInjective _ (canonicalLisseEtaleSectionSmallOver X x) P

/-- Local surjectivity also holds for arbitrary presheaves on a lisse slice. -/
theorem canonicalLisseEtaleToSheafifyOver_isLocallySurjective (x : lisseEtaleSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective ((lisseEtaleTopology X).over x)
      (toSheafify ((lisseEtaleTopology X).over x) P) := by
  exact lowerToSheafify_isLocallySurjective _ (canonicalLisseEtaleSectionSmallOver X x) P

/-- Local injectivity also holds for arbitrary presheaves on a flat slice. -/
theorem canonicalFlatFppfToSheafifyOver_isLocallyInjective (x : flatFppfSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective ((flatFppfTopology X).over x)
      (toSheafify ((flatFppfTopology X).over x) P) := by
  exact lowerToSheafify_isLocallyInjective _ (canonicalFlatFppfSectionSmallOver X x) P

/-- Local surjectivity also holds for arbitrary presheaves on a flat slice. -/
theorem canonicalFlatFppfToSheafifyOver_isLocallySurjective (x : flatFppfSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective ((flatFppfTopology X).over x)
      (toSheafify ((flatFppfTopology X).over x) P) := by
  exact lowerToSheafify_isLocallySurjective _ (canonicalFlatFppfSectionSmallOver X x) P

/-- Sheafification inverts exactly the locally bijective maps on the lisse site. -/
instance canonicalLisseEtaleWEqualsLocallyBijective :
    (lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact lowerWEqualsLocallyBijective _ (canonicalLisseEtaleSectionSmall X)

/-- The same criterion on every lisse slice, independently of global restriction. -/
instance canonicalLisseEtaleWEqualsLocallyBijectiveOver (x : lisseEtaleSite X) :
    ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact lowerWEqualsLocallyBijective _ (canonicalLisseEtaleSectionSmallOver X x)

/-- Sheafification inverts exactly the locally bijective maps on the flat site. -/
instance canonicalFlatFppfWEqualsLocallyBijective :
    (flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact lowerWEqualsLocallyBijective _ (canonicalFlatFppfSectionSmall X)

/-- The same criterion on every flat slice, independently of global restriction. -/
instance canonicalFlatFppfWEqualsLocallyBijectiveOver (x : flatFppfSite X) :
    ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact lowerWEqualsLocallyBijective _ (canonicalFlatFppfSectionSmallOver X x)

abbrev canonicalLisseEtaleSheafificationObj
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (lisseEtaleTopology X)
  exact lowerSheafificationObj _ (canonicalLisseEtaleSectionSmall X) P

abbrev canonicalLisseEtaleSheafificationObjOver (x : lisseEtaleSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((lisseEtaleTopology X).over x)
  exact lowerSheafificationObj _ (canonicalLisseEtaleSectionSmallOver X x) P

abbrev canonicalFlatFppfSheafificationObj
    (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (flatFppfTopology X) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify (flatFppfTopology X)
  exact lowerSheafificationObj _ (canonicalFlatFppfSectionSmall X) P

abbrev canonicalFlatFppfSheafificationObjOver (x : flatFppfSite X)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf ((flatFppfTopology X).over x) AddCommGrpCat.{u} := by
  letI := coefficientUpperHasWeakSheafify ((flatFppfTopology X).over x)
  exact lowerSheafificationObj _ (canonicalFlatFppfSectionSmallOver X x) P

theorem canonicalLisseEtaleTypeSectionSmall
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ (Type u)) (V : (lisseEtaleSite X)ᵒᵖ) :
    Small.{u} ((sheafify (lisseEtaleTopology X)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  simpa only [op_unop] using
    (lissePointed_typeSectionSmall X V.unop P)

/- The slice certificate uses the arrow carried by the given slice object,
   so no representative or auxiliary slice continuity input is selected. -/
theorem canonicalLisseEtaleTypeSectionSmallOver (x : lisseEtaleSite X)
    (P : (Over x)ᵒᵖ ⥤ (Type u)) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((lisseEtaleTopology X).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  have h := lissePointedOver_typeSectionSmall X V.unop.left x P V.unop.hom
  let e : Over.mk V.unop.hom ≅ V.unop :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _ ≫ V.unop.hom) = V.unop.hom
      simp)
  let i := (sheafify ((lisseEtaleTopology X).over x)
    (P ⋙ uliftFunctor.{u + 1, u})).mapIso e.op
  letI : Small.{u} ((sheafify ((lisseEtaleTopology X).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj (op (Over.mk V.unop.hom))) := h
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

theorem canonicalFlatFppfTypeSectionSmall
    (P : (flatFppfSite X)ᵒᵖ ⥤ (Type u)) (V : (flatFppfSite X)ᵒᵖ) :
    Small.{u} ((sheafify (flatFppfTopology X)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  simpa only [op_unop] using
    (flatPointed_typeSectionSmall X V.unop P)

theorem canonicalFlatFppfTypeSectionSmallOver (x : flatFppfSite X)
    (P : (Over x)ᵒᵖ ⥤ (Type u)) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((flatFppfTopology X).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  have h := flatPointedOver_typeSectionSmall X V.unop.left x P V.unop.hom
  let e : Over.mk V.unop.hom ≅ V.unop :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _ ≫ V.unop.hom) = V.unop.hom
      simp)
  let i := (sheafify ((flatFppfTopology X).over x)
    (P ⋙ uliftFunctor.{u + 1, u})).mapIso e.op
  letI : Small.{u} ((sheafify ((flatFppfTopology X).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj (op (Over.mk V.unop.hom))) := h
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1
/-- Original set-valued sheafification from the fixed geometric charts. -/
instance canonicalLisseEtaleTypeHasSheafify :
    HasSheafify (lisseEtaleTopology X) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalLisseEtaleTypeSectionSmall X)

/-- Original set-valued sheafification on every actual slice. -/
instance canonicalLisseEtaleTypeHasSheafifyOver (x : lisseEtaleSite X) :
    HasSheafify ((lisseEtaleTopology X).over x) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalLisseEtaleTypeSectionSmallOver X x)

/-- Original set-valued sheafification from the fixed geometric charts. -/
instance canonicalFlatFppfTypeHasSheafify :
    HasSheafify (flatFppfTopology X) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalFlatFppfTypeSectionSmall X)

/-- Original set-valued sheafification on every actual slice. -/
instance canonicalFlatFppfTypeHasSheafifyOver (x : flatFppfSite X) :
    HasSheafify ((flatFppfTopology X).over x) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalFlatFppfTypeSectionSmallOver X x)

end CanonicalOriginalEndpoints

/-! All-degree comparisons for the canonical original abelian endpoints. -/

/-- Coefficient lifting on the original lisseEtale endpoint, with no external Ext premise. -/
def originalLisseEtaleCohomologyLiftIso
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    originalLisseEtaleCohomology X F p ≅ lisseEtaleCohomology X F p :=
  CoefficientUniverse.originalCohomologyLiftIso (lisseEtaleTopology X) F p

/-- The coefficient comparison on this very slice, supplied by canonical sheafification. -/
def originalLisseEtaleCohomologyOverLiftIso
    (F : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u}) (x : lisseEtaleSite X) (p : ℕ) :
    originalLisseEtaleCohomologyOver X F x p ≅ lisseEtaleCohomologyOver X F x p :=
  CoefficientUniverse.originalCohomologyOverLiftIso (lisseEtaleTopology X) F x p

/-- Coefficient lifting on the original flatFppf endpoint, with no external Ext premise. -/
def originalFlatFppfCohomologyLiftIso
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    originalFlatFppfCohomology X F p ≅ flatFppfCohomology X F p :=
  CoefficientUniverse.originalCohomologyLiftIso (flatFppfTopology X) F p

/-- The coefficient comparison on this very slice, supplied by canonical sheafification. -/
def originalFlatFppfCohomologyOverLiftIso
    (F : Sheaf (flatFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X) (p : ℕ) :
    originalFlatFppfCohomologyOver X F x p ≅ flatFppfCohomologyOver X F x p :=
  CoefficientUniverse.originalCohomologyOverLiftIso (flatFppfTopology X) F x p

/-! Ambient sites and their slices use the existing scheme-local charts.
The distinguished point is transported by its specified geometric isomorphism. -/

open AlgebraicGeometry.GroupoidsOver.Sheafification

omit [AlgebraicStack X]

/-- Original-coefficient section bound on the ambient Etale site. -/
theorem canonicalEtaleTypeSectionSmall
    (P : X.totalᵒᵖ ⥤ Type u) (V : X.totalᵒᵖ) :
    Small.{u} ((sheafify (X.etaleTopology)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  letI := typeSectionSmall (Etale.stackLocalToTotal X V.unop)
    (Etale.relativeBasisTopology (X.p.obj V.unop).left) (X.etaleTopology) P
    (none : Etale.RelativeBasis (X.p.obj V.unop).left)
  let e := (sheafify (X.etaleTopology) (P ⋙ uliftFunctor.{u + 1, u})).mapIso
    (Etale.stackLocalPointIso X V.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso e.hom).1

/-- The local chart slice retains the actual arrow to any ambient target. -/
theorem canonicalEtaleTypeSectionSmallOver (x : X.total)
    (P : (Over x)ᵒᵖ ⥤ Type u) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((X.etaleTopology).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  let q := Etale.stackLocalPointIso X V.unop.left
  letI := typeSectionSmallOver (Etale.stackLocalToTotal X V.unop.left)
    (Etale.relativeBasisTopology (X.p.obj V.unop.left).left) (X.etaleTopology) P
    (none : Etale.RelativeBasis (X.p.obj V.unop.left).left) (q.hom ≫ V.unop.hom)
  let e : Over.mk (q.hom ≫ V.unop.hom) ≅ V.unop :=
    Over.isoMk q (by rfl)
  let t := (sheafify ((X.etaleTopology).over x)
    (P ⋙ uliftFunctor.{u + 1, u})).mapIso e.op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso t.hom).1

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalEtaleTypeHasSheafify :
    HasSheafify (X.etaleTopology) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalEtaleTypeSectionSmall X)

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalEtaleTypeHasSheafifyOver (x : X.total) :
    HasSheafify ((X.etaleTopology).over x) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalEtaleTypeSectionSmallOver X x)

/-- The local chart slice retains the actual arrow to any ambient target. -/
theorem canonicalEtaleSectionSmallOver (x : X.total)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((X.etaleTopology).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  let q := Etale.stackLocalPointIso X V.unop.left
  letI := sectionSmallOver (Etale.stackLocalToTotal X V.unop.left)
    (Etale.relativeBasisTopology (X.p.obj V.unop.left).left) (X.etaleTopology) P
    (none : Etale.RelativeBasis (X.p.obj V.unop.left).left) (q.hom ≫ V.unop.hom)
  let e : Over.mk (q.hom ≫ V.unop.hom) ≅ V.unop :=
    Over.isoMk q (by rfl)
  let t := (sheafify ((X.etaleTopology).over x)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso e.op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso t.hom).1

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalEtaleHasSheafify :
    HasSheafify (X.etaleTopology) (AddCommGrpCat.{u}) := by
  letI := coefficientUpperHasSheafify X.etaleTopology
  letI : HasWeakSheafify X.etaleTopology AddCommGrpCat.{u + 1} :=
    HasSheafify.isRightAdjoint
  apply lowerHasSheafify X.etaleTopology
  intro P V
  letI := sectionSmall (Etale.stackLocalToTotal X V.unop)
    (Etale.relativeBasisTopology (X.p.obj V.unop).left) X.etaleTopology P
    (none : Etale.RelativeBasis (X.p.obj V.unop).left)
  let e := (sheafify X.etaleTopology (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso
    (Etale.stackLocalPointIso X V.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso e.hom).1

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalEtaleHasSheafifyOver (x : X.total) :
    HasSheafify ((X.etaleTopology).over x) (AddCommGrpCat.{u}) := by
  exact lowerHasSheafify _ (canonicalEtaleSectionSmallOver X x)

/-- Original-coefficient section bound on the ambient InheritedFppf site. -/
theorem canonicalInheritedFppfTypeSectionSmall
    (P : X.totalᵒᵖ ⥤ Type u) (V : X.totalᵒᵖ) :
    Small.{u} ((sheafify (inheritedFppfTopology X)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  letI := typeSectionSmall (stackLocalToTotal X V.unop)
    (relativeBasisTopology (X.p.obj V.unop).left) (inheritedFppfTopology X) P
    (none : RelativeBasis (X.p.obj V.unop).left)
  let e := (sheafify (inheritedFppfTopology X) (P ⋙ uliftFunctor.{u + 1, u})).mapIso
    (stackLocalPointIso X V.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso e.hom).1

/-- The local chart slice retains the actual arrow to any ambient target. -/
theorem canonicalInheritedFppfTypeSectionSmallOver (x : X.total)
    (P : (Over x)ᵒᵖ ⥤ Type u) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((inheritedFppfTopology X).over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj V) := by
  let q := stackLocalPointIso X V.unop.left
  letI := typeSectionSmallOver (stackLocalToTotal X V.unop.left)
    (relativeBasisTopology (X.p.obj V.unop.left).left) (inheritedFppfTopology X) P
    (none : RelativeBasis (X.p.obj V.unop.left).left) (q.hom ≫ V.unop.hom)
  let e : Over.mk (q.hom ≫ V.unop.hom) ≅ V.unop :=
    Over.isoMk q (by rfl)
  let t := (sheafify ((inheritedFppfTopology X).over x)
    (P ⋙ uliftFunctor.{u + 1, u})).mapIso e.op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso t.hom).1

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalInheritedFppfTypeHasSheafify :
    HasSheafify (inheritedFppfTopology X) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalInheritedFppfTypeSectionSmall X)

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalInheritedFppfTypeHasSheafifyOver (x : X.total) :
    HasSheafify ((inheritedFppfTopology X).over x) (Type u) := by
  exact Types.lowerHasSheafify _ (canonicalInheritedFppfTypeSectionSmallOver X x)

/-- The local chart slice retains the actual arrow to any ambient target. -/
theorem canonicalInheritedFppfSectionSmallOver (x : X.total)
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify ((inheritedFppfTopology X).over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  let q := stackLocalPointIso X V.unop.left
  letI := sectionSmallOver (stackLocalToTotal X V.unop.left)
    (relativeBasisTopology (X.p.obj V.unop.left).left) (inheritedFppfTopology X) P
    (none : RelativeBasis (X.p.obj V.unop.left).left) (q.hom ≫ V.unop.hom)
  let e : Over.mk (q.hom ≫ V.unop.hom) ≅ V.unop :=
    Over.isoMk q (by rfl)
  let t := (sheafify ((inheritedFppfTopology X).over x)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso e.op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso t.hom).1

/-- Canonical ambient sheafification, with no external local-site family. -/
instance canonicalInheritedFppfHasSheafifyOver (x : X.total) :
    HasSheafify ((inheritedFppfTopology X).over x) (AddCommGrpCat.{u}) := by
  exact lowerHasSheafify _ (canonicalInheritedFppfSectionSmallOver X x)

end AlgebraicGeometry.AlgebraicStack.SmallCoefficients
