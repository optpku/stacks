module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.ChangeOfSite
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.Representability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Covering properties of groupoid quotients in algebraic spaces

A quotient map for an equivalence-relation groupoid with flat, locally finitely
presented source and target is surjective, flat, and locally of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A morphism identifying its target with the canonical fppf quotient of an
equivalence-relation groupoid whose source and target are flat and locally of finite
presentation is surjective, flat, and locally of finite presentation. -/
theorem quotientHom_surjective_flat_locallyOfFinitePresentation
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {F : AlgebraicSpace S} (q : G.U.left ⟶ F)
    (h_equalizes : G.toPreRelation.t.left ≫ q = G.toPreRelation.s.left ≫ q)
    [IsEquivalenceRelation G.t G.s]
    [AlgebraicSpace.Flat G.s.left] [AlgebraicSpace.Flat G.t.left]
    [AlgebraicSpace.LocallyOfFinitePresentation G.s.left]
    [AlgebraicSpace.LocallyOfFinitePresentation G.t.left]
    [IsIso (G.toPreRelation.quotientSheafDesc q h_equalizes)] :
    AlgebraicSpace.Surjective q ∧ AlgebraicSpace.Flat q ∧
      AlgebraicSpace.LocallyOfFinitePresentation q := sorry

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace

/-- A flat locally finitely presented equivalence-relation groupoid in algebraic spaces has
an algebraic-space quotient: an fppf sheaf locally bijective to its quotient presheaf is
an algebraic space. -/
@[stacks 04S6]
theorem IsAlgebraicSpace.of_groupoidAlgebraicSpace {S : Scheme.{u}}
    {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    [IsEquivalenceRelation G.t G.s] [Flat G.s.left] [Flat G.t.left]
    [LocallyOfFinitePresentation G.s.left] [LocallyOfFinitePresentation G.t.left]
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (η : G.toPreRelation.quotientPresheaf ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) η)
    (hη_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) η) :
    IsAlgebraicSpace F :=
  sorry

/-- A flat locally finitely presented equivalence-relation groupoid scheme has an
algebraic-space quotient: an fppf sheaf locally bijective to its quotient presheaf is
an algebraic space. -/
@[stacks 04S6]
theorem IsAlgebraicSpace.of_groupoidScheme {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsEquivalenceRelation G.t G.s] [AlgebraicGeometry.Flat G.s.left]
    [AlgebraicGeometry.Flat G.t.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.s.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.t.left]
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (η : G.toPreRelation.quotientPresheaf ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) η)
    (hη_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) η) :
    IsAlgebraicSpace F :=
  sorry

end AlgebraicGeometry.AlgebraicSpace


namespace AlgebraicGeometry.GroupoidScheme

open ChosenBigFppfSite

/-- A locally bijective comparison on the chosen site induces a locally
bijective comparison from the full quotient presheaf to the specified
extension. Both scheme objects must actually be represented in the chosen
site. No local-bijectivity assumption on the full site is requested. -/
theorem chosenQuotientHom_isLocallyBijective
    (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
    [Small.{u} 𝒮.carrier]
    [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
    (G : GroupoidScheme (𝒮.toScheme.obj S)) (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over (𝒮.toScheme.obj S))
        (G.chosenQuotientHom 𝒮 S U R eU eR η) ∧
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over (𝒮.toScheme.obj S))
        (G.chosenQuotientHom 𝒮 S U R eU eR η) := sorry

end AlgebraicGeometry.GroupoidScheme

namespace AlgebraicGeometry.AlgebraicSpace

open ChosenBigFppfSite

/-- The chosen-site form of bootstrap alternative (2), in the shared model.
The sheaf and local-bijectivity inputs live on the given chosen site. The
object and arrow schemes have specified identifications in that site, and
the conclusion uses the explicit extension, with atlas compatibility given
by `GroupoidScheme.quotientMk_chosenQuotientHom`. -/
@[stacks 04S6]
theorem IsAlgebraicSpace.of_groupoidScheme_chosenFppf
    (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
    [Small.{u} 𝒮.carrier]
    [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
    (G : GroupoidScheme (𝒮.toScheme.obj S))
    [IsEquivalenceRelation G.t G.s]
    [AlgebraicGeometry.Flat G.s.left] [AlgebraicGeometry.Flat G.t.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.s.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.t.left]
    (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    IsAlgebraicSpace ((toFullSheaf 𝒮 S).obj F).obj := by
  obtain ⟨hinj, hsurj⟩ :=
    G.chosenQuotientHom_isLocallyBijective 𝒮 S U R eU eR η hη_inj hη_surj
  exact IsAlgebraicSpace.of_groupoidScheme G ((toFullSheaf 𝒮 S).obj F).property
    (G.chosenQuotientHom 𝒮 S U R eU eR η) hinj hsurj

end AlgebraicGeometry.AlgebraicSpace

noncomputable section

namespace AlgebraicGeometry.ChosenBigFppfSite

/-- The shared algebraic-space model of a quotient presented on the chosen
site. Its underlying functor is specified, and no atlas or inverse is chosen
from a bootstrap existence statement. Sheafness of `F` is needed for its
recovery by `toFullUnit_isLocallyBijective`, not for algebraicity of the
sheafification of its extension. -/
def groupoidSchemeQuotientSpace
    (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
    [Small.{u} 𝒮.carrier]
    [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
    (G : GroupoidScheme (𝒮.toScheme.obj S))
    [IsEquivalenceRelation G.t G.s]
    [AlgebraicGeometry.Flat G.s.left] [AlgebraicGeometry.Flat G.t.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.s.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.t.left]
    (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    AlgebraicSpace (𝒮.toScheme.obj S) :=
  toFullAlgebraicSpace 𝒮 S F
    (AlgebraicSpace.IsAlgebraicSpace.of_groupoidScheme_chosenFppf
      𝒮 S G U R eU eR η hη_inj hη_surj)

/-- Recovery of the original chosen-site sheaf by the specified unit into
restriction of the shared quotient model. Sheafness is an explicit premise
of this source-facing comparison, and all geometric and size premises of the
bootstrap construction remain visible. -/
theorem groupoidSchemeQuotientSpace_recovery
    (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
    [Small.{u} 𝒮.carrier]
    [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
    (G : GroupoidScheme (𝒮.toScheme.obj S))
    [IsEquivalenceRelation G.t G.s]
    [AlgebraicGeometry.Flat G.s.left] [AlgebraicGeometry.Flat G.t.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.s.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.t.left]
    (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (𝒮.bigTopology S) F)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    let X := groupoidSchemeQuotientSpace 𝒮 S G U R eU eR η hη_inj hη_surj
    ∃ ε : F ⟶ (toFullOver 𝒮 S).op ⋙ X.functorOfPoints,
      ε = toFullUnit 𝒮 S F ∧
        Presheaf.IsLocallyInjective (𝒮.bigTopology S) ε ∧
        Presheaf.IsLocallySurjective (𝒮.bigTopology S) ε :=
  ⟨toFullUnit 𝒮 S F, rfl, toFullUnit_isLocallyBijective 𝒮 S F hF⟩

/-- The actual recovery isomorphism for the scheme quotient, with the
specified unit as forward map. Its inverse uses the proved unit theorem,
independently of the bootstrap recognition proof. -/
def groupoidSchemeQuotientSpace_recoveryIso
    (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
    [Small.{u} 𝒮.carrier]
    [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
    (G : GroupoidScheme (𝒮.toScheme.obj S))
    [IsEquivalenceRelation G.t G.s]
    [AlgebraicGeometry.Flat G.s.left] [AlgebraicGeometry.Flat G.t.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.s.left]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.t.left]
    (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (𝒮.bigTopology S) F)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    F ≅ (toFullOver 𝒮 S).op ⋙
      (groupoidSchemeQuotientSpace 𝒮 S G U R eU eR η hη_inj hη_surj).functorOfPoints :=
  toFullRecoveryIso 𝒮 S ⟨F, hF⟩


end AlgebraicGeometry.ChosenBigFppfSite

end


noncomputable section

open CategoryTheory.Limits AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.ChosenBigFppfSite

/- The bounded branch uses Type u-valued sheaves on a carrier small in u.
Left exactness of the specified inverse image follows from the actual slice
inclusion and Type u sheafification, without an extra caller premise. -/
variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
variable [Small.{u} 𝒮.carrier]

local instance boundedBootstrapFull : 𝒮.toScheme.Full := 𝒮.fullyFaithful.full
local instance boundedBootstrapFaithful : 𝒮.toScheme.Faithful := 𝒮.fullyFaithful.faithful
local instance boundedBootstrapSubcanonical : 𝒮.toGrothendieck.Subcanonical :=
  toGrothendieck_subcanonical 𝒮
local instance boundedBootstrapPullbacks :
    PreservesLimitsOfShape WalkingCospan 𝒮.toScheme := 𝒮.spec.toScheme_preservesPullbacks
local instance boundedBootstrapContinuous :
    (toFullOver 𝒮 S).IsContinuous (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) := toFullOver_isContinuous 𝒮 S
local instance boundedBootstrapContinuousSlice :
    (slicePost 𝒮.toScheme S).IsContinuous (𝒮.toGrothendieck.over S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) := toFullOver_isContinuous 𝒮 S

variable [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]

/- Flatness and small comma categories make the actual presheaf Kan extension
left exact. Compose with Type u fppf sheafification and compare the two
specified left adjoints; no sheafification on the source site is required. -/
theorem boundedBootstrapLeftExactChosen_exists : PreservesFiniteLimits
    ((toFullOver 𝒮 S).sheafPullback (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) := by
  letI : Small.{u} (Over S) := by
    unfold Over
    infer_instance
  letI := toFullOver_representablyFlat 𝒮 S
  letI : PreservesFiniteLimits
      ((toFullOver 𝒮 S).op.lan : ((Over S)ᵒᵖ ⥤ Type u) ⥤ _) :=
    Functor.typePresheafLan_preservesFiniteLimits_of_small (toFullOver 𝒮 S)
  letI : PreservesFiniteLimits
      (presheafToSheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)) :=
    Scheme.FppfSheafification.presheafToSheafFppf_preservesFiniteLimits
  letI : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (toFullOver 𝒮 S) (Type u)
        (𝒮.bigTopology S) (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso (toFullOver 𝒮 S) (Type u)
      (𝒮.bigTopology S) (Scheme.fppfTopology.over (𝒮.toScheme.obj S))).symm

local instance boundedBootstrapLeftExactChosen : PreservesFiniteLimits
    ((toFullOver 𝒮 S).sheafPullback (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) :=
  boundedBootstrapLeftExactChosen_exists 𝒮 S

local instance boundedBootstrapLeftExactSlice : PreservesFiniteLimits
    ((slicePost 𝒮.toScheme S).sheafPullback (Type u)
      (𝒮.toGrothendieck.over S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) := by
  change PreservesFiniteLimits
    ((toFullOver 𝒮 S).sheafPullback (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
  infer_instance

/-- The existing inverse-image model and the explicitly specified Kan
extension/sheafification agree by uniqueness of the proved adjunctions.
This comparison is not obtained by inverting the recovery unit. -/
def boundedBootstrapSheafIso (F : Sheaf (𝒮.bigTopology S) (Type u)) :
    (ChangeOfSite.inverseImage 𝒮.toScheme S 𝒮.toGrothendieck Scheme.fppfTopology).obj F ≅
      (toFullSheaf 𝒮 S).obj F.obj :=
  (Functor.sheafPullbackConstruction.sheafPullbackIso
    (toFullOver 𝒮 S) (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))).app F

/-- Naturality gives, in particular, compatibility of the object and
relation comparisons with both endpoint maps of the original groupoid. -/
theorem boundedBootstrapSheafIso_naturality
    {X Y : Sheaf (𝒮.bigTopology S) (Type u)} (f : X ⟶ Y) :
    (ChangeOfSite.inverseImage 𝒮.toScheme S 𝒮.toGrothendieck Scheme.fppfTopology).map f ≫
        (boundedBootstrapSheafIso 𝒮 S Y).hom =
      (boundedBootstrapSheafIso 𝒮 S X).hom ≫ (toFullSheaf 𝒮 S).map f.hom :=
  (Functor.sheafPullbackConstruction.sheafPullbackIso
    (toFullOver 𝒮 S) (Type u) (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))).hom.naturality f

/-- Transport of the geometric bootstrap hypotheses from the original
chosen site. Monicity explicitly expresses that the groupoid is a relation;
the internal groupoid laws alone do not assert this source hypothesis. -/
theorem boundedGroupoidInverseImage_bootstrapProperties
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    [Mono (prod.lift G.toSheafGroupoid.t G.toSheafGroupoid.s)]
    (hs_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.s)
    (ht_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.t)
    (hs_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.s)
    (ht_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.t) :
    IsEquivalenceRelation G.inverseImage.t G.inverseImage.s ∧
      AlgebraicSpace.Flat G.inverseImage.s.left ∧ AlgebraicSpace.Flat G.inverseImage.t.left ∧
      AlgebraicSpace.LocallyOfFinitePresentation G.inverseImage.s.left ∧
      AlgebraicSpace.LocallyOfFinitePresentation G.inverseImage.t.left := sorry

/-- Local bijectivity of the explicit quotient comparison is transported
from the original chosen site, with its object and relation presentations.
There is no local-bijectivity premise on the full scheme site. -/
theorem boundedGroupoidInverseImage_quotientHom_isLocallyBijective
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over (𝒮.toScheme.obj S))
        (G.inverseImageQuotientHom η) ∧
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over (𝒮.toScheme.obj S))
        (G.inverseImageQuotientHom η) := sorry

/-- Bootstrap alternative (1) for a bounded chosen-site algebraic-space
presentation, in the shared functor-of-points model. The extension and its
quotient and atlas comparisons are specified by actual functors and maps. -/
@[stacks 04S6]
theorem isAlgebraicSpace_groupoidQuotient_extension
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    [Mono (prod.lift G.toSheafGroupoid.t G.toSheafGroupoid.s)]
    (hs_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.s)
    (ht_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.t)
    (hs_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.s)
    (ht_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.t)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    AlgebraicSpace.IsAlgebraicSpace ((toFullSheaf 𝒮 S).obj F.obj).obj := by
  obtain ⟨heq, hs, ht, hsl, htl⟩ := boundedGroupoidInverseImage_bootstrapProperties
    𝒮 S G hs_flat ht_flat hs_lfp ht_lfp
  letI := heq
  letI := hs
  letI := ht
  letI := hsl
  letI := htl
  obtain ⟨hinj, hsurj⟩ := boundedGroupoidInverseImage_quotientHom_isLocallyBijective
    𝒮 S G F η hη_inj hη_surj
  letI := AlgebraicSpace.IsAlgebraicSpace.of_groupoidAlgebraicSpace G.inverseImage
    ((ChangeOfSite.inverseImage 𝒮.toScheme S 𝒮.toGrothendieck
      Scheme.fppfTopology).obj F).property (G.inverseImageQuotientHom η) hinj hsurj
  exact AlgebraicSpace.IsAlgebraicSpace.of_iso
    (G := ((ChangeOfSite.inverseImage 𝒮.toScheme S 𝒮.toGrothendieck
      Scheme.fppfTopology).obj F).obj)
    ((sheafToPresheaf _ _).mapIso (boundedBootstrapSheafIso 𝒮 S F)).symm

/-- The quotient space has exactly the extension of the original sheaf as
its functor of points; no atlas or inverse is selected from a new theorem. -/
def groupoidAlgebraicSpaceQuotientSpace
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    [Mono (prod.lift G.toSheafGroupoid.t G.toSheafGroupoid.s)]
    (hs_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.s)
    (ht_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.t)
    (hs_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.s)
    (ht_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.t)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    AlgebraicSpace (𝒮.toScheme.obj S) :=
  toFullAlgebraicSpace 𝒮 S F.obj
    (isAlgebraicSpace_groupoidQuotient_extension 𝒮 S G
      hs_flat ht_flat hs_lfp ht_lfp F η hη_inj hη_surj)


/-- The actual full quotient map into the specified extension, using only
the forward adjunction comparison after descending quotient classes. -/
def boundedGroupoidQuotientHom
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj) :
    G.inverseImage.toPreRelation.quotientPresheaf ⟶ ((toFullSheaf 𝒮 S).obj F.obj).obj :=
  G.inverseImageQuotientHom η ≫ (boundedBootstrapSheafIso 𝒮 S F).hom.hom

/-- The specified full quotient map agrees with the transported object map. -/
@[simp]
theorem boundedGroupoidQuotientHom_atlas
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj) :
    G.inverseImage.toPreRelation.quotientMk ≫ boundedGroupoidQuotientHom 𝒮 S G F η =
      G.inverseImageQuotientAtlasHom η ≫ (boundedBootstrapSheafIso 𝒮 S F).hom.hom := by
  rw [boundedGroupoidQuotientHom, ← Category.assoc,
    G.quotientMk_inverseImageQuotientHom]

/-- Compatibility also holds for the specified scheme atlas in the
original bounded object presentation. -/
theorem boundedGroupoidQuotientHom_schemeAtlas
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj) :
    inverseImageAtlasHom 𝒮.toScheme S 𝒮.toGrothendieck Scheme.fppfTopology G.U.atlas ≫
        G.inverseImage.toPreRelation.quotientMk ≫ boundedGroupoidQuotientHom 𝒮 S G F η =
      inverseImageAtlasHom 𝒮.toScheme S 𝒮.toGrothendieck Scheme.fppfTopology
        (G.U.atlas ≫ G.quotientMk ≫ η) ≫ (boundedBootstrapSheafIso 𝒮 S F).hom.hom := by
  simpa only [boundedGroupoidQuotientHom, Category.assoc] using
    congrArg (fun f ↦ f ≫ (boundedBootstrapSheafIso 𝒮 S F).hom.hom)
      (G.atlas_inverseImageQuotientHom η)

/-- Recovery uses the specified Kan/sheafification unit on the original
site, without selecting an inverse from its local bijectivity. -/
theorem groupoidAlgebraicSpaceQuotientSpace_recovery
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    [Mono (prod.lift G.toSheafGroupoid.t G.toSheafGroupoid.s)]
    (hs_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.s)
    (ht_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.t)
    (hs_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.s)
    (ht_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.t)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    let X := groupoidAlgebraicSpaceQuotientSpace 𝒮 S G
      hs_flat ht_flat hs_lfp ht_lfp F η hη_inj hη_surj
    ∃ ε : F.obj ⟶ (toFullOver 𝒮 S).op ⋙ X.functorOfPoints,
      ε = toFullUnit 𝒮 S F.obj ∧
      Presheaf.IsLocallyInjective (𝒮.bigTopology S) ε ∧
      Presheaf.IsLocallySurjective (𝒮.bigTopology S) ε :=
  ⟨toFullUnit 𝒮 S F.obj, rfl, toFullUnit_isLocallyBijective 𝒮 S F.obj F.property⟩

/-- The actual recovery isomorphism for the algebraic-space quotient, with the
specified unit as forward map. Its inverse uses the proved unit theorem,
independently of the bootstrap recognition proof. -/
def groupoidAlgebraicSpaceQuotientSpace_recoveryIso
    (G : GroupoidAlgebraicSpace.GroupoidOnSlice 𝒮.toScheme 𝒮.toGrothendieck S)
    [Mono (prod.lift G.toSheafGroupoid.t G.toSheafGroupoid.s)]
    (hs_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.s)
    (ht_flat : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.Flat) G.t)
    (hs_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.s)
    (ht_lfp : OnSlice.OnEtaleCharts 𝒮.toScheme 𝒮.toGrothendieck S (@AlgebraicGeometry.LocallyOfFinitePresentation) G.t)
    (F : Sheaf (𝒮.bigTopology S) (Type u)) (η : G.quotientPresheaf ⟶ F.obj)
    (hη_inj : Presheaf.IsLocallyInjective (𝒮.bigTopology S) η)
    (hη_surj : Presheaf.IsLocallySurjective (𝒮.bigTopology S) η) :
    F.obj ≅ (toFullOver 𝒮 S).op ⋙
      (groupoidAlgebraicSpaceQuotientSpace 𝒮 S G
      hs_flat ht_flat hs_lfp ht_lfp F η hη_inj hη_surj).functorOfPoints :=
  toFullRecoveryIso 𝒮 S F


end AlgebraicGeometry.ChosenBigFppfSite

end
