module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.CategoryTheory.Sites.Topos.Retraction
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Containment of chosen big-site presentations

Seed extension is separate from containment of the entire site. Actual
containment records a comparison functor over schemes that preserves every
covering family. Common extensions do not shrink the object universe.
The source-facing version uses the existing `SchAlphaBigSite` model.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.ChosenBigSite

variable {P : Precoverage Scheme.{u}}

/-- The ambient schemes represented by the selected objects of a chosen big-site
presentation. -/
def seedSchemesImage (X : ChosenBigSite.{u, v} P) : Set Scheme.{u} :=
  X.toScheme.obj '' X.seedSchemes

/-- Membership in the ambient image of the selected objects of a chosen
big-site presentation. -/
theorem mem_seedSchemesImage_iff (X : ChosenBigSite.{u, v} P) (T : Scheme.{u}) :
    T ∈ seedSchemesImage X ↔
      ∃ S : X.carrier, S ∈ X.seedSchemes ∧ X.toScheme.obj S = T := Iff.rfl

/-- The ambient target schemes and mapped presieves represented by the selected
covering families of a chosen big-site presentation. -/
def seedCoveringsImage (X : ChosenBigSite.{u, v} P) :
    Set (Σ T : Scheme.{u}, Presieve T) :=
  { q | ∃ (T : X.carrier) (R : Presieve T),
      R ∈ X.seedCoverings T ∧
        q = ⟨X.toScheme.obj T, R.map X.toScheme⟩ }

/-- Membership in the ambient image of the selected covering families of a
chosen big-site presentation. -/
theorem mem_seedCoveringsImage_iff (X : ChosenBigSite.{u, v} P)
    (q : Σ T : Scheme.{u}, Presieve T) :
    q ∈ seedCoveringsImage X ↔
      ∃ (T : X.carrier) (R : Presieve T),
        R ∈ X.seedCoverings T ∧
          q = ⟨X.toScheme.obj T, R.map X.toScheme⟩ := Iff.rfl

/-- Extension of the selected input data only. This says nothing about
containment of the entire site. -/
def IsSeedExtension (X : ChosenBigSite.{u, v} P) (Y : ChosenBigSite.{u, w} P) : Prop :=
  seedSchemesImage X ⊆ seedSchemesImage Y ∧
    seedCoveringsImage X ⊆ seedCoveringsImage Y

/-- An actual inclusion of presentations: a functor commuting with the scheme
functors and carrying every covering family to a covering family. The equality
is strict, so every underlying scheme of the source occurs in the target.
No condition on the seed sets can supply this data. -/
structure Inclusion (X : ChosenBigSite.{u, v} P) (Y : ChosenBigSite.{u, w} P) where
  /-- The actual comparison on all objects and morphisms. -/
  functor : X.carrier ⥤ Y.carrier
  /-- The comparison leaves underlying schemes and scheme morphisms unchanged. -/
  over : functor ⋙ Y.toScheme = X.toScheme
  /-- Compatibility with all covering families, not just selected seeds. -/
  map_covering : ∀ {T : X.carrier} (R : Presieve T),
    R ∈ X.pretopology T → R.map functor ∈ Y.pretopology (functor.obj T)

namespace Inclusion

/-- Identity inclusion, independent of the seed selection. -/
def refl (X : ChosenBigSite.{u, v} P) : Inclusion X X where
  functor := 𝟭 X.carrier
  over := rfl
  map_covering {T} R hR := by
    change R.map (𝟭 X.carrier) ∈ X.pretopology T
    rw [Presieve.map_id]
    exact hR

/-- The inverse on hom sets is obtained from the given fully faithful scheme
functor. No inverse or object is selected from an existence theorem. -/
def fullyFaithful {X : ChosenBigSite.{u, v} P} {Y : ChosenBigSite.{u, w} P}
    (I : Inclusion X Y) : I.functor.FullyFaithful := by
  letI := Y.fullyFaithful.faithful
  exact Functor.FullyFaithful.ofCompFaithful (I.over.symm ▸ X.fullyFaithful)

/-- Every object of the source is an actual underlying scheme of the target. -/
theorem schemesImage_subset {X : ChosenBigSite.{u, v} P} {Y : ChosenBigSite.{u, w} P}
    (I : Inclusion X Y) : Set.range X.toScheme.obj ⊆ Set.range Y.toScheme.obj := by
  rintro T ⟨S, rfl⟩
  exact ⟨I.functor.obj S, congrArg (fun F ↦ F.obj S) I.over⟩

/-- Scheme-compatible inclusions preserve pullbacks, since the scheme
functors preserve them and the target scheme functor reflects limits. -/
theorem preservesPullbacks {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan I.functor := by
  letI := Y.fullyFaithful.full
  letI := Y.fullyFaithful.faithful
  letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (I.functor ⋙ Y.toScheme) := I.over.symm ▸ X.spec.toScheme_preservesPullbacks
  exact Limits.preservesLimitsOfShape_of_reflects_of_preserves I.functor Y.toScheme

/-- Cover preservation on the generated topologies follows from preservation
of every covering family. -/
theorem coverPreserving {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) :
    CoverPreserving X.toGrothendieck Y.toGrothendieck I.functor := by
  constructor
  rintro T S ⟨R, hR, hRS⟩
  refine ⟨R.map I.functor, I.map_covering R hR, ?_⟩
  exact le_trans (Presieve.map_monotone (F := I.functor) hRS)
    (Presieve.map_le_functorPushforward I.functor S.arrows)

/-- Continuity uses the pullback and covering laws of actual presentations;
it does not require a terminal object in an unanchored presentation. -/
theorem isContinuous {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) :
    I.functor.IsContinuous X.toGrothendieck Y.toGrothendieck := by
  letI := X.hasPullbacks
  letI := I.preservesPullbacks
  letI : I.functor.PreservesOneHypercovers.{max u v}
      X.toGrothendieck Y.toGrothendieck :=
    Functor.PreservesOneHypercovers.of_coverPreserving I.coverPreserving
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An ambient covering refinement in the source presentation lifts a target
covering sieve. Fullness of the target scheme functor lifts the component
factorizations; arbitrary ambient cover sources need not be represented. -/
theorem isCocontinuous {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) :
    I.functor.IsCocontinuous X.toGrothendieck Y.toGrothendieck := by
  constructor
  rintro T S ⟨R, hR, hRS⟩
  obtain ⟨𝒰, h𝒰⟩ := Y.spec.covering_exists_cover hR
  have hspec := I.over.symm ▸ X.spec
  obtain ⟨𝒱, h𝒱, ⟨φ⟩⟩ := hspec.covering_exists_refinement 𝒰
  refine ⟨𝒱.toPresieve, h𝒱, ?_⟩
  change Presieve.ofArrows (fun i ↦ (𝒱.obj i).left) (fun i ↦ (𝒱.obj i).hom) ≤ _
  rw [Presieve.ofArrows_le_iff]
  intro i
  have hi : R.map Y.toScheme (𝒰.f (φ.f i)) := by
    rw [h𝒰]
    exact Presieve.ofArrows.mk _
  obtain ⟨Z, hZ, g, hg, heq⟩ := Presieve.map_iff.mp hi
  let b := Y.fullyFaithful.preimage ((φ.φ i).left ≫ (eqToIso hZ).inv)
  have hb : b ≫ g = I.functor.map (𝒱.obj i).hom := by
    apply Y.fullyFaithful.map_injective
    calc
      Y.toScheme.map (b ≫ g) =
          (φ.φ i).left ≫ ((eqToIso hZ).inv ≫ (eqToIso hZ).hom) ≫ 𝒰.f (φ.f i) := by
        rw [Functor.map_comp, Y.fullyFaithful.map_preimage, heq]
        simp only [Category.assoc, eqToIso.hom, eqToIso.inv]
      _ = (φ.φ i).left ≫ 𝒰.f (φ.f i) := by
        rw [Iso.inv_hom_id, Category.id_comp]
      _ = Y.toScheme.map (I.functor.map (𝒱.obj i).hom) := Over.w (φ.φ i)
  change S (I.functor.map (𝒱.obj i).hom)
  rw [← hb]
  exact S.downward_closed (hRS _ _ hg) b

/-- The inclusion on slices is continuous as well (Stacks, Tag 022K). -/
theorem overPost_isContinuous {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) (S : X.carrier) :
    (Over.post (X := S) I.functor).IsContinuous
      (X.toGrothendieck.over S) (Y.toGrothendieck.over (I.functor.obj S)) := by
  letI := X.hasPullbacks
  letI := I.preservesPullbacks
  letI : I.functor.PreservesOneHypercovers.{max u v}
      X.toGrothendieck Y.toGrothendieck :=
    Functor.PreservesOneHypercovers.of_coverPreserving I.coverPreserving
  infer_instance

/-- The slice comparison preserves finite limits: it preserves pullbacks,
and the terminal object `S ⟶ S` maps to the terminal object of the target
slice. No terminal object of either unsliced carrier is required. -/
theorem overPost_preservesFiniteLimits {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) (S : X.carrier) :
    Limits.PreservesFiniteLimits (Over.post (X := S) I.functor) := by
  letI := X.hasPullbacks
  letI := I.preservesPullbacks
  letI := Over.over_hasTerminal S
  letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (Over.post (X := S) I.functor) := by
    letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan
        (Over.post (X := S) I.functor ⋙ Over.forget (I.functor.obj S)) :=
      inferInstanceAs (Limits.PreservesLimitsOfShape Limits.WalkingCospan
        (Over.forget S ⋙ I.functor))
    exact Limits.preservesLimitsOfShape_of_reflects_of_preserves _
      (Over.forget (I.functor.obj S))
  letI : Limits.PreservesLimit (Functor.empty.{0} (Over S))
      (Over.post (X := S) I.functor) := by
    apply Limits.preservesLimit_of_preserves_limit_cone (Over.mkIdTerminal (X := S))
    refine (Limits.isLimitMapConeEmptyConeEquiv (Over.post (X := S) I.functor)
      (Over.mk (𝟙 S))).symm ?_
    exact (Over.mkIdTerminal (X := I.functor.obj S)).ofIso
      (Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ I.functor.map (𝟙 S) = 𝟙 _
        simp))
  letI := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal
    (Over.post (X := S) I.functor)
  exact Limits.preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- Slice comparisons for actual site inclusions are representably flat.
Their source has finite limits because it has pullbacks and a terminal
object, and the preceding theorem proves that the comparison preserves them. -/
theorem overPost_representablyFlat {X : ChosenBigSite.{u, v} P}
    {Y : ChosenBigSite.{u, w} P} (I : Inclusion X Y) (S : X.carrier) :
    RepresentablyFlat (Over.post (X := S) I.functor) := by
  letI := X.hasPullbacks
  letI := Over.over_hasTerminal S
  letI : Limits.HasFiniteLimits (Over S) :=
    Limits.hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI := I.overPost_preservesFiniteLimits S
  exact flat_of_preservesFiniteLimits _

end Inclusion

/-- Actual site containment means existence of a comparison over schemes
preserving all covering families. It does not require a particular seed choice. -/
def IsContainedIn (X : ChosenBigSite.{u, v} P) (Y : ChosenBigSite.{u, w} P) : Prop :=
  Nonempty (Inclusion X Y)

/-- The witness includes the actual functor and its covering compatibility. -/
theorem isContainedIn_iff (X : ChosenBigSite.{u, v} P) (Y : ChosenBigSite.{u, w} P) :
    IsContainedIn X Y ↔ Nonempty (Inclusion X Y) := Iff.rfl

/-- A family of presentations of a pretopology has a common site containing
all its objects and coverings. The output universe accommodates the ambient
scheme category and the input universes; no smallness or universe lowering is
asserted. The pretopology assumption supplies closure of covering families. -/
theorem exists_common (J : Pretopology Scheme.{u}) {ι : Type w}
    (X : ι → ChosenBigSite.{u, v} J.toPrecoverage) :
    ∃ Y : ChosenBigSite.{u, max (u + 1) v w} J.toPrecoverage,
      ∀ i, IsContainedIn (X i) Y := sorry

end AlgebraicGeometry.ChosenBigSite

namespace AlgebraicGeometry.SchAlphaBigSite

/-- Stacks, Tag 022J, for the anchored big-site model of Tag 000J. A set of
big Zariski, fppf, or étale sites has a common anchored big site containing all
objects and covering families. The input ordinals form a `u`-small family;
the carrier universe is not lowered. This is an existence statement only:
no site or comparison data is chosen from its proof. -/
theorem exists_common (P : Precoverage Scheme.{u})
    (hP : P = Scheme.zariskiPrecoverage ∨ P = Scheme.fppfPrecoverage ∨
      P = Scheme.etalePrecoverage) {ι : Type u}
    (X : ι → SchAlphaBigSite.{u, v} P) :
    ∃ Y : SchAlphaBigSite.{u, max (u + 1) v} P,
      ∀ i, ChosenBigSite.IsContainedIn (X i).toChosenBigSite Y.toChosenBigSite := sorry

end AlgebraicGeometry.SchAlphaBigSite

namespace AlgebraicGeometry.SchAlphaBigSite

open CategoryTheory.Limits

variable {P : Precoverage Scheme.{u}}

/-- An anchored big site has a terminal object: the empty limit is detected
by its valid comparison with the actual category of schemes. -/
theorem hasTerminal (X : SchAlphaBigSite.{u, v} P) : HasTerminal X.carrier :=
  ⟨fun K ↦ (X.presentation.hasLimit_iff X.valid K).mpr inferInstance⟩

/-- Pullbacks and the terminal object supply all finite limits. -/
theorem hasFiniteLimits (X : SchAlphaBigSite.{u, v} P) : HasFiniteLimits X.carrier := by
  letI := X.hasPullbacks
  letI := hasTerminal X
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The scheme functor of an anchored presentation preserves finite limits,
including the empty limit. -/
theorem toScheme_preservesFiniteLimits (X : SchAlphaBigSite.{u, v} P) :
    PreservesFiniteLimits X.toScheme := by
  letI := X.hasPullbacks
  letI := hasTerminal X
  letI := X.spec.toScheme_preservesPullbacks
  letI := X.presentation.preservesLimitsOfShape X.valid (Discrete.{0} PEmpty)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks X.toScheme

namespace Inclusion

variable {X : SchAlphaBigSite.{u, v} P} {Y : SchAlphaBigSite.{u, w} P}
  (I : ChosenBigSite.Inclusion X.toChosenBigSite Y.toChosenBigSite)

/-- Actual big-site inclusion preserves finite limits, since its composite
with the fully faithful target scheme functor does so. -/
theorem preservesFiniteLimits : PreservesFiniteLimits I.functor := by
  letI := Y.fullyFaithful.full
  letI := Y.fullyFaithful.faithful
  letI : PreservesFiniteLimits (I.functor ⋙ Y.toScheme) :=
    I.over.symm ▸ toScheme_preservesFiniteLimits X
  exact preservesFiniteLimits_of_reflects_of_preserves I.functor Y.toScheme

/- All supplies below are local to this construction. The coefficient universe
contains both carrier universes and the scheme morphism universe. Thus the
ordinary sheafification and comma (co)limits are available without any caller
assumption or a choice from an admitted existence statement. -/
local instance sourceFiniteLimits : HasFiniteLimits X.carrier := hasFiniteLimits X
local instance inclusionFiniteLimits : PreservesFiniteLimits I.functor :=
  preservesFiniteLimits I
local instance inclusionFlat : RepresentablyFlat I.functor :=
  flat_of_preservesFiniteLimits I.functor
local instance inclusionFull : I.functor.Full := I.fullyFaithful.full
local instance inclusionFaithful : I.functor.Faithful := I.fullyFaithful.faithful
local instance inclusionContinuous :
    I.functor.IsContinuous X.toChosenBigSite.toGrothendieck
      Y.toChosenBigSite.toGrothendieck := I.isContinuous
local instance inclusionCocontinuous :
    I.functor.IsCocontinuous X.toChosenBigSite.toGrothendieck
      Y.toChosenBigSite.toGrothendieck := I.isCocontinuous
theorem sourceSheafify :
    HasSheafify X.toChosenBigSite.toGrothendieck (Type (max u v w)) := by infer_instance
theorem targetSheafify :
    HasSheafify Y.toChosenBigSite.toGrothendieck (Type (max u v w)) := by infer_instance
local instance leftKan (F : X.carrierᵒᵖ ⥤ Type (max u v w)) :
    I.functor.op.HasLeftKanExtension F := by infer_instance
local instance pointwiseLeftKan (F : X.carrierᵒᵖ ⥤ Type (max u v w)) :
    I.functor.op.HasPointwiseLeftKanExtension F := by infer_instance
local instance pointwiseRightKan (F : X.carrierᵒᵖ ⥤ Type (max u v w)) :
    I.functor.op.HasPointwiseRightKanExtension F := by infer_instance

/-- Left exactness of the inverse image supplied by an actual big-site
inclusion. Flatness comes from the geometric finite-limit calculation. -/
theorem inverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (I.functor.sheafPullback (Type (max u v w))
      X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck) := by
  infer_instance

local instance inverseImageFiniteLimits :
    PreservesFiniteLimits (I.functor.sheafPullback (Type (max u v w))
      X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck) :=
  inverseImage_preservesFiniteLimits I

/-- The morphism from the larger big topos to the smaller one; its inverse
image is the sheafification of left Kan extension. -/
noncomputable def continuousMorphism :
    LeftExactAdjunction
      (Sheaf Y.toChosenBigSite.toGrothendieck (Type (max u v w)))
      (Sheaf X.toChosenBigSite.toGrothendieck (Type (max u v w))) :=
  I.functor.morphismOfTopoiInOfContinuous
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck

/-- The morphism from the smaller big topos to the larger one. Its inverse
image is canonically restriction, by continuous/cocontinuous compatibility. -/
noncomputable def cocontinuousMorphism :
    LeftExactAdjunction
      (Sheaf X.toChosenBigSite.toGrothendieck (Type (max u v w)))
      (Sheaf Y.toChosenBigSite.toGrothendieck (Type (max u v w))) :=
  I.functor.morphismOfTopoiInOfCocontinuous
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck

/-- The continuous inverse image is precisely left Kan extension of the
underlying presheaf followed by sheafification, up to the canonical adjunction
comparison. -/
noncomputable def inverseImageIsoSheafifiedLan :
    (continuousMorphism I).inverseImage ≅
      sheafToPresheaf X.toChosenBigSite.toGrothendieck (Type (max u v w)) ⋙
        I.functor.op.lan ⋙
          presheafToSheaf Y.toChosenBigSite.toGrothendieck (Type (max u v w)) :=
  Functor.sheafPullbackConstruction.sheafPullbackIso I.functor (Type (max u v w))
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck

/-- The cocontinuous inverse image is the continuous direct image, namely
restriction of sheaves along the actual inclusion functor. -/
noncomputable def inverseImageIsoRestriction :
    (cocontinuousMorphism I).inverseImage ≅ (continuousMorphism I).pushforward :=
  Functor.CocontinuousPullback.comparisonIso I.functor
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck

/-- Stacks, Tag 022K: the geometric big-site retraction, with no categorical
or size supplies left as caller hypotheses. This applies in particular to
Zariski, étale, smooth, syntomic, and fppf big sites. -/
noncomputable def compInverseImageIso :
    (MorphismOfTopoiIn.comp (continuousMorphism I) (cocontinuousMorphism I)).inverseImage ≅
      𝟭 (Sheaf X.toChosenBigSite.toGrothendieck (Type (max u v w))) :=
  @Functor.Retraction.compInverseImageIso _ _ _ _
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck I.functor
    inferInstance inferInstance inferInstance inferInstance
    (inferInstance : HasWeakSheafify Y.toChosenBigSite.toGrothendieck (Type (max u v w)))
    inferInstance inferInstance inferInstance inferInstance inferInstance

variable (S : X.carrier)

local instance overContinuous :
    (Over.post (X := S) I.functor).IsContinuous
      (X.toChosenBigSite.toGrothendieck.over S)
      (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S)) := by
  letI : (Over.post (X := S) I.functor).PreservesOneHypercovers.{max u v}
      (X.toChosenBigSite.toGrothendieck.over S)
      (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S)) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (I.coverPreserving.overPost S)
  infer_instance
theorem overSourceSheafify :
    HasSheafify (X.toChosenBigSite.toGrothendieck.over S) (Type (max u v w)) := by
  infer_instance
theorem overTargetSheafify :
    HasSheafify (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S))
      (Type (max u v w)) := by infer_instance
local instance overLeftKan (F : (Over S)ᵒᵖ ⥤ Type (max u v w)) :
    (Over.post (X := S) I.functor).op.HasLeftKanExtension F := by infer_instance
local instance overPointwiseLeftKan (F : (Over S)ᵒᵖ ⥤ Type (max u v w)) :
    (Over.post (X := S) I.functor).op.HasPointwiseLeftKanExtension F := by infer_instance
local instance overPointwiseRightKan (F : (Over S)ᵒᵖ ⥤ Type (max u v w)) :
    (Over.post (X := S) I.functor).op.HasPointwiseRightKanExtension F := by infer_instance
local instance overFlat : RepresentablyFlat (Over.post (X := S) I.functor) :=
  flat_of_preservesFiniteLimits _
local instance overInverseImageFiniteLimits :
    PreservesFiniteLimits ((Over.post (X := S) I.functor).sheafPullback (Type (max u v w))
      (X.toChosenBigSite.toGrothendieck.over S)
      (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S))) := by infer_instance

/-- The continuous morphism for the actual inclusion of sites over `S`. -/
noncomputable def overContinuousMorphism :
    LeftExactAdjunction
      (Sheaf (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S)) (Type (max u v w)))
      (Sheaf (X.toChosenBigSite.toGrothendieck.over S) (Type (max u v w))) :=
  (Over.post (X := S) I.functor).morphismOfTopoiInOfContinuous _ _

/-- The cocontinuous morphism for the actual inclusion of sites over `S`. -/
noncomputable def overCocontinuousMorphism :
    LeftExactAdjunction
      (Sheaf (X.toChosenBigSite.toGrothendieck.over S) (Type (max u v w)))
      (Sheaf (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S)) (Type (max u v w))) :=
  (Over.post (X := S) I.functor).morphismOfTopoiInOfCocontinuous _ _

/-- The over-site assertion of Tag 022K, specialized to the actual
postcomposition functor of the scheme-site inclusion. -/
noncomputable def overCompInverseImageIso :
    (MorphismOfTopoiIn.comp (overContinuousMorphism I S)
      (overCocontinuousMorphism I S)).inverseImage ≅
        𝟭 (Sheaf (X.toChosenBigSite.toGrothendieck.over S) (Type (max u v w))) :=
  @Functor.Retraction.overCompInverseImageIso _ _ _ _
    X.toChosenBigSite.toGrothendieck Y.toChosenBigSite.toGrothendieck I.functor S
    inferInstance inferInstance inferInstance inferInstance
    (inferInstance : HasWeakSheafify
      (Y.toChosenBigSite.toGrothendieck.over (I.functor.obj S)) (Type (max u v w)))
    inferInstance inferInstance inferInstance inferInstance inferInstance

end Inclusion
end AlgebraicGeometry.SchAlphaBigSite
