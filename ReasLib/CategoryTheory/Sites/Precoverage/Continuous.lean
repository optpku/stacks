module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Continuity for precoverage-presented sites

The bundled condition here is the source-facing version of continuity for sites given by
precoverages.  It records preservation of covers and of the pullbacks that occur in them.
-/

@[expose] public section

open CategoryTheory Limits

universe uC uD vC vD w

namespace CategoryTheory.Functor.Precoverage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A functor between precoverage-presented sites preserves covering families and their induced
pullbacks. -/
@[stacks 00WV "continuous functor of precoverages"]
class IsContinuous
    (u : C ⥤ D) (J : _root_.CategoryTheory.Precoverage C)
    (K : _root_.CategoryTheory.Precoverage D) : Prop where
  /-- Covering families are preserved by the precoverage comap. -/
  toLeComap : J ≤ K.comap u
  /-- Pullbacks along members of a covering family are preserved. -/
  preservesPullback
    {V : C} {R : Presieve V} (hR : R ∈ J V) {Y : C} {i : Y ⟶ V} (hi : R i)
    {T : C} (f : T ⟶ V) [HasPullback f i] :
    PreservesLimit (cospan f i) u

namespace IsContinuous

variable {J : _root_.CategoryTheory.Precoverage C}
variable {K : _root_.CategoryTheory.Precoverage D} {u : C ⥤ D}

/-- A functor continuous for Grothendieck topologies and preserving pullbacks determines the
corresponding selected-precoverage continuity datum.  This is deliberately not an instance, so
it cannot form a search loop with passage from precoverages to generated topologies. -/
@[stacks 00WV "Grothendieck-to-precoverage continuity bridge"]
theorem ofGrothendieck
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [PreservesLimitsOfShape WalkingCospan u] :
    IsContinuous u J.toPrecoverage K.toPrecoverage where
  toLeComap X R hR := by
    change Sieve.generate (R.map u) ∈ K _
    rw [Sieve.generate_map_eq_functorPushforward]
    exact (CoverPreserving.of_isContinuous u J K).cover_preserve hR
  preservesPullback _ _ _ := inferInstance

/-- Under the ambient pullback hypothesis, source-facing continuity supplies Mathlib's
`Precoverage.PullbacksPreservedBy` owner. -/
theorem pullbacksPreservedBy [J.HasPullbacks] (h : IsContinuous u J K) :
    J.PullbacksPreservedBy u where
  preservesPairwisePullbacks_of_mem {X} {R} hR := {
    preservesLimit := fun {_ _ f g} hf hg => by
      letI := J.hasPairwisePullbacks_of_mem hR
      letI := Presieve.HasPairwisePullbacks.has_pullbacks hf hg
      exact h.preservesPullback hR hg f }

/-- A continuous functor of precoverage-presented sites preserves covers after passage to the
associated Grothendieck topologies. -/
theorem coverPreserving
    [J.HasIsos] [J.IsStableUnderBaseChange] [J.IsStableUnderComposition] [J.HasPullbacks]
    (h : IsContinuous u J K) :
    CoverPreserving J.toGrothendieck K.toGrothendieck u := by
  constructor
  intro X U hU
  obtain ⟨R, hR, hle⟩ :=
    _root_.CategoryTheory.Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hU
  apply K.toGrothendieck.superset_covering
    (Sieve.functorPushforward_monotone u X (Sieve.generate_le_iff R U |>.mpr hle))
  rw [← Sieve.generate_map_eq_functorPushforward]
  exact _root_.CategoryTheory.Precoverage.generate_mem_toGrothendieck (h.toLeComap X hR)

/-- The induced functor is continuous for the Grothendieck topologies associated to sufficiently
stable precoverages. -/
instance toGrothendieck
    [J.IsStableUnderBaseChange] [J.HasPullbacks]
    [K.IsStableUnderBaseChange] [K.HasPullbacks]
    [IsContinuous u J K] :
    u.IsContinuous J.toGrothendieck K.toGrothendieck := by
  letI := (inferInstance : IsContinuous u J K).pullbacksPreservedBy
  exact u.isContinuous_toGrothendieck_of_pullbacksPreservedBy J K
    (inferInstance : IsContinuous u J K).toLeComap

/-- The identity functor is continuous for every precoverage. -/
instance id (J : _root_.CategoryTheory.Precoverage C) :
    IsContinuous (𝟭 C) J J where
  toLeComap := by simp
  preservesPullback _ _ _ := inferInstance

/-- Transport continuity along a specified natural isomorphism. Selected covers need
not be closed under isomorphisms, so their preservation is supplied explicitly. -/
theorem ofNatIso {v : C ⥤ D} (e : u ≅ v) (h : IsContinuous u J K)
    (hcovers : J ≤ K.comap v) : IsContinuous v J K where
  toLeComap := hcovers
  preservesPullback {V} {R} hR {Y} {i} hi {T} f := by
    intro hp
    letI : HasPullback f i := hp
    letI := h.preservesPullback hR hi f
    exact preservesLimit_of_natIso (cospan f i) e

/-- An explicit equivalence preserves all the pullbacks in selected covers.
Only preservation of the selected covers needs checking. -/
theorem ofEquivalence (e : C ≌ D) (hcovers : J ≤ K.comap e.functor) :
    IsContinuous e.functor J K where
  toLeComap := hcovers
  preservesPullback _ _ _ := inferInstance

end IsContinuous

/-! ## Continuity from selected covers and local source exchanges -/

open Opposite Presieve Presieve.FamilyOfElements

/-- The sieve on a target overlap consisting of arrows which factor through the
image of a source exchange cone.  The cone includes both projections and their
commutativity over the common source target; no pullback object is required. -/
def sourceExchangeSieve (u : C ⥤ D) {Z Y₁ Y₂ : C}
    (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z) {X : D}
    (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂) : Sieve X where
  arrows := fun {W} q => ∃ (V : C) (p₁ : V ⟶ Y₁) (p₂ : V ⟶ Y₂)
    (a : W ⟶ u.obj V), p₁ ≫ g₁ = p₂ ≫ g₂ ∧
      a ≫ u.map p₁ = q ≫ f₁ ∧ a ≫ u.map p₂ = q ≫ f₂
  downward_closed := by
    rintro W W' q ⟨V, p₁, p₂, a, hp, h₁, h₂⟩ t
    exact ⟨V, p₁, p₂, t ≫ a, hp, by simp [Category.assoc, h₁],
      by simp [Category.assoc, h₂]⟩

/-- Compatibility on one selected cover can be tested on local images of source
exchange cones, using only separatedness of the target presheaf. -/
theorem compatible_of_sourceExchangeSieve
    (u : C ⥤ D) {K : GrothendieckTopology D}
    (F : Dᵒᵖ ⥤ Type w) (hF : Presieve.IsSeparated K F)
    {Z : C} {R : Presieve Z} (x : FamilyOfElements (u.op ⋙ F) R)
    (hx : x.Compatible)
    (hOverlap : ∀ {Y₁ Y₂ : C} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), R g₁ → R g₂ →
      ∀ {X : D} (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂),
        f₁ ≫ u.map g₁ = f₂ ≫ u.map g₂ →
        sourceExchangeSieve u g₁ g₂ f₁ f₂ ∈ K X)
    {Y₁ Y₂ : C} {X : D} (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂)
    {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z} (hg₁ : R g₁) (hg₂ : R g₂)
    (he : f₁ ≫ u.map g₁ = f₂ ≫ u.map g₂) :
    F.map f₁.op (x g₁ hg₁) = F.map f₂.op (x g₂ hg₂) := by
  apply (hF _ (hOverlap g₁ g₂ hg₁ hg₂ f₁ f₂ he)).ext
  rintro W q ⟨V, p₁, p₂, a, hp, h₁, h₂⟩
  have h : F.map (u.map p₁).op (x g₁ hg₁) =
      F.map (u.map p₂).op (x g₂ hg₂) := hx p₁ p₂ hg₁ hg₂ hp
  have h' := congrArg (fun s => F.map a.op s) h
  simpa only [← Functor.map_comp_apply, ← op_comp, h₁, h₂] using h'

/-- A target sheaf satisfies descent on a selected source cover if its image
covers and its target overlaps are locally images of source exchange cones. -/
theorem isSheafFor_of_sourceExchangeSieve
    (u : C ⥤ D) {K : GrothendieckTopology D}
    (F : Dᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf K F)
    {Z : C} (R : Presieve Z)
    (hCover : Sieve.generate (R.map u) ∈ K (u.obj Z))
    (hOverlap : ∀ {Y₁ Y₂ : C} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), R g₁ → R g₂ →
      ∀ {X : D} (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂),
        f₁ ≫ u.map g₁ = f₂ ≫ u.map g₂ →
        sourceExchangeSieve u g₁ g₂ f₁ f₂ ∈ K X) :
    Presieve.IsSheafFor (u.op ⋙ F) R := by
  intro x hx
  have hc : ∀ {Y₁ Y₂ : C} {X : D}
      (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂)
      {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z} (hg₁ : R g₁) (hg₂ : R g₂),
      f₁ ≫ u.map g₁ = f₂ ≫ u.map g₂ →
      F.map f₁.op (x g₁ hg₁) = F.map f₂.op (x g₂ hg₂) :=
    by
      intro Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ he
      exact compatible_of_sourceExchangeSieve u F hF.isSeparated x hx hOverlap f₁ f₂ hg₁ hg₂ he
  have hy : (x.functorPushforward u).Compatible := by
    rintro Z₁ Z₂ W k₁ k₂ f₁ f₂ H₁ H₂ he
    unfold FamilyOfElements.functorPushforward
    rcases getFunctorPushforwardStructure H₁ with ⟨Y₁, g₁, a₁, hg₁, rfl⟩
    rcases getFunctorPushforwardStructure H₂ with ⟨Y₂, g₂, a₂, hg₂, rfl⟩
    simpa using hc (k₁ ≫ a₁) (k₂ ≫ a₂) hg₁ hg₂ (by simpa using he)
  have H : Presieve.IsSheafFor F (R.functorPushforward u) := by
    rw [← Sieve.arrows_generate_map_eq_functorPushforward]
    exact hF _ hCover
  have hmap {Y : C} {g : Y ⟶ Z} (hg : R g) :
      x.functorPushforward u (u.map g) (image_mem_functorPushforward u R hg) = x g hg := by
    unfold FamilyOfElements.functorPushforward
    rcases getFunctorPushforwardStructure (image_mem_functorPushforward u R hg) with
      ⟨Y', g', a, hg', eq⟩
    simpa using hc a (𝟙 _) hg' hg (by simpa using eq.symm)
  apply existsUnique_of_exists_of_unique
  · refine ⟨H.amalgamate _ hy, ?_⟩
    intro Y g hg
    exact (H.isAmalgamation hy (u.map g)
      (image_mem_functorPushforward u R hg)).trans (hmap hg)
  · intro t₁ t₂ ht₁ ht₂
    apply H.isSeparatedFor.ext
    rintro Y _ ⟨V, g, a, hg, rfl⟩
    have ht : F.map (u.map g).op t₁ = F.map (u.map g).op t₂ :=
      (ht₁ g hg).trans (ht₂ g hg).symm
    simpa only [op_comp, Functor.map_comp, types_comp_apply] using
      congrArg (fun s => F.map a.op s) ht

/-- Continuity can be checked on selected covering presieves.  Every covering
sieve must contain a selected cover, and selected covers must admit selected
local refinements after arbitrary base change.  Only overlaps of arrows in
these covers are tested.  Neither source pullbacks nor preservation of arbitrary
hypercovers are assumed.

The topology `J` can in particular be the topology generated by a precoverage.
`hBasis` is the covering-refinement property for that generated topology. -/
theorem isContinuous_of_selectedCoverBasis
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (B : _root_.CategoryTheory.Precoverage C)
    (hBasis : ∀ {Z : C} (S : Sieve Z), S ∈ J Z →
      ∃ R : Presieve Z, R ∈ B Z ∧ R ≤ S.arrows)
    (hLocal : ∀ {Z Y : C} (R : Presieve Z), R ∈ B Z → ∀ f : Y ⟶ Z,
      ∃ T : Presieve Y, T ∈ B Y ∧ T.FactorsThruAlong R f)
    (hCover : ∀ {Z : C} (R : Presieve Z), R ∈ B Z →
      Sieve.generate (R.map u) ∈ K (u.obj Z))
    (hOverlap : ∀ {Z : C} (R : Presieve Z), R ∈ B Z →
      ∀ {Y₁ Y₂ : C} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), R g₁ → R g₂ →
      ∀ {X : D} (f₁ : X ⟶ u.obj Y₁) (f₂ : X ⟶ u.obj Y₂),
        f₁ ≫ u.map g₁ = f₂ ≫ u.map g₂ →
        sourceExchangeSieve u g₁ g₂ f₁ f₂ ∈ K X) :
    Functor.IsContinuous u J K where
  op_comp_isSheaf_of_types F := by
    have hF := (isSheaf_iff_isSheaf_of_type K F.obj).1 F.property
    have hB : ∀ {Z : C} (R : Presieve Z), R ∈ B Z →
        Presieve.IsSheafFor (u.op ⋙ F.obj) R := fun R hR =>
      isSheafFor_of_sourceExchangeSieve u F.obj hF R (hCover R hR) (hOverlap R hR)
    intro Z S hS
    obtain ⟨R, hR, hRS⟩ := hBasis S hS
    apply Presieve.isSheafFor_of_factorsThru (S := R) (u.op ⋙ F.obj)
      (Presieve.factorsThru_of_le _ _ hRS) (hB R hR)
    intro Y f _
    obtain ⟨T, hT, hTR⟩ := hLocal R hR f
    exact ⟨T, (hB T hT).isSeparatedFor, hTR⟩

end CategoryTheory.Functor.Precoverage
