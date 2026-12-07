module

public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Pullback.UniverseExactness
import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of sites

A morphism of sites `(D, K) → (C, J)` is presented by a continuous functor
`u : C ⥤ D` whose left adjoint on sheaves of sets is exact (Stacks, tag 00X1).
The inverse image goes from `Sh(J)` to `Sh(K)`; continuous pushforward goes
from `Sh(K)` to `Sh(J)`.

`IsMorphismOfSites` uses the existing `IsExactMorphismOfSites` condition at
the maximum of the site universes, where sheafification and left Kan extension
exist. Representable flatness is a sufficient criterion, not part of the definition.
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A continuous functor whose sheaf pullback preserves finite limits is an exact morphism of
sites.
-/
class IsExactMorphismOfSites (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P] : Prop
    extends u.IsContinuous J K where
  /-- The sheaf pullback preserves finite limits. -/
  [preservesFiniteLimits_sheafPullback :
    PreservesFiniteLimits (u.sheafPullback (Type w) J K)]

/-- A morphism of sites in the sense of Stacks, tag 00X1. The coefficient
universe contains both sites, so the canonical sheaf pullback exists without
additional size assumptions. A left adjoint already preserves finite colimits;
its exactness is therefore expressed by preservation of finite limits. -/
@[stacks 00X1]
abbrev IsMorphismOfSites
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D) : Prop :=
  @IsExactMorphismOfSites C _ D _ J K u
    (inferInstance : HasWeakSheafify K (Type (max u₁ u₂ v₁ v₂))) inferInstance

/-- The continuity projection of a morphism of sites. -/
instance IsMorphismOfSites.toIsContinuous
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    [h : IsMorphismOfSites J K u] : u.IsContinuous J K := IsExactMorphismOfSites.toIsContinuous (self := h)

/-- The defining left exactness of a site morphism, at the canonical site universe. -/
instance IsMorphismOfSites.preservesFiniteLimits_sheafPullback
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    [h : IsMorphismOfSites J K u] :
    PreservesFiniteLimits (u.sheafPullback (Type (max u₁ u₂ v₁ v₂)) J K) :=
  IsExactMorphismOfSites.preservesFiniteLimits_sheafPullback (self := h)

/-- The defining continuity and exactness conditions, using the canonical
sheaf pullback at the site universe. -/
@[simp, stacks 00X1]
theorem isMorphismOfSites_iff
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
    [u.IsContinuous J K] :
    IsMorphismOfSites J K u ↔ u.IsContinuous J K ∧
      PreservesFiniteLimits (u.sheafPullback (Type (max u₁ u₂ v₁ v₂)) J K) := by
  constructor
  · intro h
    exact ⟨h.toIsContinuous, h.preservesFiniteLimits_sheafPullback⟩
  · rintro ⟨h, hlim⟩
    exact { toIsContinuous := h, preservesFiniteLimits_sheafPullback := hlim }

/-- A morphism of sites preserves covering sieves. -/
theorem IsMorphismOfSites.coverPreserving
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    [IsMorphismOfSites J K u] :
    CoverPreserving J K u :=
  CoverPreserving.of_isContinuous u J K

/-- Cover preservation and representable flatness suffice for a morphism of sites. -/
theorem IsMorphismOfSites.of_coverPreserving
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
    [RepresentablyFlat u] (h : CoverPreserving J K u) :
    IsMorphismOfSites J K u := by
  letI : u.IsContinuous J K :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ u) h
  exact
    { toIsContinuous := inferInstance
      preservesFiniteLimits_sheafPullback :=
        Functor.sheafPullbackConstruction.preservesFiniteLimits u
          (Type (max u₁ u₂ v₁ v₂)) J K }

/-- For representably flat functors, the site-morphism condition is equivalent
to preservation of covering sieves. Flatness is an additional hypothesis. -/
theorem IsMorphismOfSites.iff_coverPreserving
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [RepresentablyFlat u] :
    IsMorphismOfSites J K u ↔ CoverPreserving J K u ∧ RepresentablyFlat u := by
  constructor
  · intro h
    letI := h
    exact ⟨IsMorphismOfSites.coverPreserving, inferInstance⟩
  · rintro ⟨h, _⟩
    exact IsMorphismOfSites.of_coverPreserving J K u h

/-- A continuous representably flat functor is a morphism of sites. -/
instance IsMorphismOfSites.mk'
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u] :
    IsMorphismOfSites J K u :=
  IsMorphismOfSites.of_coverPreserving J K u
    (CoverPreserving.of_isContinuous u J K)

/-- The identity functor is a morphism of sites. -/
instance IsMorphismOfSites.id (J : GrothendieckTopology C) :
    IsMorphismOfSites J J (𝟭 C) := by
  have e : (𝟭 C).sheafPullback (Type (max u₁ v₁)) J J ≅
      𝟭 (Sheaf J (Type (max u₁ v₁))) :=
    Adjunction.leftAdjointUniq ((𝟭 C).sheafAdjunctionContinuous _ J J) Adjunction.id
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback := preservesFiniteLimits_of_natIso e.symm }

namespace Functor

/-! The following comparison uses only the actual continuous pushforward
adjunctions.  It works in any common coefficient category. -/

noncomputable def sheafPullbackCompIso
    {E : Type u₃} [Category.{v₃} E]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    (u : C ⥤ D) (v : D ⥤ E) (A : Type*) [Category* A]
    [u.IsContinuous J K] [v.IsContinuous K L]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A K L).IsRightAdjoint] :
    letI := Functor.isContinuous_comp u v J K L
    letI := Functor.isRightAdjoint_of_iso (u.sheafPushforwardContinuousComp v A J K L)
    (u ⋙ v).sheafPullback A J L ≅ u.sheafPullback A J K ⋙ v.sheafPullback A K L := by
  letI := Functor.isContinuous_comp u v J K L
  letI := Functor.isRightAdjoint_of_iso (u.sheafPushforwardContinuousComp v A J K L)
  exact Adjunction.leftAdjointUniq
    ((u ⋙ v).sheafAdjunctionContinuous A J L)
    (((u.sheafAdjunctionContinuous A J K).comp
      (v.sheafAdjunctionContinuous A K L)).ofNatIsoRight
        (u.sheafPushforwardContinuousComp v A J K L))

theorem sheafPullback_comp_preservesFiniteLimits
    {E : Type u₃} [Category.{v₃} E]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    (u : C ⥤ D) (v : D ⥤ E) (A : Type*) [Category* A]
    [u.IsContinuous J K] [v.IsContinuous K L]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback A J K)]
    [PreservesFiniteLimits (v.sheafPullback A K L)] :
    letI := Functor.isContinuous_comp u v J K L
    letI := Functor.isRightAdjoint_of_iso (u.sheafPushforwardContinuousComp v A J K L)
    PreservesFiniteLimits ((u ⋙ v).sheafPullback A J L) := by
  letI := Functor.isContinuous_comp u v J K L
  letI := Functor.isRightAdjoint_of_iso (u.sheafPushforwardContinuousComp v A J K L)
  letI := comp_preservesFiniteLimits (u.sheafPullback A J K) (v.sheafPullback A K L)
  exact preservesFiniteLimits_of_natIso (u.sheafPullbackCompIso J K L v A).symm

end Functor

/-- Composition of morphisms of sites, with the intermediate topology explicit. -/
theorem IsMorphismOfSites.comp {E : Type u₃} [Category.{v₃} E]
    {J : GrothendieckTopology C} (K : GrothendieckTopology D) {L : GrothendieckTopology E}
    (u : C ⥤ D) (v : D ⥤ E) [IsMorphismOfSites J K u] [IsMorphismOfSites K L v] :
    IsMorphismOfSites J L (u ⋙ v) := by
  letI := Functor.isContinuous_comp u v J K L
  letI : PreservesFiniteLimits
      (u.sheafPullback (Type (max u₁ u₂ u₃ v₁ v₂ v₃)) J K) :=
    Functor.sheafPullback_preservesFiniteLimits_ulift.{max u₁ u₂ v₁ v₂, max u₃ v₃}
      u J K
  letI : PreservesFiniteLimits
      (v.sheafPullback (Type (max u₁ u₂ u₃ v₁ v₂ v₃)) K L) :=
    Functor.sheafPullback_preservesFiniteLimits_ulift.{max u₂ u₃ v₂ v₃, max u₁ v₁}
      v K L
  letI : PreservesFiniteLimits
      ((u ⋙ v).sheafPullback (Type (max u₁ u₂ u₃ v₁ v₂ v₃)) J L) :=
    Functor.sheafPullback_comp_preservesFiniteLimits J K L u v
      (Type (max u₁ u₂ u₃ v₁ v₂ v₃))
  exact
    { toIsContinuous := inferInstance
      preservesFiniteLimits_sheafPullback :=
        Functor.sheafPullback_preservesFiniteLimits_of_ulift.{max u₁ u₃ v₁ v₃, max u₂ v₂}
          (u ⋙ v) J L }

/-- The canonical morphism of topoi associated to a morphism of sites. -/
noncomputable def IsMorphismOfSites.toMorphismOfTopoiIn
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (u : C ⥤ D) [IsMorphismOfSites J K u]
    [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [PreservesFiniteLimits (u.sheafPullback (Type w) J K)] :
    MorphismOfTopoiIn J K :=
  u.morphismOfTopoiInOfContinuous J K


end CategoryTheory
