module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A continuous functor with finite-limit-preserving sheaf pullback is an exact morphism of sites.
-/
instance IsExactMorphismOfSites.mk' (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [u.IsContinuous J K] [PreservesFiniteLimits (u.sheafPullback (Type w) J K)] :
    IsExactMorphismOfSites J K u where

/-- A site morphism is exact in another coefficient universe when the chosen
sheafification and left Kan extensions preserve finite limits. -/
instance IsExactMorphismOfSites.of_isMorphismOfSites
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
    [HasWeakSheafify K (Type w)] [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    [PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w)]
    [IsMorphismOfSites J K u] :
    IsExactMorphismOfSites J K u := by
  letI : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback u (Type w) J K) := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    haveI : PreservesFiniteLimits (u.op.lan ⋙ presheafToSheaf K (Type w)) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback := preservesFiniteLimits_of_natIso
            (Functor.sheafPullbackConstruction.sheafPullbackIso u (Type w) J K).symm }

/-- The identity functor on a Grothendieck site is an exact morphism of sites. -/
instance IsExactMorphismOfSites.id (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, (𝟭 C).op.HasLeftKanExtension P] :
    IsExactMorphismOfSites J J (𝟭 C) := by
  have e : (𝟭 C).sheafPullback (Type w) J J ≅ 𝟭 (Sheaf J (Type w)) :=
    Adjunction.leftAdjointUniq ((𝟭 C).sheafAdjunctionContinuous _ J J) Adjunction.id
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback := preservesFiniteLimits_of_natIso e.symm }

/-- A functor of Grothendieck sites is exact precisely when it is continuous and its sheaf pullback
preserves finite limits. -/
theorem isExactMorphismOfSites_iff (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P] [u.IsContinuous J K] :
    IsExactMorphismOfSites J K u ↔
      u.IsContinuous J K ∧ PreservesFiniteLimits (u.sheafPullback (Type w) J K) := by
  constructor
  · intro h
    exact ⟨h.toIsContinuous, h.preservesFiniteLimits_sheafPullback⟩
  · rintro ⟨h, hlim⟩
    exact { toIsContinuous := h, preservesFiniteLimits_sheafPullback := hlim }

/-- The sheaf inverse image of an exact morphism of sites is an exact functor. -/
theorem IsExactMorphismOfSites.sheafPullback_exact
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    [HasWeakSheafify K (Type w)] [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [IsExactMorphismOfSites J K u] :
    exactFunctor (Sheaf J (Type w)) (Sheaf K (Type w))
      (u.sheafPullback (Type w) J K) := by
  letI := IsExactMorphismOfSites.preservesFiniteLimits_sheafPullback
    (self := (inferInstance : IsExactMorphismOfSites J K u))
  letI : PreservesColimitsOfSize.{0, 0} (u.sheafPullback (Type w) J K) :=
    (u.sheafAdjunctionContinuous (Type w) J K).leftAdjoint_preservesColimits
  rw [exactFunctor_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- The composite of exact morphisms of sites is exact, with the middle topology supplied
explicitly. -/
theorem IsExactMorphismOfSites.comp {E : Type u₃} [Category.{v₃} E]
    {J : GrothendieckTopology C} (K : GrothendieckTopology D) {L : GrothendieckTopology E}
    (u : C ⥤ D) (v : D ⥤ E) [HasWeakSheafify K (Type w)] [HasWeakSheafify L (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [∀ Q : Dᵒᵖ ⥤ Type w, v.op.HasLeftKanExtension Q]
    [∀ P : Cᵒᵖ ⥤ Type w, (u ⋙ v).op.HasLeftKanExtension P]
    [IsExactMorphismOfSites J K u] [IsExactMorphismOfSites K L v] :
    IsExactMorphismOfSites J L (u ⋙ v) := by
  letI := Functor.isContinuous_comp u v J K L
  letI := IsExactMorphismOfSites.preservesFiniteLimits_sheafPullback
    (self := (inferInstance : IsExactMorphismOfSites J K u))
  letI := IsExactMorphismOfSites.preservesFiniteLimits_sheafPullback
    (self := (inferInstance : IsExactMorphismOfSites K L v))
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback :=
            u.sheafPullback_comp_preservesFiniteLimits J K L v (Type w) }

end CategoryTheory
