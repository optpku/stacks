module

public import ReasLib.CategoryTheory.Sites.TypeSheafification.ULift
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import ReasLib.CategoryTheory.Sites.TypeSheafification.SmallPresentation

/-!
# Coefficient universe change for inverse images

The canonical coefficient comparison in `Pullback.SheafCompose` requires
preservation of sheafification. This leaf proves that certificate and transports
left exactness in both directions along coefficient universe lifts. For arbitrary
large-valued finite diagrams, ascent uses compatible small presentations and
commutation of filtered colimits with finite limits on both sites.
-/

@[expose] public section

universe u v w w'

namespace CategoryTheory.GrothendieckTopology

/-- Lifting coefficients preserves sheafification when the original universe
contains the site. The concrete double-plus comparison supplies the
certificate independently of any chosen weak sheafification. -/
theorem ulift_preservesSheafification_of_site_univLE
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [UnivLE.{max u v, w}]
    [HasWeakSheafify J (Type w)]
    [HasWeakSheafify J (Type (max w w'))] :
    J.PreservesSheafification
      (uliftFunctor.{w', w} : Type w ⥤ Type (max w w')) := by
  letI : UnivLE.{max u v, max w w'} := UnivLE.trans.{max u v, w, max w w'}
  letI : ∀ M : Limits.MulticospanShape.{max u v, max u v},
      Limits.HasLimitsOfShape (Limits.WalkingMulticospan M) (Type w) :=
    fun M => inferInstance
  letI : ∀ M : Limits.MulticospanShape.{max u v, max u v},
      Limits.HasLimitsOfShape (Limits.WalkingMulticospan M) (Type (max w w')) :=
    fun M => inferInstance
  letI : ∀ X : C, Limits.HasColimitsOfShape (J.Cover X)ᵒᵖ (Type w) :=
    fun X => inferInstance
  letI : ∀ X : C, Limits.HasColimitsOfShape (J.Cover X)ᵒᵖ (Type (max w w')) :=
    fun X => inferInstance
  apply (J.preservesSheafification_iff_of_adjunctions_of_hasSheafCompose
    uliftFunctor.{w', w} (plusPlusAdjunction J (Type w))
      (plusPlusAdjunction J (Type (max w w')))).2
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.GrothendieckTopology


universe u₁ u₂ v₁ v₂

namespace CategoryTheory

open Limits Functor

/-- Postcomposition of sheaves with the canonical universe lift preserves
finite limits, since limits of sheaves are computed in presheaves. -/
theorem sheafCompose_ulift_preservesFiniteLimits
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    PreservesFiniteLimits (sheafCompose J uliftFunctor.{w', w}) := by
  letI : PreservesFiniteLimits
      (sheafCompose J uliftFunctor.{w', w} ⋙ sheafToPresheaf J _) := by
    change PreservesFiniteLimits (sheafToPresheaf J (Type w) ⋙
      (whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{w', w})
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)

/-- Universe lifting reflects finite limits of sheaves, by full faithfulness. -/
theorem sheafCompose_ulift_reflectsFiniteLimits
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    ReflectsFiniteLimits (sheafCompose J uliftFunctor.{w', w}) := by
  infer_instance

namespace Functor

/-- The site-size bound supplies the pointwise colimits defining a left
Kan extension, in the original coefficient universe. -/
theorem hasLeftKanExtension_type_of_site_univLE
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (u : C ⥤ D) [UnivLE.{max u₁ u₂ v₁ v₂, w}]
    (P : Cᵒᵖ ⥤ Type w) : u.op.HasLeftKanExtension P := by
  letI : UnivLE.{max u₁ v₂, w} :=
    UnivLE.trans.{max u₁ v₂, max u₁ u₂ v₁ v₂, w}
  letI : u.op.HasPointwiseLeftKanExtension P := fun Y => by infer_instance
  infer_instance

/-- The site-size bound supplies the pointwise Kan extensions used in the
coefficient comparison; `ULift` preserves their defining colimits. -/
theorem ulift_preservesLeftKanExtensions_of_site_univLE
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (u : C ⥤ D) [UnivLE.{max u₁ u₂ v₁ v₂, w}] :
    (uliftFunctor.{w', w}).PreservesLeftKanExtensions u.op := by
  intro P
  letI : UnivLE.{max u₁ v₂, w} :=
    UnivLE.trans.{max u₁ v₂, max u₁ u₂ v₁ v₂, w}
  letI : u.op.HasPointwiseLeftKanExtension P := fun Y => by infer_instance
  infer_instance

/-- Left exactness descends from the lifted coefficient universe. This uses
the actual Kan-extension/sheafification comparison, and only lifts small-valued
sheaves; it makes no essential-surjectivity assertion about large-valued sheaves. -/
theorem sheafPullback_preservesFiniteLimits_of_ulift
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [UnivLE.{max u₁ u₂ v₁ v₂, w}]
    [HasWeakSheafify K (Type w)] [HasWeakSheafify K (Type (max w w'))]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ Type (max w w'), u.op.HasLeftKanExtension P]
    [PreservesFiniteLimits (u.sheafPullback (Type (max w w')) J K)] :
    PreservesFiniteLimits (u.sheafPullback (Type w) J K) := by
  letI : UnivLE.{max u₂ v₂, w} :=
    UnivLE.trans.{max u₂ v₂, max u₁ u₂ v₁ v₂, w}
  letI : K.PreservesSheafification uliftFunctor.{w', w} :=
    GrothendieckTopology.ulift_preservesSheafification_of_site_univLE.{u₂, v₂, w, w'} K
  letI : (uliftFunctor.{w', w}).PreservesLeftKanExtensions u.op :=
    ulift_preservesLeftKanExtensions_of_site_univLE.{w, w'} u
  letI : PreservesFiniteLimits (sheafCompose J uliftFunctor.{w', w}) :=
    sheafCompose_ulift_preservesFiniteLimits J
  letI : ReflectsFiniteLimits (sheafCompose K uliftFunctor.{w', w}) :=
    sheafCompose_ulift_reflectsFiniteLimits K
  letI := comp_preservesFiniteLimits (sheafCompose J uliftFunctor.{w', w})
    (u.sheafPullback (Type (max w w')) J K)
  letI := preservesFiniteLimits_of_natIso
    (sheafPullback.compSheafComposeIso u uliftFunctor.{w', w} J K).symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    (u.sheafPullback (Type w) J K) (sheafCompose K uliftFunctor.{w', w})


/-- Left exactness ascends to arbitrary large-valued sheaves. A finite diagram
is presented by compatible small stages; its filtered colimit commutes with
finite limits on both sites and is preserved by inverse image. -/
theorem sheafPullback_preservesFiniteLimits_ulift
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [UnivLE.{max u₁ u₂ v₁ v₂, w}]
    [HasWeakSheafify K (Type w)] [HasWeakSheafify K (Type (max w w'))]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ Type (max w w'), u.op.HasLeftKanExtension P]
    [PreservesFiniteLimits (u.sheafPullback (Type w) J K)] :
    PreservesFiniteLimits (u.sheafPullback (Type (max w w')) J K) := by
  letI : UnivLE.{max u₁ u₂ v₁ v₂, max w w'} :=
    UnivLE.trans.{max u₁ u₂ v₁ v₂, w, max w w'}
  letI : UnivLE.{max u₁ v₁, w} :=
    UnivLE.trans.{max u₁ v₁, max u₁ u₂ v₁ v₂, w}
  letI : UnivLE.{max u₂ v₂, w} :=
    UnivLE.trans.{max u₂ v₂, max u₁ u₂ v₁ v₂, w}
  letI : UnivLE.{max u₁ v₁, max w w'} :=
    UnivLE.trans.{max u₁ v₁, w, max w w'}
  letI : UnivLE.{max u₂ v₂, max w w'} :=
    UnivLE.trans.{max u₂ v₂, w, max w w'}
  letI : K.PreservesSheafification uliftFunctor.{w', w} :=
    GrothendieckTopology.ulift_preservesSheafification_of_site_univLE.{u₂, v₂, w, w'} K
  letI : (uliftFunctor.{w', w}).PreservesLeftKanExtensions u.op :=
    ulift_preservesLeftKanExtensions_of_site_univLE.{w, w'} u
  letI : PreservesFiniteLimits (sheafCompose J uliftFunctor.{w', w}) :=
    sheafCompose_ulift_preservesFiniteLimits J
  letI : PreservesFiniteLimits (sheafCompose K uliftFunctor.{w', w}) :=
    sheafCompose_ulift_preservesFiniteLimits K
  letI := comp_preservesFiniteLimits (u.sheafPullback (Type w) J K)
    (sheafCompose K uliftFunctor.{w', w})
  letI : PreservesFiniteLimits
      (sheafCompose J uliftFunctor.{w', w} ⋙ u.sheafPullback (Type (max w w')) J K) :=
    preservesFiniteLimits_of_natIso
      (sheafPullback.compSheafComposeIso u uliftFunctor.{w', w} J K)
  constructor
  intro I _ _
  refine ⟨fun {F} => ?_⟩
  let P := GrothendieckTopology.TypeSheafification.SmallPresentation.sheafDiagram.{w, u₁, v₁, w', 0} J F
  let T := GrothendieckTopology.TypeSheafification.SmallPresentation.DiagramIndex.{w, u₁, v₁, w', 0} J F
  letI : PreservesFiniteLimits
      (colim : (T ⥤ Sheaf J (Type (max w w'))) ⥤ _) :=
    GrothendieckTopology.TypeSheafification.SmallPresentation.sheafColimit_preservesFiniteLimits.{u₁, v₁, max w w'} J
  letI : PreservesFiniteLimits
      (colim : (T ⥤ Sheaf K (Type (max w w'))) ⥤ _) :=
    GrothendieckTopology.TypeSheafification.SmallPresentation.sheafColimit_preservesFiniteLimits.{u₂, v₂, max w w'} K
  letI : PreservesColimitsOfShape T (u.sheafPullback (Type (max w w')) J K) :=
    (u.sheafAdjunctionContinuous (Type (max w w')) J K).leftAdjoint_preservesColimits.preservesColimitsOfShape
  letI : ∀ s, PreservesLimit (P.obj s) (u.sheafPullback (Type (max w w')) J K) := by
    intro s
    let A := (GrothendieckTopology.TypeSheafification.SmallPresentation.presheafDiagram.{w, u₁, v₁, w', 0} J F).obj s ⋙ presheafToSheaf J (Type w)
    change PreservesLimit (A ⋙ sheafCompose J uliftFunctor.{w', w})
      (u.sheafPullback (Type (max w w')) J K)
    exact preservesLimit_of_preserves_limit_cone
      (isLimitOfPreserves (sheafCompose J uliftFunctor.{w', w}) (limit.isLimit A))
      (isLimitOfPreserves (sheafCompose J uliftFunctor.{w', w} ⋙
        u.sheafPullback (Type (max w w')) J K) (limit.isLimit A))
  exact GrothendieckTopology.TypeSheafification.SmallPresentation.preservesLimit_of_colimitPresentation
    (u.sheafPullback (Type (max w w')) J K) P
    (GrothendieckTopology.TypeSheafification.SmallPresentation.sheafPresentationCocone.{w, u₁, v₁, w', 0} J F)
    (GrothendieckTopology.TypeSheafification.SmallPresentation.sheafPresentationIsColimit.{w, u₁, v₁, w', 0} J F)


/-- Independence of the coefficient universe, by ascending to a common
universe and then reflecting finite limits along the other canonical lift. -/
theorem sheafPullback_preservesFiniteLimits_of_common_coefficient
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [UnivLE.{max u₁ u₂ v₁ v₂, w}] [UnivLE.{max u₁ u₂ v₁ v₂, w'}]
    [HasWeakSheafify K (Type w)] [HasWeakSheafify K (Type w')]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ Type w', u.op.HasLeftKanExtension P]
    [PreservesFiniteLimits (u.sheafPullback (Type w) J K)] :
    PreservesFiniteLimits (u.sheafPullback (Type w') J K) := by
  letI : UnivLE.{max u₁ u₂ v₁ v₂, max w w'} :=
    UnivLE.trans.{max u₁ u₂ v₁ v₂, w, max w w'}
  letI : UnivLE.{max u₂ v₂, max w w'} :=
    UnivLE.trans.{max u₂ v₂, max u₁ u₂ v₁ v₂, max w w'}
  letI : HasWeakSheafify K (Type (max w w')) := inferInstance
  letI : ∀ P : Cᵒᵖ ⥤ Type (max w w'), u.op.HasLeftKanExtension P :=
    fun P => hasLeftKanExtension_type_of_site_univLE u P
  letI : PreservesFiniteLimits (u.sheafPullback (Type (max w w')) J K) :=
    sheafPullback_preservesFiniteLimits_ulift.{w, w'} u J K
  exact sheafPullback_preservesFiniteLimits_of_ulift.{w', w} u J K

end Functor

end CategoryTheory
