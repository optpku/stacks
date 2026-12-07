module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.Grp.AB
public import ReasLib.CategoryTheory.Functor.Over.LeftKanExtension
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Adjunction
public import ReasLib.CategoryTheory.Limits.FiniteConnected
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek.Basic
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Sheafification.AddCommGrp
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower shriek for sheaves of abelian groups

This file owns the reusable exactness and coefficient-change API for the canonical sheaf pullback
`u.sheafPullback AddCommGrpCat J K`, viewed as lower shriek on abelian sheaves.  The geometric
hypothesis is expressed first through finite connected limits; pullbacks and equalizers are only a
constructor-facing criterion.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

noncomputable section

universe w u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor.AbelianLowerShriek

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Lower shriek on abelian sheaves is exact when the source site has finite connected limits
and the continuous functor of sites preserves them. -/
@[stacks 04BH "finite-connected-limit form"]
theorem exact_of_preservesFiniteConnectedLimits
    (u : C ⥤ D) [u.IsContinuous J K]
    [HasFiniteConnectedLimits C] [PreservesFiniteConnectedLimits u]
    [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasPointwiseLeftKanExtension P]
    [HasSheafify K AddCommGrpCat.{w}] :
    exactFunctor (Sheaf J AddCommGrpCat.{w}) (Sheaf K AddCommGrpCat.{w})
      (u.sheafPullback AddCommGrpCat.{w} J K) := sorry

/-- Lower shriek on abelian sheaves is exact when the source site has pullbacks and equalizers
and the continuous functor of sites preserves them. -/
@[stacks 04BH "pullback and equalizer criterion"]
theorem exact_of_preservesPullbacksAndEqualizers
    (u : C ⥤ D) [u.IsContinuous J K]
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u]
    [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasPointwiseLeftKanExtension P]
    [HasSheafify K AddCommGrpCat.{w}] :
    exactFunctor (Sheaf J AddCommGrpCat.{w}) (Sheaf K AddCommGrpCat.{w})
      (u.sheafPullback AddCommGrpCat.{w} J K) := by
  letI : HasFiniteConnectedLimits C := HasFiniteConnectedLimits.Pullbacks.ofEqualizers C
  letI : PreservesFiniteConnectedLimits u :=
    PreservesFiniteConnectedLimits.Pullbacks.ofEqualizers u
  exact exact_of_preservesFiniteConnectedLimits u

/-- Lower shriek on abelian sheaves is exact when the continuous functor of sites is a
right adjoint. -/
@[stacks 08P3 "exactness"]
theorem exact_of_isRightAdjoint
    (u : C ⥤ D) [u.IsContinuous J K] [u.IsRightAdjoint]
    [HasSheafify K AddCommGrpCat.{w}] :
    exactFunctor (Sheaf J AddCommGrpCat.{w}) (Sheaf K AddCommGrpCat.{w})
      (u.sheafPullback AddCommGrpCat.{w} J K) := by
  let adj := Adjunction.ofIsRightAdjoint u
  let e := Adjunction.leftAdjointUniq
    (adj.op.whiskerLeft AddCommGrpCat.{w}) (u.op.lanAdjunction AddCommGrpCat.{w})
  haveI : PreservesFiniteLimits (u.op.lan : (_ ⥤ AddCommGrpCat.{w}) ⥤ _) :=
    preservesFiniteLimits_of_natIso e
  haveI : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback u AddCommGrpCat.{w} J K) := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    haveI : PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{w}) := inferInstance
    haveI : PreservesFiniteLimits (presheafToSheaf K AddCommGrpCat.{w}) := inferInstance
    haveI : PreservesFiniteLimits
        (u.op.lan ⋙ presheafToSheaf K AddCommGrpCat.{w}) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K) :=
    preservesFiniteLimits_of_natIso
      (Functor.sheafPullbackConstruction.sheafPullbackIso u AddCommGrpCat.{w} J K).symm
  letI := (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).isLeftAdjoint
  change PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K) ∧
    PreservesFiniteColimits (u.sheafPullback AddCommGrpCat.{w} J K)
  exact ⟨inferInstance, inferInstance⟩

/-- Lower shriek on abelian sheaves is exact when the continuous functor of sites has a
specified left adjoint. -/
@[stacks 08P3 "left-adjoint exactness"]
theorem exact_of_leftAdjoint
    (u : C ⥤ D) (l : D ⥤ C) (adj : l ⊣ u) [u.IsContinuous J K]
    [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasLeftKanExtension P]
    [HasSheafify K AddCommGrpCat.{w}] :
    exactFunctor (Sheaf J AddCommGrpCat.{w}) (Sheaf K AddCommGrpCat.{w})
      (u.sheafPullback AddCommGrpCat.{w} J K) := by
  letI := adj.isRightAdjoint
  exact exact_of_isRightAdjoint u

/-- When the continuous functor of sites is a right adjoint, forgetting the abelian group
structure commutes canonically with lower shriek under the stated compatibility assumptions
for Kan extensions and sheafification. -/
@[stacks 08P3 "underlying sheaves"]
noncomputable def underlyingIso_of_isRightAdjoint
    (u : C ⥤ D) [u.IsContinuous J K] [u.IsRightAdjoint]
    [HasWeakSheafify K AddCommGrpCat.{w}] [HasWeakSheafify K (Type w)]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [(forget AddCommGrpCat.{w}).PreservesLeftKanExtensions u.op]
    [K.PreservesSheafification (forget AddCommGrpCat.{w})] :
    u.sheafPullback AddCommGrpCat.{w} J K ⋙
        sheafCompose K (forget AddCommGrpCat.{w}) ≅
      sheafCompose J (forget AddCommGrpCat.{w}) ⋙
        u.sheafPullback (Type w) J K :=
  Functor.sheafPullback.compSheafComposeIso
    u (forget AddCommGrpCat.{w}) J K

end CategoryTheory.Functor.AbelianLowerShriek

-- The comparison is assembled from canonical Kan-extension and sheafification isomorphisms.

universe u v

namespace CategoryTheory.Functor.AbelianLowerShriek
variable {C : Type u} [Category.{v} C]

set_option backward.isDefEq.respectTransparency false in
private def overForgetLanEvaluationIso (U V : C) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{max u v}).obj
      (Over.Forget.LeftKanExtension.Index.functor U V ⋙
        CostructuredArrow.proj (Over.forget U).op (op V)) ⋙ colim ≅
      (Over.forget U).op.lan ⋙ (evaluation _ AddCommGrpCat.{max u v}).obj (op V) := by
  let T := Over.Forget.LeftKanExtension.Index.functor U V
  let L := (Over.forget U).op
  refine NatIso.ofComponents
    (fun P ↦ Functor.Final.colimitIso T (CostructuredArrow.proj L (op V) ⋙ P) ≪≫
      (L.leftKanExtensionObjIsoColimit P (op V)).symm) ?_
  intro P Q α
  apply colimit.hom_ext
  intro a
  change (colimit.ι (T ⋙ CostructuredArrow.proj L (op V) ⋙ P) a ≫
      colimMap (Functor.whiskerLeft (T ⋙ CostructuredArrow.proj L (op V)) α)) ≫
      ((Functor.Final.colimitIso T (CostructuredArrow.proj L (op V) ⋙ Q)).hom ≫
        (L.leftKanExtensionObjIsoColimit Q (op V)).inv) =
    (colimit.ι (T ⋙ CostructuredArrow.proj L (op V) ⋙ P) a ≫
      ((Functor.Final.colimitIso T (CostructuredArrow.proj L (op V) ⋙ P)).hom ≫
        (L.leftKanExtensionObjIsoColimit P (op V)).inv)) ≫
      (L.lan.map α).app (op V)
  rw [Category.assoc, ι_colimMap_assoc]
  change α.app (op (Over.mk a.as)) ≫
      colimit.ι (T ⋙ CostructuredArrow.proj L (op V) ⋙ Q) a ≫
      (Functor.Final.colimitIso T (CostructuredArrow.proj L (op V) ⋙ Q)).hom ≫
      (L.leftKanExtensionObjIsoColimit Q (op V)).inv =
    (colimit.ι (T ⋙ CostructuredArrow.proj L (op V) ⋙ P) a ≫
      (Functor.Final.colimitIso T (CostructuredArrow.proj L (op V) ⋙ P)).hom ≫
      (L.leftKanExtensionObjIsoColimit P (op V)).inv) ≫
      (L.lan.map α).app (op V)
  erw [Functor.Final.ι_colimitIso_hom_assoc, L.ι_leftKanExtensionObjIsoColimit_inv]
  simp only [Category.assoc]
  erw [Functor.Final.ι_colimitIso_hom_assoc, L.ι_leftKanExtensionObjIsoColimit_inv_assoc]
  change α.app (op (Over.mk a.as)) ≫
      (L.leftKanExtensionUnit Q).app (op (Over.mk a.as)) ≫
      (L.leftKanExtension Q).map (𝟙 (op V)) =
    (L.leftKanExtensionUnit P).app (op (Over.mk a.as)) ≫
      (L.leftKanExtension P).map (𝟙 (op V)) ≫ (L.lan.map α).app (op V)
  erw [Functor.map_id, Functor.map_id, Category.comp_id, Category.id_comp]
  exact congr_app (L.lanUnit.naturality α) (op (Over.mk a.as))

/-- Abelian presheaf lower shriek from a slice preserves finite limits. -/
theorem over_forget_lan_preservesFiniteLimits (U : C) :
    PreservesFiniteLimits
      ((Over.forget U).op.lan : ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤
        (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})) := by
  letI : AB4OfSize.{v} AddCommGrpCat.{max u v} := AB4OfSize_shrink.{v, u} _
  constructor
  intro A _ _
  apply preservesLimitsOfShape_of_evaluation
  intro V
  haveI : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{max u v}).obj
        (Over.Forget.LeftKanExtension.Index.functor U V.unop ⋙
          CostructuredArrow.proj (Over.forget U).op V) ⋙ colim) :=
    comp_preservesFiniteLimits _ _
  exact preservesLimitsOfShape_of_natIso (overForgetLanEvaluationIso U V.unop)

/-- Lower shriek along slice localization is exact on an arbitrary site. -/
theorem exact_over_forget (J : GrothendieckTopology C) (U : C) :
    exactFunctor (Sheaf (J.over U) AddCommGrpCat.{max u v})
      (Sheaf J AddCommGrpCat.{max u v})
      ((Over.forget U).sheafPullback AddCommGrpCat.{max u v} (J.over U) J) := by
  letI := over_forget_lan_preservesFiniteLimits U
  haveI : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (Over.forget U)
        AddCommGrpCat.{max u v} (J.over U) J) := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    haveI : PreservesFiniteLimits
        ((Over.forget U).op.lan ⋙ presheafToSheaf J AddCommGrpCat.{max u v}) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits
      ((Over.forget U).sheafPullback AddCommGrpCat.{max u v} (J.over U) J) :=
    preservesFiniteLimits_of_natIso
      (Functor.sheafPullbackConstruction.sheafPullbackIso (Over.forget U)
        AddCommGrpCat.{max u v} (J.over U) J).symm
  letI := ((Over.forget U).sheafAdjunctionContinuous
    AddCommGrpCat.{max u v} (J.over U) J).isLeftAdjoint
  change PreservesFiniteLimits _ ∧ PreservesFiniteColimits _
  exact ⟨inferInstance, inferInstance⟩

end CategoryTheory.Functor.AbelianLowerShriek
