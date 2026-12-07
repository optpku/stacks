module

import Mathlib.Tactic.CrossRefAttribute
import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Functor

/-!
# The closed-support adjunction

For algebraic coefficient categories with colimits and zero morphisms, pushforward from a closed
subspace is left adjoint to sections supported on that subspace. This is the canonical owner of
the adjunction and its explicit inverses; the pointed API specializes this construction.
Naturality and triangle identities are kept as the proof layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

section Generic

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

/-- The ambient closed-support sheaf belongs to the essential image of pushforward from `Z`. -/
theorem objectMemEssImage
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).essImage
      (object hZ F) :=
  ⟨supportedRestriction hZ F, ⟨(supportedRestrictionPushforwardIso hZ F).symm⟩⟩

/-- The pullback-pushforward unit is invertible on the ambient closed-support object. -/
@[stacks 01AZ "ambient closed-support unit invertibility"]
theorem objectUnitIsIso
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    IsIso
      ((Sheaf.pullbackPushforwardAdjunction C
        (TopCat.subsetInclusion Z)).unit.app (object hZ F)) :=
  ⟨⟨supportedUnitInv hZ F, unit_supportedUnitInv hZ F,
    supportedUnitInv_unit hZ F⟩⟩

attribute [instance] objectUnitIsIso

/-- The pullback-pushforward counit is invertible on every sheaf over a subset. -/
@[stacks 01AZ "closed-subspace counit invertibility"]
noncomputable instance counitAppIsIso (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    IsIso
      ((Sheaf.pullbackPushforwardAdjunction C
        (TopCat.subsetInclusion Z)).counit.app F) :=
  ⟨⟨Subset.counitInv Z F, Subset.counit_app_counitInv Z F,
    Subset.counitInv_counit_app Z F⟩⟩

/-- The explicit inverse of the closed-support inclusion on a direct image. -/
@[stacks 01AZ "inverse closed-support inclusion on a direct image"]
noncomputable def inclusionPushforwardInv
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F ⟶
      object hZ
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) :=
  liftToObject hZ (𝟙 _) (by
    simpa only [Category.id_comp] using restrictionPushforward_eq_zero hZ F)

set_option backward.isDefEq.respectTransparency false in
/-- The closed-support inclusion and its explicit inverse compose to the identity on the kernel
object. -/
@[simp, stacks 01AZ "closed-support inclusion forward-inverse law"]
theorem inclusionPushforward_hom_inv_id
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    inclusion hZ
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) ≫
      inclusionPushforwardInv hZ F = 𝟙 _ := by
  apply (cancel_mono (inclusion hZ
    ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F))).mp
  simp only [Category.assoc, Category.id_comp]
  rw [show inclusionPushforwardInv hZ F =
      liftToObject hZ (𝟙 _) (by
        simpa only [Category.id_comp] using restrictionPushforward_eq_zero hZ F) by rfl]
  rw [liftToObject_inclusion]
  simp

/-- The explicit inverse of the closed-support inclusion followed by the inclusion is the
identity on a direct image. -/
@[simp, stacks 01AZ "closed-support inclusion inverse-forward law"]
theorem inclusionPushforward_inv_hom_id
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    inclusionPushforwardInv hZ F ≫
        inclusion hZ
          ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) =
      𝟙 _ := by
  let E := (evaluation (X.Sheaf C) (X.Sheaf C)).obj
    ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F)
  let t := (Sheaf.pullbackPushforwardAdjunction C
    (openComplementInclusion hZ)).unit
  change (kernel.lift (E.map t) (𝟙 _) _ ≫ (PreservesKernel.iso E t).inv) ≫
    E.map (kernel.ι t) = 𝟙 _
  simp only [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- The ambient support inclusion is invertible on a sheaf pushed forward from `Z`. -/
@[stacks 01AZ "closed-support inclusion invertibility"]
noncomputable instance inclusionPushforwardIsIso
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    IsIso
      (inclusion hZ
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F)) :=
  ⟨⟨inclusionPushforwardInv hZ F,
    inclusionPushforward_hom_inv_id hZ F, inclusionPushforward_inv_hom_id hZ F⟩⟩

/-- The closed-support subobject of a sheaf pushed forward from `Z` is the whole sheaf. -/
theorem subsheafPushforwardEqTop
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    subsheaf hZ
      ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) = ⊤ := by
  exact Subobject.mk_eq_top_of_isIso _

/-- The closed-support inclusion on a direct image is a literal isomorphism. -/
@[stacks 01AZ "closed-support inclusion isomorphism on a direct image"]
noncomputable def inclusionPushforwardIso
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    object hZ
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) ≅
      (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F where
  hom := inclusion hZ
    ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F)
  inv := inclusionPushforwardInv hZ F
  hom_inv_id := inclusionPushforward_hom_inv_id hZ F
  inv_hom_id := inclusionPushforward_inv_hom_id hZ F

/-- The forward map of `inclusionPushforwardIso` is the closed-support inclusion. -/
@[simp, stacks 01AZ "closed-support inclusion isomorphism hom"]
theorem inclusionPushforwardIso_hom
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    (inclusionPushforwardIso hZ F).hom =
      inclusion hZ
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) := rfl

/-- The inverse map of `inclusionPushforwardIso` is the explicit closed-support inverse. -/
@[simp, stacks 01AZ "closed-support inclusion isomorphism inverse"]
theorem inclusionPushforwardIso_inv
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    (inclusionPushforwardIso hZ F).inv = inclusionPushforwardInv hZ F := rfl

/-- The explicit inverse of the pullback-pushforward counit on a sheaf over the closed subspace. -/
@[stacks 01AZ "inverse closed-subspace pullback-pushforward counit"]
noncomputable def pullbackPushforwardCounitAppInv (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    F ⟶
      (Sheaf.pullback C (TopCat.subsetInclusion Z)).obj
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) :=
  Subset.counitInv Z F

/-- The pullback-pushforward counit followed by its explicit inverse is the identity. -/
@[simp, stacks 01AZ "closed-subspace counit forward-inverse law"]
theorem pullbackPushforwardCounitApp_hom_inv_id (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    (Sheaf.pullbackPushforwardAdjunction C
      (TopCat.subsetInclusion Z)).counit.app F ≫
        pullbackPushforwardCounitAppInv Z F = 𝟙 _ :=
  Subset.counit_app_counitInv Z F

/-- The explicit inverse of the pullback-pushforward counit followed by the counit is the
identity. -/
@[simp, stacks 01AZ "closed-subspace counit inverse-forward law"]
theorem pullbackPushforwardCounitApp_inv_hom_id (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    pullbackPushforwardCounitAppInv Z F ≫
        (Sheaf.pullbackPushforwardAdjunction C
          (TopCat.subsetInclusion Z)).counit.app F = 𝟙 _ :=
  Subset.counitInv_counit_app Z F

/-- The pullback-pushforward counit on a sheaf over the closed subspace is a literal isomorphism.
-/
@[stacks 01AZ "closed-subspace pullback-pushforward counit isomorphism"]
noncomputable def pullbackPushforwardCounitAppIso (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    (Sheaf.pullback C (TopCat.subsetInclusion Z)).obj
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) ≅ F where
  hom := (Sheaf.pullbackPushforwardAdjunction C
    (TopCat.subsetInclusion Z)).counit.app F
  inv := pullbackPushforwardCounitAppInv Z F
  hom_inv_id := pullbackPushforwardCounitApp_hom_inv_id Z F
  inv_hom_id := pullbackPushforwardCounitApp_inv_hom_id Z F

/-- The forward map of `pullbackPushforwardCounitAppIso` is the adjunction counit. -/
@[simp, stacks 01AZ "closed-subspace counit isomorphism hom"]
theorem pullbackPushforwardCounitAppIso_hom (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    (pullbackPushforwardCounitAppIso Z F).hom =
      (Sheaf.pullbackPushforwardAdjunction C
        (TopCat.subsetInclusion Z)).counit.app F := rfl

/-- The inverse map of `pullbackPushforwardCounitAppIso` is explicit. -/
@[simp, stacks 01AZ "closed-subspace counit isomorphism inverse"]
theorem pullbackPushforwardCounitAppIso_inv (Z : Set X)
    (F : (TopCat.of Z).Sheaf C) :
    (pullbackPushforwardCounitAppIso Z F).inv =
      pullbackPushforwardCounitAppInv Z F := rfl

/-- The explicit inverse of the pullback-pushforward unit on the ambient closed-support object.
-/
@[stacks 01AZ "inverse ambient closed-support pullback-pushforward unit"]
noncomputable def objectPullbackPushforwardUnitAppInv
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj
        ((Sheaf.pullback C (TopCat.subsetInclusion Z)).obj
          (object hZ F)) ⟶ object hZ F :=
  supportedUnitInv hZ F

/-- The pullback-pushforward unit followed by its explicit inverse is the identity. -/
@[simp, stacks 01AZ "ambient closed-support unit forward-inverse law"]
theorem objectPullbackPushforwardUnitApp_hom_inv_id
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pullbackPushforwardAdjunction C
      (TopCat.subsetInclusion Z)).unit.app (object hZ F) ≫
        objectPullbackPushforwardUnitAppInv hZ F = 𝟙 _ :=
  unit_supportedUnitInv hZ F

/-- The explicit inverse of the pullback-pushforward unit followed by the unit is the identity.
-/
@[simp, stacks 01AZ "ambient closed-support unit inverse-forward law"]
theorem objectPullbackPushforwardUnitApp_inv_hom_id
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    objectPullbackPushforwardUnitAppInv hZ F ≫
        (Sheaf.pullbackPushforwardAdjunction C
          (TopCat.subsetInclusion Z)).unit.app (object hZ F) = 𝟙 _ :=
  supportedUnitInv_unit hZ F

/-- The pullback-pushforward unit on the ambient closed-support object is a literal isomorphism.
-/
@[stacks 01AZ "ambient closed-support pullback-pushforward unit isomorphism"]
noncomputable def objectPullbackPushforwardUnitAppIso
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    object hZ F ≅
      (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj
        ((Sheaf.pullback C (TopCat.subsetInclusion Z)).obj
          (object hZ F)) where
  hom := (Sheaf.pullbackPushforwardAdjunction C
    (TopCat.subsetInclusion Z)).unit.app (object hZ F)
  inv := objectPullbackPushforwardUnitAppInv hZ F
  hom_inv_id := objectPullbackPushforwardUnitApp_hom_inv_id hZ F
  inv_hom_id := objectPullbackPushforwardUnitApp_inv_hom_id hZ F

/-- The forward map of `objectPullbackPushforwardUnitAppIso` is the adjunction unit. -/
@[simp, stacks 01AZ "ambient closed-support unit isomorphism hom"]
theorem objectPullbackPushforwardUnitAppIso_hom
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (objectPullbackPushforwardUnitAppIso hZ F).hom =
      (Sheaf.pullbackPushforwardAdjunction C
        (TopCat.subsetInclusion Z)).unit.app (object hZ F) := rfl

/-- The inverse map of `objectPullbackPushforwardUnitAppIso` is explicit. -/
@[simp, stacks 01AZ "ambient closed-support unit isomorphism inverse"]
theorem objectPullbackPushforwardUnitAppIso_inv
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (objectPullbackPushforwardUnitAppIso hZ F).inv =
      objectPullbackPushforwardUnitAppInv hZ F := rfl

/-- The unit component for the closed-subset pushforward/closed-support adjunction. -/
@[stacks 01AZ "closed-support adjunction unit component"]
noncomputable def unitApp
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    F ⟶
      (functor hZ).obj
        ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) :=
  pullbackPushforwardCounitAppInv Z F ≫
    (Sheaf.pullback C (TopCat.subsetInclusion Z)).map
      (inclusionPushforwardInv hZ F)

/-- The counit component for the closed-subset pushforward/closed-support adjunction. -/
@[stacks 01AZ "closed-support adjunction counit component"]
noncomputable def counitApp
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj
        ((functor hZ).obj F) ⟶ F :=
  objectPullbackPushforwardUnitAppInv hZ F ≫
    inclusion hZ F

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 17.6.3 (01AZ) (1): pushforward from a closed subset is left adjoint to the
sheaf of sections supported on that subset, for any coefficients satisfying the kernel hypotheses. -/
@[stacks 01AZ "(1)"]
noncomputable def adjunction
    (hZ : IsClosed Z) :
    Sheaf.pushforward C (TopCat.subsetInclusion Z) ⊣ functor hZ where
  unit :=
    { app := unitApp hZ
      naturality := by
        intro A B f
        let e : Sheaf.pushforward C (TopCat.subsetInclusion Z) ⋙
            Sheaf.pullback C (TopCat.subsetInclusion Z) ≅ 𝟭 _ := NatIso.ofComponents (pullbackPushforwardCounitAppIso (C := C) Z)
          (fun f => (Sheaf.pullbackPushforwardAdjunction C
            (TopCat.subsetInclusion Z)).counit.naturality f)
        let j : Sheaf.pushforward C (TopCat.subsetInclusion Z) ⋙ ambientFunctor hZ ≅
            Sheaf.pushforward C (TopCat.subsetInclusion Z) := NatIso.ofComponents (inclusionPushforwardIso (C := C) hZ)
          (fun f => (ambientInclusion hZ).naturality
            ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).map f))
        simpa only [NatTrans.comp_app, Functor.whiskerRight_app, e, j,
          NatIso.ofComponents_inv_app, pullbackPushforwardCounitAppIso_inv,
          inclusionPushforwardIso_inv, unitApp, functor, Functor.comp_map,
          Functor.id_map] using
          (e.inv ≫ Functor.whiskerRight j.inv
            (Sheaf.pullback C (TopCat.subsetInclusion Z))).naturality f }
  counit :=
    { app := counitApp hZ
      naturality := by
        intro A B f
        let t : ambientFunctor (C := C) hZ ≅ ambientFunctor hZ ⋙
            Sheaf.pullback C (TopCat.subsetInclusion Z) ⋙
              Sheaf.pushforward C (TopCat.subsetInclusion Z) := NatIso.ofComponents (objectPullbackPushforwardUnitAppIso (C := C) hZ)
          (fun f => (Sheaf.pullbackPushforwardAdjunction C
            (TopCat.subsetInclusion Z)).unit.naturality
              ((ambientFunctor hZ).map f))
        simpa only [NatTrans.comp_app, t, NatIso.ofComponents_inv_app,
          objectPullbackPushforwardUnitAppIso_inv, counitApp, functor,
          Functor.comp_map, inclusion] using
          (t.inv ≫ ambientInclusion hZ).naturality f }
  left_triangle_components := by
    intro F
    let L := Sheaf.pullback C (TopCat.subsetInclusion Z)
    let R := Sheaf.pushforward C (TopCat.subsetInclusion Z)
    let a := Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)
    have h : R.map (pullbackPushforwardCounitAppInv Z F) =
        a.unit.app (R.obj F) := by
      apply (cancel_mono (R.map (a.counit.app F))).mp
      rw [← R.map_comp, pullbackPushforwardCounitApp_inv_hom_id, R.map_id]
      exact (a.right_triangle_components F).symm
    change R.map (pullbackPushforwardCounitAppInv Z F ≫
      L.map (inclusionPushforwardInv hZ F)) ≫
        objectPullbackPushforwardUnitAppInv hZ (R.obj F) ≫
          inclusion hZ (R.obj F) = 𝟙 _
    rw [R.map_comp, h]
    have hn : inclusionPushforwardInv hZ F ≫
        a.unit.app (object hZ (R.obj F)) =
          a.unit.app (R.obj F) ≫ R.map (L.map (inclusionPushforwardInv hZ F)) := by
      simpa only [Functor.id_map, Functor.comp_map] using
        a.unit.naturality (inclusionPushforwardInv hZ F)
    rw [← Category.assoc, ← hn]
    have hu : a.unit.app (object hZ (R.obj F)) ≫
        objectPullbackPushforwardUnitAppInv hZ (R.obj F) = 𝟙 _ :=
      objectPullbackPushforwardUnitApp_hom_inv_id hZ (R.obj F)
    rw [Category.assoc (inclusionPushforwardInv hZ F), hu]
    dsimp only [R, Functor.id_obj]
    rw [Category.comp_id, inclusionPushforward_inv_hom_id]
  right_triangle_components := by
    intro F
    let L := Sheaf.pullback C (TopCat.subsetInclusion Z)
    let R := Sheaf.pushforward C (TopCat.subsetInclusion Z)
    let a := Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)
    have h : inclusionPushforwardInv hZ (L.obj (object hZ F)) ≫
        (ambientFunctor hZ).map (counitApp hZ F) =
          objectPullbackPushforwardUnitAppInv hZ F := by
      apply (cancel_mono (inclusion hZ F)).mp
      rw [Category.assoc, (ambientInclusion hZ).naturality]
      change inclusionPushforwardInv hZ (L.obj (object hZ F)) ≫
        inclusion hZ (R.obj (L.obj (object hZ F))) ≫ counitApp hZ F = _
      rw [← Category.assoc, inclusionPushforward_inv_hom_id, Category.id_comp]
      rfl
    have k : L.map (objectPullbackPushforwardUnitAppInv hZ F) =
        a.counit.app (L.obj (object hZ F)) := by
      apply (cancel_epi (L.map (a.unit.app (object hZ F)))).mp
      rw [← L.map_comp, objectPullbackPushforwardUnitApp_hom_inv_id, L.map_id]
      exact (a.left_triangle_components (object hZ F)).symm
    change (pullbackPushforwardCounitAppInv Z (L.obj (object hZ F)) ≫
      L.map (inclusionPushforwardInv hZ (L.obj (object hZ F)))) ≫
        L.map ((ambientFunctor hZ).map (counitApp hZ F)) = 𝟙 _
    rw [Category.assoc, ← L.map_comp, h, k]
    exact pullbackPushforwardCounitApp_inv_hom_id Z _

/-- The unit of the closed-support adjunction is the explicit unit component. -/
@[simp, stacks 01AZ "closed-support adjunction unit app"]
theorem adjunction_unit_app
    (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    (adjunction hZ).unit.app F = unitApp hZ F := rfl

/-- The counit of the closed-support adjunction is the explicit counit component. -/
@[simp, stacks 01AZ "closed-support adjunction counit app"]
theorem adjunction_counit_app
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    (adjunction hZ).counit.app F = counitApp hZ F := rfl

/-- The closed-support functor is a right adjoint. -/
noncomputable instance functorIsRightAdjoint (hZ : IsClosed Z) :
    (functor (C := C) hZ).IsRightAdjoint :=
  (adjunction hZ).isRightAdjoint

end Generic

/-- Closed-subset pushforward is a left adjoint. -/
theorem pushforwardIsLeftAdjointOfIsClosed
    {X : TopCat.{w}} {Z : Set X} {C : Type u} [Category.{w} C]
    {FC : C → C → Type w} {CC : C → Type w}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
    [IsAlgebraicStructure C (CategoryTheory.forget C)]
    [HasColimits C] [HasZeroMorphisms C] (hZ : IsClosed Z) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).IsLeftAdjoint :=
  (adjunction (C := C) hZ).isLeftAdjoint

section AddCommGrp

variable {X : TopCat.{u}} {Z : Set X}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- The closed-support functor is additive. -/
noncomputable instance functorAdditive (hZ : IsClosed Z)
    [(Sheaf.pushforward AddCommGrpCat.{u} (TopCat.subsetInclusion Z)).Additive] :
    (functor (C := AddCommGrpCat.{u}) hZ).Additive :=
  (adjunction (C := AddCommGrpCat.{u}) hZ).right_adjoint_additive

/-- Lemma 17.6.3 (01AZ) (2): pushforward from a closed subset preserves arbitrary colimits. -/
@[stacks 01AZ "(2)"]
theorem pushforwardPreservesColimitsOfIsClosed (hZ : IsClosed Z) :
    PreservesColimits
      (Sheaf.pushforward AddCommGrpCat.{u} (TopCat.subsetInclusion Z)) := by
  letI : (Sheaf.pushforward AddCommGrpCat.{u}
      (TopCat.subsetInclusion Z)).IsLeftAdjoint :=
    (adjunction (C := AddCommGrpCat.{u}) hZ).isLeftAdjoint
  infer_instance

/-- Lemma 17.6.3 (01AZ): for a bundled closed subset, preservation of arbitrary colimits by
pushforward is available directly to typeclass search. -/
@[stacks 01AZ "bundled closed-set colimit instance"]
noncomputable instance pushforwardPreservesColimits (Z : Closeds X) :
    PreservesColimits
      (Sheaf.pushforward AddCommGrpCat.{u}
        (TopCat.subsetInclusion (Z : Set X))) := by
  letI : (Sheaf.pushforward AddCommGrpCat.{u}
      (TopCat.subsetInclusion (Z : Set X))).IsLeftAdjoint :=
    (adjunction (C := AddCommGrpCat.{u}) Z.isClosed).isLeftAdjoint
  infer_instance

end AddCommGrp

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
