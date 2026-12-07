module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.MorphismProperty.Hypercovering
public import ReasLib.CategoryTheory.Sites.Presheaf.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local hypercovers of presheaves

This leaf owns the topology-relative local-hypercover predicate for an arbitrary augmented
simplicial presheaf. It is independent of any representability condition and is therefore the
common input to both generic homology results and concrete hypercovering constructions.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

open Opposite Limits
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

/-- Definition 25.6.1 (Tag 09VU), in its representability-free form: an augmented simplicial
presheaf is a local hypercover when its augmentation, its degree-one matching map, and every
higher matching map are locally surjective. -/
@[stacks 09VU "local hypercover condition"]
abbrev IsLocalHypercover
    (J : GrothendieckTopology C)
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) : Prop :=
  MorphismProperty.Hypercovering (Presheaf.locallySurjective J) A.toOver

namespace IsLocalHypercover

private theorem pointwiseCoskeletonOfLimits {D : Type*} [Category* D]
    (h : HasLimitsOfSize.{0, 0} D) (n : ℕ) :
    SimplicialObject.Truncated.HasPointwiseCoskeletons D n :=
  fun U Δ ↦ (h.has_limits_of_shape
    (StructuredArrow Δ (SimplexCategory.Truncated.inclusion n).op)).has_limit
      (StructuredArrow.proj Δ (SimplexCategory.Truncated.inclusion n).op ⋙ U)

set_option backward.isDefEq.respectTransparency false in
/-- Compare the coskeleton component directly with its defining limit. -/
private noncomputable def matchingLimitIso {D : Type*} [Category* D]
    (K : SimplicialObject D) (n : ℕ) [SimplicialObject.Truncated.HasPointwiseCoskeletons D n]
    [HasLimit (SimplicialObject.Truncated.matching.diagram ((SimplicialObject.truncation n).obj K))] :
    ((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌) ≅
      SimplicialObject.Truncated.matching.object ((SimplicialObject.truncation n).obj K) :=
  (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension ((SimplicialObject.cosk n).obj K)
    ((SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K))
    (op ⦋n + 1⦌)).isoLimit

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLimitIso_π {D : Type*} [Category* D]
    (K : SimplicialObject D) (n : ℕ) [SimplicialObject.Truncated.HasPointwiseCoskeletons D n]
    [HasLimit (SimplicialObject.Truncated.matching.diagram ((SimplicialObject.truncation n).obj K))]
    (j : SimplicialObject.Truncated.matching.index n) :
    (K.matchingMap n ≫ (matchingLimitIso K n).hom) ≫
        SimplicialObject.Truncated.matching.object.π ((SimplicialObject.truncation n).obj K) j =
      K.map j.hom := by
  let a := SimplicialObject.coskAdj (C := D) n
  let ε := a.counit.app ((SimplicialObject.truncation n).obj K)
  let η := a.unit.app K
  let hlim := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
    ((SimplicialObject.cosk n).obj K)
    ((SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K))
    (op ⦋n + 1⦌)
  have hp : (matchingLimitIso K n).hom ≫
      SimplicialObject.Truncated.matching.object.π ((SimplicialObject.truncation n).obj K) j =
      ((SimplicialObject.cosk n).obj K).map j.hom ≫ ε.app j.right :=
    hlim.isoLimit_hom_π j
  have h := NatTrans.congr_app (a.left_triangle_components K) j.right
  change η.app ((SimplexCategory.Truncated.inclusion n).op.obj j.right) ≫ ε.app j.right = 𝟙 _ at h
  calc
    _ = η.app _ ≫ ((SimplicialObject.cosk n).obj K).map j.hom ≫ ε.app j.right := by
      rw [Category.assoc]
      exact congrArg (fun f ↦ η.app (op ⦋n + 1⦌) ≫ f) hp
    _ = K.map j.hom ≫ (η.app ((SimplexCategory.Truncated.inclusion n).op.obj j.right) ≫ ε.app j.right) := by
      rw [← Category.assoc, ← η.naturality, Category.assoc]
      rfl
    _ = _ := by
      rw [h]
      exact Category.comp_id _

/-- The generic degree-zero condition is the local surjectivity of the
degree-zero augmentation map. -/
theorem zero_iff
    (J : GrothendieckTopology C)
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    Presheaf.locallySurjective J ((A.toOver.obj (op ⦋0⦌)).hom) ↔
      Presheaf.IsLocallySurjective J A.zeroMap := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The generic zeroth matching condition is the local surjectivity of the
degree-one matching map. -/
theorem one_iff
    (J : GrothendieckTopology C)
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    Presheaf.locallySurjective J
        ((SimplicialObject.matchingMap A.toOver 0).left) ↔
      Presheaf.IsLocallySurjective J A.oneMap := by
  let h : HasLimitsOfSize.{0, 0} (Over A.right) := Over.hasLimits
  letI : SimplicialObject.Truncated.HasPointwiseCoskeletons (Over A.right) 0 :=
    pointwiseCoskeletonOfLimits h 0
  let U := (SimplicialObject.truncation 0).obj A.toOver
  letI : HasLimit (SimplicialObject.Truncated.matching.diagram U) :=
    (h.has_limits_of_shape _).has_limit _
  let p := SimplicialObject.Truncated.matching.object.representableBy U
  have hcoord (s : Limits.BinaryFan (A.toOver.obj (op ⦋0⦌))
      (A.toOver.obj (op ⦋0⦌))) (i : Fin 2) :
      p.homEquiv.symm
          (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd) ≫
          SimplicialObject.Truncated.matching.object.face U i =
        (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd).app i := by
    have h := congrArg (fun F ↦ F.app i) (p.homEquiv.apply_symm_apply
      (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd))
    simpa only [p, SimplicialObject.Truncated.matching.object.representableBy.homEquiv,
      SimplicialObject.Truncated.matching.FaceFamily.precomp.app,
      SimplicialObject.Truncated.matching.object.universalFamily_app] using h
  have hlim : Limits.IsLimit (Limits.BinaryFan.mk
      (SimplicialObject.Truncated.matching.object.face U 0)
      (SimplicialObject.Truncated.matching.object.face U 1)) :=
    Limits.BinaryFan.isLimitMk
      (fun s ↦ p.homEquiv.symm
        (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd))
      (fun s ↦ by simpa using! hcoord s 0)
      (fun s ↦ by simpa using! hcoord s 1)
      (fun s m h₀ h₁ ↦ by
        apply p.homEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SimplicialObject.Truncated.matching.FaceFamily.ext
        intro i
        fin_cases i
        · change (p.homEquiv m).app 0 =
            (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd).app 0
          simpa only [p, SimplicialObject.Truncated.matching.object.representableBy.homEquiv,
            SimplicialObject.Truncated.matching.FaceFamily.precomp.app,
            SimplicialObject.Truncated.matching.object.universalFamily_app,
            SimplicialObject.Truncated.matching.FaceFamily.zero.app_zero] using! h₀
        · change (p.homEquiv m).app 1 =
            (SimplicialObject.Truncated.matching.FaceFamily.zero U s.fst s.snd).app 1
          simpa only [p, SimplicialObject.Truncated.matching.object.representableBy.homEquiv,
            SimplicialObject.Truncated.matching.FaceFamily.precomp.app,
            SimplicialObject.Truncated.matching.object.universalFamily_app,
            SimplicialObject.Truncated.matching.FaceFamily.zero.app_one] using! h₁)
  let hp := hlim.pullbackConeEquivBinaryFanInverse
  let eb := hp.conePointUniqueUpToIso (pullback.isLimit A.zeroMap A.zeroMap)
  have hb₀ : eb.hom ≫ pullback.fst A.zeroMap A.zeroMap =
      (SimplicialObject.Truncated.matching.object.face U 0).left :=
    IsLimit.conePointUniqueUpToIso_hom_comp hp (pullback.isLimit A.zeroMap A.zeroMap)
      WalkingCospan.left
  have hb₁ : eb.hom ≫ pullback.snd A.zeroMap A.zeroMap =
      (SimplicialObject.Truncated.matching.object.face U 1).left :=
    IsLimit.conePointUniqueUpToIso_hom_comp hp (pullback.isLimit A.zeroMap A.zeroMap)
      WalkingCospan.right
  let E := matchingLimitIso A.toOver 0
  let e := (Over.forget A.right).mapIso E ≪≫ eb
  have hface (i : Fin 2) :
      (SimplicialObject.matchingMap A.toOver 0).left ≫ E.hom.left ≫
          (SimplicialObject.Truncated.matching.object.face U i).left =
        (A.toOver.δ i).left := by
    change ((SimplicialObject.matchingMap A.toOver 0 ≫ E.hom) ≫
      SimplicialObject.Truncated.matching.object.face U i).left = _
    exact congrArg (fun f ↦ f.left)
      (matchingLimitIso_π A.toOver 0 (SimplicialObject.Truncated.matching.face i))
  have hfac : (SimplicialObject.matchingMap A.toOver 0).left ≫ e.hom = A.oneMap := by
    apply Limits.pullback.hom_ext
    · change _ ≫ Limits.pullback.fst A.zeroMap A.zeroMap =
        A.oneMap ≫ Limits.pullback.fst A.zeroMap A.zeroMap
      simpa only [e, Iso.trans_hom, Functor.mapIso_hom, Over.forget_map,
        Category.assoc, hb₀, oneMap_fst] using! hface 0
    · change _ ≫ Limits.pullback.snd A.zeroMap A.zeroMap =
        A.oneMap ≫ Limits.pullback.snd A.zeroMap A.zeroMap
      simpa only [e, Iso.trans_hom, Functor.mapIso_hom, Over.forget_map,
        Category.assoc, hb₁, oneMap_snd] using! hface 1
  change Presheaf.IsLocallySurjective J
    (SimplicialObject.matchingMap A.toOver 0).left ↔ _
  rw [← hfac]
  exact (Presheaf.isLocallySurjective_comp_iff J _ e.hom).symm

set_option backward.isDefEq.respectTransparency false in
/-- The generic matching condition in level `n + 1` is the local
surjectivity of the corresponding higher simplicial-presheaf matching map. -/
theorem higher_iff
    (J : GrothendieckTopology C)
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) (n : ℕ) :
    Presheaf.locallySurjective J
        ((SimplicialObject.matchingMap A.toOver (n + 1)).left) ↔
      Presheaf.IsLocallySurjective J
        (SimplicialObject.matchingMap A.left (n + 1)) := by
  let ho : HasLimitsOfSize.{0, 0} (Over A.right) := Over.hasLimits
  let hp : HasLimitsOfSize.{0, 0} (Cᵒᵖ ⥤ Type w) := inferInstance
  letI : SimplicialObject.Truncated.HasPointwiseCoskeletons (Over A.right) (n + 1) :=
    pointwiseCoskeletonOfLimits ho (n + 1)
  letI : SimplicialObject.Truncated.HasPointwiseCoskeletons (Cᵒᵖ ⥤ Type w) (n + 1) :=
    pointwiseCoskeletonOfLimits hp (n + 1)
  let U := (SimplicialObject.truncation (n + 1)).obj A.toOver
  let V := (SimplicialObject.truncation (n + 1)).obj A.left
  let F := Over.forget A.right
  letI : HasLimit (SimplicialObject.Truncated.matching.diagram U) :=
    (ho.has_limits_of_shape _).has_limit _
  letI : HasLimit (SimplicialObject.Truncated.matching.diagram V) :=
    (hp.has_limits_of_shape _).has_limit _
  letI : HasLimit (SimplicialObject.Truncated.matching.diagram U ⋙ F) :=
    (hp.has_limits_of_shape _).has_limit _
  let D : SimplicialObject.Truncated.matching.diagram U ⋙ F ≅
      SimplicialObject.Truncated.matching.diagram V := Iso.refl _
  let E := matchingLimitIso A.toOver (n + 1)
  let E' := matchingLimitIso A.left (n + 1)
  let e₀ := F.mapIso E ≪≫
    preservesLimitIso F (SimplicialObject.Truncated.matching.diagram U) ≪≫
    Limits.HasLimit.isoOfNatIso D
  have hfac₀ : (SimplicialObject.matchingMap A.toOver (n + 1)).left ≫ e₀.hom =
      SimplicialObject.matchingMap A.left (n + 1) ≫ E'.hom := by
    apply limit.hom_ext
    intro j
    simp only [e₀, Iso.trans_hom, Category.assoc,
      Limits.HasLimit.isoOfNatIso_hom_π, D, Iso.refl_hom,
      NatTrans.id_app, Category.comp_id, preservesLimitIso_hom_π,
      Functor.mapIso_hom]
    change ((SimplicialObject.matchingMap A.toOver (n + 1) ≫ E.hom) ≫
      SimplicialObject.Truncated.matching.object.π U j).left =
      (SimplicialObject.matchingMap A.left (n + 1) ≫ E'.hom) ≫
        SimplicialObject.Truncated.matching.object.π V j
    exact (congrArg (fun f ↦ f.left) (matchingLimitIso_π A.toOver (n + 1) j)).trans
      (matchingLimitIso_π A.left (n + 1) j).symm
  let e := e₀ ≪≫ E'.symm
  have hfac : (SimplicialObject.matchingMap A.toOver (n + 1)).left ≫ e.hom =
      SimplicialObject.matchingMap A.left (n + 1) := by
    rw [← cancel_mono E'.hom]
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] using hfac₀
  change Presheaf.IsLocallySurjective J
    (SimplicialObject.matchingMap A.toOver (n + 1)).left ↔ _
  rw [← hfac]
  exact (Presheaf.isLocallySurjective_comp_iff J _ e.hom).symm

/-- The degree-zero augmentation of a local hypercover is locally surjective. -/
theorem zero {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) :
    Presheaf.IsLocallySurjective J A.zeroMap :=
  (zero_iff J A).mp hA.zero_mem

/-- The degree-one matching map of a local hypercover is locally surjective. -/
theorem one {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) :
    Presheaf.IsLocallySurjective J A.oneMap :=
  (one_iff J A).mp (hA.matching_mem 0)

/-- Every higher matching map of a local hypercover is locally surjective. -/
theorem higher {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) (n : ℕ) :
    Presheaf.IsLocallySurjective J
      (SimplicialObject.matchingMap A.left (n + 1)) :=
  (higher_iff J A n).mp (hA.matching_mem (n + 1))

/-- The degree-zero, degree-one, and higher local-surjectivity conditions
construct a local hypercover. -/
theorem of_zero_one_higher {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (h_zero :
      Presheaf.IsLocallySurjective J A.zeroMap)
    (h_one : Presheaf.IsLocallySurjective J A.oneMap)
    (h_higher : ∀ n : ℕ,
      Presheaf.IsLocallySurjective J
        (SimplicialObject.matchingMap A.left (n + 1))) :
    A.IsLocalHypercover J where
  zero_mem := (zero_iff J A).mpr h_zero
  matching_mem n := by
    cases n with
    | zero => exact (one_iff J A).mpr h_one
    | succ n => exact (higher_iff J A n).mpr (h_higher n)

end IsLocalHypercover

/-- The local-hypercover predicate is exactly the degree-zero, degree-one, and higher matching-map
local-surjectivity conditions. -/
theorem isLocalHypercover_iff
    (J : GrothendieckTopology C)
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    A.IsLocalHypercover J ↔
      Presheaf.IsLocallySurjective J A.zeroMap ∧
      Presheaf.IsLocallySurjective J A.oneMap ∧
      ∀ n : ℕ,
        Presheaf.IsLocallySurjective J
          (SimplicialObject.matchingMap A.left (n + 1)) :=
  ⟨fun hA ↦ ⟨hA.zero, hA.one, hA.higher⟩,
    fun ⟨h_zero, h_one, h_higher⟩ ↦
      IsLocalHypercover.of_zero_one_higher h_zero h_one h_higher⟩

end CategoryTheory.SimplicialObject.Augmented
