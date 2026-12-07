module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- The named ringed-site models unfold to this standard quotient; infer it
-- directly when the site is hidden behind a localized/source ModuleCat alias.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

/-!
# Local representatives of derived morphisms on ringed sites

This file owns the cover-wise interface for representing a derived morphism by chain maps and
for null-homotopies after localization.  The API is stated for bundled ringed sites, so consumers
do not have to expose the sheafification, exactness, and derived-category implementation of every
slice presentation.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
open ComplexShape
open RingedSite (ModuleCat)
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

variable {X : RingedSite.{u, v, w}}
variable [UnivLE.{max u v, w}]

/-- A derived morphism is represented on `U` when its localization is carried by an actual
morphism of localized complexes through the canonical derived comparison isomorphisms. -/
@[stacks 08C9 "chain-map representation after localization"]
def IsRepresentedOn
    (E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : X.carrier) : Prop :=
  ∃ β : (localizedRestrictionComplex.{w} X U).obj E ⟶
      (localizedRestrictionComplex.{w} X U).obj F,
    CommSq
      ((localizedRestrictionDerived.{w} X U).map α)
      ((localizedRestriction.{w} X U).mapDerivedCategoryFactors.app E).hom
      ((localizedRestriction.{w} X U).mapDerivedCategoryFactors.app F).hom
      (DerivedCategory.Q.map β)

/-- A derived morphism is locally represented at `U` when it is represented on every member of
some covering of `U`. -/
@[stacks 08C9 "cover-wise chain-map representation"]
def IsLocallyRepresentedAt
    (E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : X.carrier) : Prop :=
  ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow, IsRepresentedOn E F α I.Y

/-- A morphism of complexes is null-homotopic on `U` when its localized morphism is homotopic
to zero. -/
@[stacks 08C9 "null-homotopy after localization"]
def IsNullHomotopicOn
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (α : E ⟶ F) (U : X.carrier) : Prop :=
  Nonempty (Homotopy ((localizedRestrictionComplex.{w} X U).map α) 0)

/-- A morphism of complexes is locally null-homotopic at `U` when it is null-homotopic on every
member of some covering of `U`. -/
@[stacks 08C9 "cover-wise null-homotopy"]
def IsLocallyNullHomotopicAt
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (α : E ⟶ F) (U : X.carrier) : Prop :=
  ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow, IsNullHomotopicOn α I.Y

/-- Unfolding `IsRepresentedOn` gives the canonical comparison square and its chain-map
representative. -/
theorem isRepresentedOn_iff
    (E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : X.carrier) :
    IsRepresentedOn E F α U ↔
      ∃ β : (localizedRestrictionComplex.{w} X U).obj E ⟶
          (localizedRestrictionComplex.{w} X U).obj F,
        CommSq
          ((localizedRestrictionDerived.{w} X U).map α)
          ((localizedRestriction.{w} X U).mapDerivedCategoryFactors.app E).hom
          ((localizedRestriction.{w} X U).mapDerivedCategoryFactors.app F).hom
          (DerivedCategory.Q.map β) := Iff.rfl

/-- Unfolding `IsLocallyRepresentedAt` gives its cover-wise representation criterion. -/
theorem isLocallyRepresentedAt_iff
    (E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : X.carrier) :
    IsLocallyRepresentedAt E F α U ↔
      ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow, IsRepresentedOn E F α I.Y := Iff.rfl

/-- Unfolding `IsNullHomotopicOn` gives the localized null-homotopy criterion. -/
theorem isNullHomotopicOn_iff
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (α : E ⟶ F) (U : X.carrier) :
    IsNullHomotopicOn α U ↔
      Nonempty (Homotopy ((localizedRestrictionComplex.{w} X U).map α) 0) := Iff.rfl

/-- Unfolding `IsLocallyNullHomotopicAt` gives its cover-wise null-homotopy criterion. -/
theorem isLocallyNullHomotopicAt_iff
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (α : E ⟶ F) (U : X.carrier) :
    IsLocallyNullHomotopicAt α U ↔
      ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow, IsNullHomotopicOn α I.Y := Iff.rfl

namespace IsStrictlyPerfect

variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.carrier, HasWeakSheafify (X.localization U).siteTopology AddCommGrpCat.{w}]
variable [∀ U : X.carrier,
  (X.localization U).siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A derived morphism out of a strictly perfect complex is locally represented by chain maps at
every object of the ringed site. -/
@[stacks 08C9 "strictly perfect source", stacks 08FR "(1)"]
theorem locallyRepresentedAt
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (hE : IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : X.carrier) :
    IsLocallyRepresentedAt E F α U := sorry

/-- A chain map out of a strictly perfect complex which vanishes in the derived category is
locally null-homotopic at every object of the ringed site. -/
@[stacks 08C9 "strictly perfect source", stacks 08FR "(2)"]
theorem locallyNullHomotopicAt
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (hE : IsStrictlyPerfect E)
    (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α =
      (0 : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F)) (U : X.carrier) :
    IsLocallyNullHomotopicAt α U := sorry

end IsStrictlyPerfect

end RingedSite.CochainComplex


namespace SheafOfModules.CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

/-- Restriction of complexes of actual module sheaves to the slice site, with the coefficient
and section universes unchanged. This uses only the ordinary restriction functor, and requires
neither a derived-category model nor a universe bound on the site. -/
abbrev restrictionToOver (R : Sheaf J RingCat.{w}) (U : C) :
    _root_.CochainComplex (SheafOfModules.{w} R) ℤ ⥤
      _root_.CochainComplex (SheafOfModules.{w} (R.over U)) ℤ :=
  letI : (overFunctor.{w} R U).Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  (overFunctor R U).mapHomologicalComplex (up ℤ)

/-- The canonical complex restriction is additive. -/
theorem restrictionToOver_additive (R : Sheaf J RingCat.{w}) (U : C) :
    (restrictionToOver R U).Additive := by
  letI : (overFunctor.{w} R U).Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  change ((overFunctor R U).mapHomologicalComplex (up ℤ)).Additive
  infer_instance

/-- Slice restriction acts on the terms of a complex by ordinary module restriction. -/
@[simp]
theorem restrictionToOver_obj_X (R : Sheaf J RingCat.{w}) (U : C)
    (E : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) (i : ℤ) :
    ((restrictionToOver R U).obj E).X i = (E.X i).over U := rfl

/-- The differential of the restricted complex is the restricted differential. -/
@[simp]
theorem restrictionToOver_obj_d (R : Sheaf J RingCat.{w}) (U : C)
    (E : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) (i j : ℤ) :
    ((restrictionToOver R U).obj E).d i j = (E.d i j).over U := rfl

/-- Slice restriction acts on a chain map component by component. -/
@[simp]
theorem restrictionToOver_map_f (R : Sheaf J RingCat.{w}) (U : C)
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (i : ℤ) :
    ((restrictionToOver R U).map α).f i = (α.f i).over U := rfl

/-- Restriction of complexes along an arrow between slice bases. -/
abbrev restrictionToOverMap (R : Sheaf J RingCat.{w}) {U V : C} (f : V ⟶ U) :
    _root_.CochainComplex (SheafOfModules.{w} (R.over U)) ℤ ⥤
      _root_.CochainComplex (SheafOfModules.{w} (R.over V)) ℤ :=
  letI : (overMap.{w} R f).Additive := by
    dsimp only [overMap]
    infer_instance
  (overMap R f).mapHomologicalComplex (up ℤ)

/-- The canonical restriction along a slice arrow is additive. -/
theorem restrictionToOverMap_additive (R : Sheaf J RingCat.{w})
    {U V : C} (f : V ⟶ U) : (restrictionToOverMap R f).Additive := by
  letI : (overMap.{w} R f).Additive := by dsimp only [overMap]; infer_instance
  change ((overMap R f).mapHomologicalComplex (up ℤ)).Additive
  infer_instance

/-- A slice-arrow restriction of an ambient complex is its direct slice restriction. -/
@[simp]
theorem restrictionToOverMap_obj_restrictionToOver (R : Sheaf J RingCat.{w})
    {U V : C} (f : V ⟶ U) (E : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) :
    (restrictionToOverMap R f).obj ((restrictionToOver R U).obj E) =
      (restrictionToOver R V).obj E := rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A slice-arrow restriction of an ambient chain map is its direct slice restriction. -/
@[simp]
theorem restrictionToOverMap_map_restrictionToOver (R : Sheaf J RingCat.{w})
    {U V : C} (f : V ⟶ U) {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) :
    (restrictionToOverMap R f).map ((restrictionToOver R U).map α) =
      (restrictionToOver R V).map α := rfl

/-- The underlying module restriction preserves finite limits by pointwise evaluation.
This proof does not use the older bundled ringed-site exactness certificates. -/
theorem moduleRestriction_preservesFiniteLimits (R : Sheaf J RingCat.{w}) (U : C) :
    CategoryTheory.Limits.PreservesFiniteLimits (overFunctor.{w} R U) := by
  constructor
  intro D _ _
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨?_⟩
  apply CategoryTheory.Limits.isLimitOfReflects (SheafOfModules.forget (R.over U))
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro W
  change CategoryTheory.Limits.IsLimit
    ((SheafOfModules.evaluation R (Opposite.op W.unop.left)).mapCone c)
  exact CategoryTheory.Limits.isLimitOfPreserves _ hc

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sequential slice restrictions of a map between ambient module restrictions agree with
direct restriction: associativity of slice arrows identifies the two evaluated components. -/
theorem overMap_comp_on_restrictions (R : Sheaf J RingCat.{w})
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    {M N : SheafOfModules.{w} R} (α : M.over U ⟶ N.over U) :
    (overMap R g).map ((overMap R f).map α) = (overMap R (g ≫ f)).map α := by
  apply SheafOfModules.hom_ext
  ext Z x
  change α.val.app (Opposite.op (Over.mk ((Z.unop.hom ≫ g) ≫ f))) x =
    α.val.app (Opposite.op (Over.mk (Z.unop.hom ≫ (g ≫ f)))) x
  let ψ : (Z.unop.left ⟶ U) → N.val.obj (Opposite.op Z.unop.left) :=
    fun k ↦ α.val.app (Opposite.op (Over.mk k)) x
  exact congrArg ψ (Category.assoc Z.unop.hom g f)

/-- A chain map of actual module sheaves is null-homotopic after slice restriction. The same
interface applies to a ring sheaf already living on a slice site. -/
def IsNullHomotopicOn
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (U : C) : Prop :=
  Nonempty (Homotopy ((restrictionToOver R U).map α) 0)

/-- Cover-wise local null-homotopy in the original coefficient universe. Cover indices belong
to the site's universe and impose no size requirement on module sections. -/
def IsLocallyNullHomotopicAt
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (U : C) : Prop :=
  ∃ T : J.Cover U, ∀ I : T.Arrow, IsNullHomotopicOn α I.Y

/-- The actual-sheaf local null-homotopy predicate exposes its covering and homotopies. -/
theorem isLocallyNullHomotopicAt_iff
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (U : C) :
    IsLocallyNullHomotopicAt α U ↔
      ∃ T : J.Cover U, ∀ I : T.Arrow,
        Nonempty (Homotopy ((restrictionToOver R I.Y).map α) 0) := Iff.rfl

end SheafOfModules.CochainComplex
