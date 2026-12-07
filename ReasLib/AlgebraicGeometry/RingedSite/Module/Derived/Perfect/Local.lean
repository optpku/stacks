module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalRepresentation.SheafOfModules
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local models for perfect derived module sheaves

Perfectness can be tested after covering every object by restrictions admitting strictly perfect
models.  The terminal-object criterion from Lemma 21.47.2 is a source-facing consequence of this
local API.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape
open RingedSite (ModuleCat)
open RingedSite.CochainComplex (IsStrictlyPerfect)
open RingedSite.Hom (ModuleDerived localizedRestriction localizedRestrictionDerived)

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.DerivedCategory

variable {X : RingedSite.{u, v, w}} [UnivLE.{max u v, w}]
variable [∀ U : X, HasWeakSheafify (X.localization U).siteTopology AddCommGrpCat.{w}]
variable [∀ U : X,
  (X.localization U).siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X, PreservesFiniteLimits (localizedRestriction.{w} X U)]
variable [∀ U : X, PreservesFiniteColimits (localizedRestriction.{w} X U)]

/-- A derived module sheaf has a strictly perfect model over `U` if its restriction to `X/U`
is isomorphic to the localization of a strictly perfect complex. -/
@[stacks 08G6 "local strictly-perfect model"]
def HasStrictlyPerfectModel
    (K : ModuleDerived.{w} X) (U : X) : Prop :=
  letI : HasDerivedCategory (ModuleCat.{w} (X.localization U)) :=
    RingedSite.Hom.moduleCat_hasDerivedCategory (X.localization U)
  ∃ E : CochainComplex (ModuleCat.{w} (X.localization U)) ℤ,
    IsStrictlyPerfect E ∧
      ∃ α : DerivedCategory.Q.obj E ⟶ (localizedRestrictionDerived.{w} X U).obj K,
        IsIso α

/-- Perfectness is equivalent to locally admitting strictly perfect models on a cover of every
object. -/
@[stacks 08G6 "local criterion"]
theorem isPerfect_iff_locally_hasStrictlyPerfectModel
    (K : ModuleDerived.{w} X) :
    K.IsPerfect ↔
      ∀ U : X, ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow,
        HasStrictlyPerfectModel K I.Y := sorry

/-- Lemma 21.47.2 (1): strictly perfect models on a cover of a terminal object imply
perfectness. -/
@[stacks 08G6 "(1)"]
theorem isPerfect_of_cover_of_isTerminal
    (K : ModuleDerived.{w} X) (U : X) (hU : IsTerminal U)
    (hcover : ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow,
      HasStrictlyPerfectModel K I.Y) :
    K.IsPerfect := sorry

end RingedSite.DerivedCategory

namespace SheafOfModules.CochainComplex.OriginalCoefficients

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance localModelSheafify : HasSheafify J AddCommGrpCat.{w} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak J

local instance localModelSliceSheafify (U : C) :
    HasSheafify (J.over U) AddCommGrpCat.{w} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak (J.over U)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] SheafOfModules.CochainComplex.restrictionToOver_additive

local instance localModelRestrictionFiniteColimits (U : C) :
    PreservesFiniteColimits (SheafOfModules.Localization.restriction R U :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over U)) :=
  SheafOfModules.Localization.restriction_preservesFiniteColimits_of_sheafification R U

set_option backward.isDefEq.respectTransparency false in
/-- A strict model of a derived object gives strict quasi-isomorphic models of every
complex representative after a cover, in the original coefficient universe. The chain maps
represent the supplied derived morphism, through the canonical restriction comparison. -/
theorem IsStrictlyPerfect.locally_quasiIso_of_isIso
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) [IsIso α] (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      SheafOfModules.CochainComplex.IsStrictlyPerfect ((restrictionToOver R I.Y).obj E) ∧
        ∃ β : (restrictionToOver R I.Y).obj E ⟶ (restrictionToOver R I.Y).obj F,
          QuasiIso β := by
  obtain ⟨T, hT⟩ := IsStrictlyPerfect.locallyRepresentedAt hE α U
  refine ⟨T, fun I ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hT I
  let H : SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over I.Y) :=
    SheafOfModules.Localization.restriction R I.Y
  let e := H.mapDerivedCategoryFactors
  haveI : IsIso (DerivedCategory.Q.map β) := by
    exact IsIso.of_isIso_fac_left hβ.w.symm
  refine ⟨?_, β, (DerivedCategory.isIso_Q_map_iff_quasiIso _ β).mp inferInstance⟩
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro j
    obtain ⟨K, hK, ⟨r⟩⟩ :=
      (SheafOfModules.finiteFreeRetractModuleProperty_iff (E.X j)).mp
        (hE.term_retractClosure j)
    letI := hK
    let eK := SheafOfModules.mapFreeIso H K (Iso.refl _)
    exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
      ((r.map H).trans (Retract.ofIso eK.symm))

end SheafOfModules.CochainComplex.OriginalCoefficients
