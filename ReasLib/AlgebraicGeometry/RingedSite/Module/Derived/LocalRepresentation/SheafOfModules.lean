module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local representatives in the original coefficient universe

This file is the presentation-level leaf for a sheaf of rings `R` on a site `(C, J)`.  The
namespace `OriginalCoefficients` allows a coefficient universe independent of both site
universes. The original max-universe interface is retained as a specialization. Neither
interface exposes a `UnivLE` hypothesis: all module categories and restrictions are the canonical
`SheafOfModules` categories attached to `R` and `R.over U`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open RingedSite
open RingedSite.Hom

attribute [local instance] SheafOfModules.CochainComplex.restrictionToOver_additive

noncomputable section

universe u v w

namespace SheafOfModules.CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{max u v}}
-- This certificate is established before the optional section hypotheses below, so the
-- existing max-universe predicates retain their assumption-free public types.
local instance maxRestrictionFiniteColimits (U : C) :
    PreservesFiniteColimits (SheafOfModules.Localization.restriction R U :
      SheafOfModules.{max u v} R ⥤ _) :=
  SheafOfModules.Localization.restriction_preservesFiniteColimits_of_sheafification R U

/-- A derived morphism is represented on `U` by a chain map after the canonical exact
restriction to the slice over `U`, using the proved sheafification-based exactness certificate. -/
def IsRepresentedOn
    (E F : _root_.CochainComplex (SheafOfModules.{max u v} R) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) : Prop :=
  ∃ β : (restrictionToOver R U).obj E ⟶ (restrictionToOver R U).obj F,
    CommSq ((SheafOfModules.Localization.restriction R U).mapDerivedCategory.map α)
      ((SheafOfModules.Localization.restriction R U).mapDerivedCategoryFactors.hom.app E)
      ((SheafOfModules.Localization.restriction R U).mapDerivedCategoryFactors.hom.app F)
      (DerivedCategory.Q.map β)

/-- Cover-wise representation in the original coefficient universe. -/
def IsLocallyRepresentedAt
    (E F : _root_.CochainComplex (SheafOfModules.{max u v} R) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) : Prop :=
  ∃ T : J.Cover U, ∀ I : T.Arrow, IsRepresentedOn E F α I.Y

variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

set_option backward.isDefEq.respectTransparency false

namespace IsStrictlyPerfect

omit [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- 08FR(1): a right-hand quasi-isomorphism roof becomes a chain-map representative
on a cover, with the specified derived-restriction comparison square. -/
theorem locallyRepresentedAt
    {E F : _root_.CochainComplex (SheafOfModules.{max u v} R) ℤ}
    (hE : IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) :
    IsLocallyRepresentedAt E F α U := by
  obtain ⟨G, g, s, hs, hα⟩ := DerivedCategory.left_fac α
  letI := hs
  haveI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨T, hT⟩ := Lift.at_of_quasiIso hE g s U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, ⟨hβ⟩⟩ := hT I
  refine ⟨β, ?_⟩
  let H := SheafOfModules.Localization.restriction R I.Y
  let L := H.mapHomologicalComplex (up ℤ)
  let D := H.mapDerivedCategory
  let e := H.mapDerivedCategoryFactors
  have hg := H.mapDerivedCategoryFactors_hom_naturality g
  have hsq := H.mapDerivedCategoryFactors_hom_naturality s
  have hh : DerivedCategory.Q.map (L.map g) =
      DerivedCategory.Q.map β ≫ DerivedCategory.Q.map (L.map s) := by
    rw [← DerivedCategory.Q.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy _ hβ
  have heq : D.map α ≫ e.hom.app F = e.hom.app E ≫ DerivedCategory.Q.map β := by
    haveI : QuasiIso (L.map s) := inferInstance
    apply (cancel_mono (DerivedCategory.Q.map (L.map s))).mp
    simp only [Category.assoc]
    rw [← hsq, ← Category.assoc, ← D.map_comp]
    have hαs : α ≫ DerivedCategory.Q.map s = DerivedCategory.Q.map g := by
      rw [hα, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hαs, hg, hh]
  exact ⟨heq⟩

omit [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- 08FR(2): zero in the derived category implies local null-homotopy.
The calculus of right fractions first kills the map after precomposition with a
quasi-isomorphism; local lifting of the identity then removes that denominator. -/
theorem locallyNullHomotopicAt
    {E F : _root_.CochainComplex (SheafOfModules.{max u v} R) ℤ}
    (hE : IsStrictlyPerfect E) (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α = 0) (U : C) :
    IsLocallyNullHomotopicAt α U := by
  let A := SheafOfModules.{max u v} R
  let q := HomotopyCategory.quotient A (up ℤ)
  have heq : DerivedCategory.Qh.map (q.map α) = DerivedCategory.Qh.map (q.map 0) := by
    let e := DerivedCategory.quotientCompQhIso A
    apply (cancel_mono (e.hom.app F)).mp
    calc
      _ = e.hom.app E ≫ DerivedCategory.Q.map α := e.hom.naturality α
      _ = e.hom.app E ≫ DerivedCategory.Q.map 0 := by rw [hα, Functor.map_zero]
      _ = _ := (e.hom.naturality 0).symm
  obtain ⟨G, t, ht, hkill⟩ :=
    (MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (up ℤ)) (q.map α) (q.map 0)).mp heq
  obtain ⟨G, rfl⟩ := HomotopyCategory.quotient_obj_surjective G
  obtain ⟨t, rfl⟩ := q.map_surjective t
  haveI : QuasiIso t := (HomotopyCategory.quotient_map_mem_quasiIso_iff t).mp ht
  have hk : Nonempty (Homotopy (t ≫ α) 0) := by
    apply (HomotopyCategory.quotient_map_eq_zero_iff _).mp
    simpa only [Functor.map_comp, Functor.map_zero, comp_zero] using hkill
  obtain ⟨T, hT⟩ := Lift.at_of_quasiIso hE (𝟙 E) t U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, ⟨hβ⟩⟩ := hT I
  obtain ⟨hkill⟩ := hk
  let H := overFunctor R I.Y
  letI : H.Additive := inferInstanceAs
    (SheafOfModules.pushforward (F := Over.forget I.Y) (𝟙 (R.over I.Y))).Additive
  have h₁ := hβ.compRight ((restrictionToOver R I.Y).map α)
  have h₂ := (H.mapHomotopy hkill).compLeft β
  refine ⟨?_⟩
  have hid := (restrictionToOver R I.Y).map_id E
  simpa only [hid, Category.id_comp, Functor.map_comp,
    Category.assoc, Functor.map_zero, comp_zero] using h₁.trans h₂

omit [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- Two chain representatives of the same derived morphism are homotopic on a cover. -/
theorem locallyHomotopicAt_of_Q_map_eq
    {E F : _root_.CochainComplex (SheafOfModules.{max u v} R) ℤ}
    (hE : IsStrictlyPerfect E) (α β : E ⟶ F)
    (hαβ : DerivedCategory.Q.map α = DerivedCategory.Q.map β) (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      Nonempty (Homotopy ((restrictionToOver R I.Y).map α)
        ((restrictionToOver R I.Y).map β)) := by
  have hz : DerivedCategory.Q.map (α - β) = 0 := by
    rw [Functor.map_sub, hαβ, sub_self]
  obtain ⟨T, hT⟩ := locallyNullHomotopicAt hE (α - β) hz U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨h⟩ := hT I
  letI := restrictionToOver_additive R I.Y
  have hh := h.add (Homotopy.refl ((restrictionToOver R I.Y).map β))
  refine ⟨?_⟩
  simpa only [Functor.map_sub, sub_add_cancel, zero_add] using hh

end IsStrictlyPerfect


namespace OriginalCoefficients

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance moduleSheafify : HasSheafify J AddCommGrpCat.{w} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak J

attribute [local instance] HasDerivedCategory.standard

section Representation

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance sliceSheafify (U : C) : HasSheafify (J.over U) AddCommGrpCat.{w} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak (J.over U)

local instance restrictionFiniteColimits (U : C) :
    PreservesFiniteColimits (SheafOfModules.Localization.restriction R U :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over U)) :=
  SheafOfModules.Localization.restriction_preservesFiniteColimits_of_sheafification R U

/-- Chain-map representation with the canonical derived restriction and its comparison
square, for coefficients in a universe independent of the site's universes. -/
def IsRepresentedOn
    (E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) : Prop :=
  ∃ β : (restrictionToOver R U).obj E ⟶ (restrictionToOver R U).obj F,
    CommSq ((SheafOfModules.Localization.restriction R U :
        SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over U)).mapDerivedCategory.map α)
      ((SheafOfModules.Localization.restriction R U :
        SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over U)).mapDerivedCategoryFactors.hom.app E)
      ((SheafOfModules.Localization.restriction R U :
        SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over U)).mapDerivedCategoryFactors.hom.app F)
      (DerivedCategory.Q.map β)

/-- Cover-wise representation without a universe bound on the site. -/
def IsLocallyRepresentedAt
    (E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) : Prop :=
  ∃ T : J.Cover U, ∀ I : T.Arrow, IsRepresentedOn E F α I.Y

namespace IsStrictlyPerfect

/-- 08FR(1): a right-hand quasi-isomorphism roof becomes a chain-map representative
on a cover, with the specified derived-restriction comparison square. -/
theorem locallyRepresentedAt
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (U : C) :
    IsLocallyRepresentedAt E F α U := by
  obtain ⟨G, g, s, hs, hα⟩ := DerivedCategory.left_fac α
  letI := hs
  haveI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨T, hT⟩ := SheafOfModules.CochainComplex.IsStrictlyPerfect.Lift.at_of_quasiIso hE g s U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, ⟨hβ⟩⟩ := hT I
  refine ⟨β, ?_⟩
  let H : SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over I.Y) :=
    SheafOfModules.Localization.restriction R I.Y
  let L := H.mapHomologicalComplex (up ℤ)
  let D := H.mapDerivedCategory
  let e := H.mapDerivedCategoryFactors
  have hg := H.mapDerivedCategoryFactors_hom_naturality g
  have hsq := H.mapDerivedCategoryFactors_hom_naturality s
  have hh : DerivedCategory.Q.map (L.map g) =
      DerivedCategory.Q.map β ≫ DerivedCategory.Q.map (L.map s) := by
    rw [← DerivedCategory.Q.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy _ hβ
  have heq : D.map α ≫ e.hom.app F = e.hom.app E ≫ DerivedCategory.Q.map β := by
    haveI : QuasiIso (L.map s) := inferInstance
    apply (cancel_mono (DerivedCategory.Q.map (L.map s))).mp
    simp only [Category.assoc]
    rw [← hsq, ← Category.assoc, ← D.map_comp]
    have hαs : α ≫ DerivedCategory.Q.map s = DerivedCategory.Q.map g := by
      rw [hα, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hαs, hg, hh]
  exact ⟨heq⟩

end IsStrictlyPerfect

end Representation

namespace IsStrictlyPerfect

/-- 08FR(2): zero in the derived category implies local null-homotopy.
The calculus of right fractions first kills the map after precomposition with a
quasi-isomorphism; local lifting of the identity then removes that denominator. -/
theorem locallyNullHomotopicAt
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : IsStrictlyPerfect E) (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α = 0) (U : C) :
    IsLocallyNullHomotopicAt α U := by
  let A := SheafOfModules.{w} R
  let q := HomotopyCategory.quotient A (up ℤ)
  have heq : DerivedCategory.Qh.map (q.map α) = DerivedCategory.Qh.map (q.map 0) := by
    let e := DerivedCategory.quotientCompQhIso A
    apply (cancel_mono (e.hom.app F)).mp
    calc
      _ = e.hom.app E ≫ DerivedCategory.Q.map α := e.hom.naturality α
      _ = e.hom.app E ≫ DerivedCategory.Q.map 0 := by rw [hα, Functor.map_zero]
      _ = _ := (e.hom.naturality 0).symm
  obtain ⟨G, t, ht, hkill⟩ :=
    (MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (up ℤ)) (q.map α) (q.map 0)).mp heq
  obtain ⟨G, rfl⟩ := HomotopyCategory.quotient_obj_surjective G
  obtain ⟨t, rfl⟩ := q.map_surjective t
  haveI : QuasiIso t := (HomotopyCategory.quotient_map_mem_quasiIso_iff t).mp ht
  have hk : Nonempty (Homotopy (t ≫ α) 0) := by
    apply (HomotopyCategory.quotient_map_eq_zero_iff _).mp
    simpa only [Functor.map_comp, Functor.map_zero, comp_zero] using hkill
  obtain ⟨T, hT⟩ := SheafOfModules.CochainComplex.IsStrictlyPerfect.Lift.at_of_quasiIso hE (𝟙 E) t U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, ⟨hβ⟩⟩ := hT I
  obtain ⟨hkill⟩ := hk
  let H := overFunctor R I.Y
  letI : H.Additive := inferInstanceAs
    (SheafOfModules.pushforward (F := Over.forget I.Y) (𝟙 (R.over I.Y))).Additive
  have h₁ := hβ.compRight ((restrictionToOver R I.Y).map α)
  have h₂ := (H.mapHomotopy hkill).compLeft β
  refine ⟨?_⟩
  have hid := (restrictionToOver R I.Y).map_id E
  simpa only [hid, Category.id_comp, Functor.map_comp,
    Category.assoc, Functor.map_zero, comp_zero] using h₁.trans h₂

/-- Two chain representatives of the same derived morphism are homotopic on a cover. -/
theorem locallyHomotopicAt_of_Q_map_eq
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : IsStrictlyPerfect E) (α β : E ⟶ F)
    (hαβ : DerivedCategory.Q.map α = DerivedCategory.Q.map β) (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      Nonempty (Homotopy ((restrictionToOver R I.Y).map α)
        ((restrictionToOver R I.Y).map β)) := by
  have hz : DerivedCategory.Q.map (α - β) = 0 := by
    rw [Functor.map_sub, hαβ, sub_self]
  obtain ⟨T, hT⟩ := locallyNullHomotopicAt hE (α - β) hz U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨h⟩ := hT I
  letI := restrictionToOver_additive R I.Y
  have hh := h.add (Homotopy.refl ((restrictionToOver R I.Y).map β))
  refine ⟨?_⟩
  simpa only [Functor.map_sub, sub_add_cancel, zero_add] using hh

end IsStrictlyPerfect

end OriginalCoefficients

end SheafOfModules.CochainComplex

