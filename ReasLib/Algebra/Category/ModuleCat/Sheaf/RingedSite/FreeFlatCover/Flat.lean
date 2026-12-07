module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Construction
import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.DirectSum
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.RingTheory.Flat.CategoryTheory
import ReasLib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness of the canonical free cover

The summands `j_{U!} O_U` are flat, hence so is their coproduct. This leaf packages the
functorial free cover as a `FlatPresentation` and installs the resulting enough-flat-objects
instance. As in `FreeFlatCover.Construction`, the common universe is `max u v w`; existence of
the localization left adjoints is exposed as the precise reusable hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FreeFlatCover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v w} AddCommGrpCat.{max u v w})]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable {O : Sheaf J CommRingCat.{max u v w}}
variable [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)]

omit [HasSheafify J AddCommGrpCat.{max u v w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)] in
private theorem flat_of_flat_sections
    (P : PresheafOfModules.{max u v w} (ringSheaf J O).obj)
    (hflat : ∀ V : Cᵒᵖ, Module.Flat (O.obj.obj V) (P.obj V)) :
    MonoidalCategory.IsFlat P := by
  letI : PreservesFiniteLimits (tensorRight P) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun V ↦ by
      letI := hflat V
      exact isLimitOfPreserves (tensorRight (show ModuleCat (O.obj.obj V) from P.obj V))
        (isLimitOfPreserves (PresheafOfModules.evaluation _ V) hc))⟩⟩⟩⟩
  refine ⟨?_, ?_⟩
  · exact (inferInstance : PreservesFiniteLimits (tensorRight P))
  · exact (show PreservesFiniteColimits (tensorRight P) from
      ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
        (fun V ↦ isColimitOfPreserves
          (tensorRight (show ModuleCat (O.obj.obj V) from P.obj V))
          (isColimitOfPreserves (PresheafOfModules.evaluation _ V) hc))⟩⟩⟩⟩)

omit [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)] in
private theorem flat_sheafification
    (P : PresheafOfModules.{max u v w} (ringSheaf J O).obj)
    [MonoidalCategory.IsFlat P] :
    MonoidalCategory.IsFlat
      ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj P) := by
  let L := PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)
  let R := SheafOfModules.forget (ringSheaf J O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : PreservesFiniteLimits (R ⋙ tensorRight P) := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits ((R ⋙ tensorRight P) ⋙ L) := comp_preservesFiniteLimits _ _
  let counitIso := adj.counitIsoOfRFullyFaithful
    ((SheafOfModules.fullyFaithfulForget (ringSheaf J O)).comp
      ((Functor.FullyFaithful.id _).ofIso
        (PresheafOfModules.Restriction.idIso (ringSheaf J O).obj)))
  let e : tensorRight (L.obj P) ≅ (R ⋙ tensorRight P) ⋙ L :=
    (tensorRight (L.obj P)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight counitIso.symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L P) ≪≫
      (Functor.associator R (tensorRight P) L).symm
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance : PreservesFiniteColimits (tensorRight (L.obj P)))

omit [HasSheafify J AddCommGrpCat.{max u v w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)] in
private theorem freeSections_flat (U : C) (V : Cᵒᵖ) :
    Module.Flat (O.obj.obj V)
      (((SheafOfModules.Localization.lowerShriekPresheafDirectSum.{u, v, max u v w, max u v w} (ringSheaf J O) U).obj
        (SheafOfModules.unit ((ringSheaf J O).over U))).obj V) := by
  classical
  change Module.Flat (O.obj.obj V)
    (∐ (fun _ : V.unop ⟶ U ↦ ModuleCat.of (O.obj.obj V) (O.obj.obj V)) :
      ModuleCat.{max u v w} (O.obj.obj V))
  exact Module.Flat.of_linearEquiv
    (ModuleCat.coprodIsoDirectSum.{max u v w, v, max u v w}
      (fun _ : V.unop ⟶ U ↦ ModuleCat.of (O.obj.obj V) (O.obj.obj V))).toLinearEquiv

/-- Every localized structure-module summand in the canonical cover is flat. -/
theorem summand_isFlat
    (M : ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O)
    (i : Index M) :
    MonoidalCategory.IsFlat (summand M i) := by
  let P := (SheafOfModules.Localization.lowerShriekPresheafDirectSum.{u, v, max u v w, max u v w}
    (ringSheaf J O) i.1).obj (SheafOfModules.unit ((ringSheaf J O).over i.1))
  letI : MonoidalCategory.IsFlat P :=
    flat_of_flat_sections P (fun V ↦ freeSections_flat i.1 V)
  have h := flat_sheafification P
  exact h.ofIso ((Adjunction.leftAdjointUniq
    (SheafOfModules.Localization.lowerShriekDirectSumAdjunction.{u, v, max u v w, max u v w} (ringSheaf J O) i.1)
    (SheafOfModules.Localization.lowerShriekRestrictionAdj.{u, v, max u v w, max u v w} (ringSheaf J O) i.1)).app
      (SheafOfModules.unit ((ringSheaf J O).over i.1)))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical free object is flat. -/
@[stacks 01DQ "canonical flat replacement", instance]
theorem obj_isFlat
    (M : ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O) :
    MonoidalCategory.IsFlat (obj M) := by
  classical
  let P (i : Index M) := (SheafOfModules.Localization.lowerShriekPresheafDirectSum.{u, v, max u v w, max u v w}
    (ringSheaf J O) i.1).obj (SheafOfModules.unit ((ringSheaf J O).over i.1))
  let S := ∐ P
  letI : MonoidalCategory.IsFlat S := flat_of_flat_sections S (fun V ↦ by
    letI : ∀ i : Index M, Module.Flat (O.obj.obj V) ((P i).obj V) :=
      fun i ↦ freeSections_flat i.1 V
    letI : Module.Flat (O.obj.obj V) (DirectSum (Index M) (fun i ↦ (P i).obj V)) :=
      Module.Flat.directSum_iff.mpr (fun i ↦ freeSections_flat i.1 V)
    exact Module.Flat.of_linearEquiv
      ((PreservesCoproduct.iso (PresheafOfModules.evaluation (ringSheaf J O).obj V) P) ≪≫
        ModuleCat.coprodIsoDirectSum.{max u v w, max u v w, max u v w} (fun i : Index M ↦ (P i).obj V)).toLinearEquiv)
  have h := flat_sheafification S
  exact h.ofIso ((PreservesCoproduct.iso
    (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)) P) ≪≫
    Sigma.mapIso (fun i ↦ (Adjunction.leftAdjointUniq
      (SheafOfModules.Localization.lowerShriekDirectSumAdjunction.{u, v, max u v w, max u v w} (ringSheaf J O) i.1)
      (SheafOfModules.Localization.lowerShriekRestrictionAdj.{u, v, max u v w, max u v w} (ringSheaf J O) i.1)).app
        (SheafOfModules.unit ((ringSheaf J O).over i.1))))

/-- The canonical coproduct and its evaluation map give a flat presentation of `M`. -/
@[stacks 01DQ "canonical flat presentation"]
noncomputable def presentation
    (M : ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O) :
    FlatPresentation M where
  source := obj M
  isFlat := obj_isFlat M
  map := πApp M
  epi_map := epi_πApp M

/-- The source of the canonical flat presentation is the canonical free flat object. -/
@[simp]
theorem presentation_source
    (M : ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O) :
    (presentation M).source = obj M := sorry

/-- The map of the canonical flat presentation is the canonical free flat cover. -/
@[simp]
theorem presentation_map
    (M : ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O) :
    (presentation M).map = πApp M := sorry

/-- Module sheaves on a ringed site have enough flat objects. -/
@[stacks 01DQ "enough flat module sheaves"]
noncomputable instance enoughFlatObjects
    (O : Sheaf J CommRingCat.{max u v w})
    [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)] :
  EnoughFlatObjects
    (ringedSiteModuleCategory.{u, v, max u v w, max u v w} J O) where
  presentation M := ⟨presentation M⟩

end SheafOfModules.RingedSite.FreeFlatCover
