module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction.Regular
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalSectionMul.Unit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally principal regular ideal sheaves

A principal chart identifies the restriction of an ideal sheaf with the structure module so that
the ideal inclusion becomes multiplication by one local section.  The corresponding property is
equivalent to finite local freeness of rank one; tensor invertibility is then supplied by the
canonical rank-one instance.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped ModuleRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

/-- A principal chart for an ideal sheaf on `U` consists of a trivialization
`𝒪_X|U ≅ I|U` and a generator whose multiplication action is the ideal inclusion under that
trivialization. -/
@[stacks 0GT4 "principal chart"]
structure Chart
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    (U : Opens X) where
  /-- The local trivialization, oriented from the structure module to the ideal. -/
  trivialization :
    SheafOfModules.over
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U ≅
      SheafOfModules.over I U
  /-- The local section generating the ideal on the chart. -/
  generator : X.presheaf.obj (op U)
  /-- Under the trivialization, the ideal inclusion is multiplication by the generator. -/
  hom_comp_arrow :
    trivialization.hom ≫ (I.arrow |_ U) =
      SheafOfModules.sectionAction X.sheaf
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U generator

namespace Chart

/-- Multiplication by the generator of a principal chart on a module sheaf. -/
@[stacks 0GT4 "principal-chart action"]
noncomputable def action
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) (M : X.Modules) :
    SheafOfModules.over M U ⟶ SheafOfModules.over M U :=
  SheafOfModules.sectionAction X.sheaf M U c.generator

/-- The chart equation in the reverse orientation: the inverse trivialization followed by
multiplication by the generator is the restricted ideal inclusion. -/
@[reassoc]
theorem inv_comp_action_eq_arrow
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) :
    c.trivialization.inv ≫
        c.action (SheafOfModules.unit X.ringCatSheaf : X.Modules) =
      I.arrow |_ U := by
  change c.trivialization.inv ≫
    SheafOfModules.sectionAction X.sheaf
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) U c.generator = _
  rw [← c.hom_comp_arrow, ← Category.assoc, c.trivialization.inv_hom_id,
    Category.id_comp]

/-- The equation needed to construct a principal chart from a trivialization oriented from the
ideal sheaf to the structure module. -/
theorem idealTrivialization_inv_comp_arrow
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X}
    (e : SheafOfModules.over I U ≅
      SheafOfModules.over
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U)
    (s : X.presheaf.obj (op U))
    (h : e.hom ≫
      SheafOfModules.sectionAction X.sheaf
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U s = I.arrow |_ U) :
    e.inv ≫ (I.arrow |_ U) =
      SheafOfModules.sectionAction X.sheaf
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U s := by
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- Construct a principal chart from a trivialization oriented as `I|U ≅ 𝒪_X|U`.
This is the symmetric constructor for source material using the opposite convention. -/
@[stacks 0GT4 "reverse-oriented principal chart"]
def ofIdealTrivialization
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X}
    (e : SheafOfModules.over I U ≅
      SheafOfModules.over
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U)
    (s : X.presheaf.obj (op U))
    (h : e.hom ≫
      SheafOfModules.sectionAction X.sheaf
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) U s = I.arrow |_ U) :
    Chart I U where
  trivialization := e.symm
  generator := s
  hom_comp_arrow := idealTrivialization_inv_comp_arrow e s h

/-- The chart equation expressed through the bundled multiplication action. -/
@[reassoc]
theorem hom_comp_arrow_eq_action
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) :
    c.trivialization.hom ≫ (I.arrow |_ U) =
      c.action (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  c.hom_comp_arrow

/-- Multiplication by the generator of a principal chart is monomorphic. -/
@[stacks 0GT4 "regular principal generator", instance]
instance action_mono
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) :
    Mono (c.action (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  letI : Mono (I.arrow |_ U) := by
    constructor
    intro N a b h
    ext V t
    apply SheafOfModules.Subobject.inclusionApp_injective I (op V.unop.left)
    exact congrArg (fun z ↦ z.val.app V t) h
  rw [← c.hom_comp_arrow_eq_action]
  infer_instance

/-- On every subopen of a principal chart, the ideal inclusion is multiplication by the
restricted generator after applying the given inverse trivialization. -/
theorem arrow_app_eq_generator_mul
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) {W : Opens X} (j : W ⟶ U)
    (t : (I : X.Modules).val.obj (op W)) :
    I.arrow.val.app (op W) t = X.presheaf.map j.op c.generator *
      (show X.presheaf.obj (op W) from
        c.trivialization.inv.val.app (op (Over.mk j)) t) := by
  have h := congrArg (fun z ↦ z.val.app (op (Over.mk j)) t)
    c.inv_comp_action_eq_arrow
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The given trivialization sends the unit section to a lift of the generator. -/
theorem arrow_app_trivialization_hom_one
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) {W : Opens X} (j : W ⟶ U) :
    I.arrow.val.app (op W) (c.trivialization.hom.val.app (op (Over.mk j)) (1 : X.presheaf.obj (op W))) =
      X.presheaf.map j.op c.generator := by
  have h := congrArg (fun z ↦ z.val.app (op (Over.mk j)) (1 : X.presheaf.obj (op W))) c.hom_comp_arrow
  change I.arrow.val.app (op W)
      (c.trivialization.hom.val.app (op (Over.mk j)) (1 : X.presheaf.obj (op W))) =
    X.presheaf.map j.op c.generator * 1 at h
  simpa only [mul_one] using h

set_option backward.isDefEq.respectTransparency false in
/-- Compute the underlying stalk-image map using the actual additive stalk map and the
colimit comparison, without an admitted stalk-image calculation rule. -/
private theorem toRing_germ_eq {F : X.Modules}
    (f : F ⟶ SheafOfModules.unit X.ringCatSheaf) (x : X)
    (W : Opens X) (hx : x ∈ W) (t : F.val.obj (op W)) :
    ModuleStalkImage.toRing f x (TopCat.Presheaf.germ F.val.presheaf W x hx t) =
      X.presheaf.germ W x hx (f.val.app (op W) t) := by
  change SheafOfModules.unitStalkToRingStalk X.sheaf x
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)
      (TopCat.Presheaf.germ F.val.presheaf W x hx t)) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact congrArg (fun z ↦ z (f.val.app (op W) t))
    (CategoryTheory.ι_preservesColimitIso_inv
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨W, hx⟩))

/-- At a point of a principal chart, the stalk ideal is generated by the germ of the chart
generator. -/
@[stacks 0GT4 "stalk ideal on a principal chart"]
theorem stalkIdeal_eq_span
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) (x : X) (hx : x ∈ U) :
    idealSheafStalkIdeal I x =
      Ideal.span {X.presheaf.germ U x hx c.generator} := by
  apply le_antisymm
  · rintro r ⟨t, rfl⟩
    obtain ⟨W, hWU, hxW, t, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (I : X.Modules).val.presheaf t hx
    rw [toRing_germ_eq]
    rw [c.arrow_app_eq_generator_mul (homOfLE hWU) t, map_mul,
      TopCat.Presheaf.germ_res_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    rintro r (rfl : r = _)
    refine ⟨TopCat.Presheaf.germ (I : X.Modules).val.presheaf U x hx
      (c.trivialization.hom.val.app (op (Over.mk (𝟙 U))) (1 : X.presheaf.obj (op U))), ?_⟩
    rw [toRing_germ_eq, c.arrow_app_trivialization_hom_one]
    change (X.presheaf.germ U x hx) (X.presheaf.map (𝟙 _) c.generator) = _
    rw [CategoryTheory.Functor.map_id]
    rfl

/-- On a principal chart, the ideal of sections is generated by the chart generator. -/
@[stacks 0GT4 "section ideal on a principal chart"]
theorem sections_eq_span
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) :
    SheafOfModules.RingedSite.IdealSheaf.sections I (op U) =
      Ideal.span {c.generator} := by
  apply le_antisymm
  · rintro r ⟨t, rfl⟩
    rw [c.arrow_app_eq_generator_mul (𝟙 U) t]
    simp only [op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    rintro r (rfl : r = _)
    refine ⟨c.trivialization.hom.val.app (op (Over.mk (𝟙 U))) (1 : X.presheaf.obj (op U)), ?_⟩
    change I.arrow.val.app (op U) _ = _
    rw [c.arrow_app_trivialization_hom_one]
    change X.presheaf.map (𝟙 _) c.generator = _
    rw [CategoryTheory.Functor.map_id]
    rfl

/-- The generator of a principal chart belongs to the corresponding ideal of sections. -/
@[stacks 0GT4 "principal-chart generator membership"]
theorem generator_mem_sections
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) :
    c.generator ∈ SheafOfModules.RingedSite.IdealSheaf.sections I (op U) := by
  rw [c.sections_eq_span]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The germ of a principal-chart generator acts regularly on the stalk of the structure
module. -/
@[stacks 0GT4 "regular germ of a principal generator"]
theorem germ_isRegular
    {I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)}
    {U : Opens X} (c : Chart I U) (x : X) (hx : x ∈ U) :
    IsSMulRegular
      (stalkModuleCat (SheafOfModules.unit X.ringCatSheaf : X.Modules) x)
      (X.presheaf.germ U x hx c.generator) :=
  (sectionAction_mono_iff _ U c.generator).mp c.action_mono x hx

end Chart

/-- Situation 20.55.2 (0GT4): an ideal sheaf is locally principal regular when every point has
a neighborhood carrying a principal chart. -/
@[stacks 0GT4]
class IsRegularPrincipal
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)) : Prop where
  /-- A principal chart exists on a neighborhood of every point. -/
  chart (x : X) : ∃ U : Opens X, x ∈ U ∧ Nonempty (Chart I U)

namespace IsRegularPrincipal

/-- A locally principal regular ideal sheaf is finite locally free of rank one.  This canonical
fact is available to typeclass search. -/
@[stacks 0GT3 "(1), rank one", instance]
instance rankOne
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    [IsRegularPrincipal I] :
    SheafOfModules.IsFiniteLocallyFreeOfRank 1 (I : X.Modules) := by
  apply (SheafOfModules.IsFiniteLocallyFreeOfRank.iff_exists_neighborhood 1
    (I : X.Modules)).mpr
  intro x
  obtain ⟨U, hx, ⟨c⟩⟩ := IsRegularPrincipal.chart (I := I) x
  exact ⟨U, hx, ⟨c.trivialization.symm ≪≫
    (Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦
      SheafOfModules.unit (X.ringCatSheaf.over U))).symm⟩⟩

/-- A rank-one ideal subsheaf of the structure module is locally principal regular. -/
@[stacks 0GT3 "rank-one characterization, converse"]
theorem ofRankOne
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    [SheafOfModules.IsFiniteLocallyFreeOfRank 1 (I : X.Modules)] :
    IsRegularPrincipal I := by
  constructor
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.exists_neighborhood 1 (I : X.Modules) x
  let e' : SheafOfModules.over I U ≅
      SheafOfModules.over (SheafOfModules.unit X.ringCatSheaf : X.Modules) U :=
    e ≪≫ Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦
      SheafOfModules.unit (X.ringCatSheaf.over U))
  let f := e'.inv ≫ (I.arrow |_ U)
  exact ⟨U, hx, ⟨{
    trivialization := e'.symm
    generator := SheafOfModules.RingedSite.sectionActionUnitInv X.sheaf U f
    hom_comp_arrow :=
      (SheafOfModules.RingedSite.sectionAction_actionUnitInv X.sheaf U f).symm }⟩⟩

/-- Lemma 20.55.1 (0GT3) (1): a locally principal regular ideal sheaf is tensor-invertible.
The underlying instance is the canonical rank-one instance. -/
@[stacks 0GT3 "(1), invertible"]
theorem isInvertible
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    [IsRegularPrincipal I] :
    CategoryTheory.MonoidalCategory.isInvertibleObject (I : X.Modules) := by
  infer_instance

/-- Lemma 20.55.1 (0GT3) (2): when all structure-sheaf stalks are local rings, every
tensor-invertible ideal sheaf is locally principal regular. -/
@[stacks 0GT3 "(2)"]
theorem ofIsInvertible
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    [CategoryTheory.MonoidalCategory.isInvertibleObject (I : X.Modules)]
    (hlocal : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    IsRegularPrincipal I := by
  letI := RingedSpace.rankOne_of_isInvertible (I : X.Modules) hlocal
  exact ofRankOne I

end IsRegularPrincipal

/-- An ideal subsheaf of the structure module is locally principal regular exactly when its
underlying module sheaf is finite locally free of rank one. -/
@[stacks 0GT3 "rank-one characterization"]
theorem isRegularPrincipal_iff_rankOne
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :
    IsRegularPrincipal I ↔
      SheafOfModules.IsFiniteLocallyFreeOfRank 1 (I : X.Modules) := by
  constructor
  · intro h
    letI := h
    exact IsRegularPrincipal.rankOne I
  · intro h
    letI := h
    exact IsRegularPrincipal.ofRankOne I

/-- When all structure-sheaf stalks are local rings, an ideal sheaf is locally principal regular
exactly when its underlying module sheaf is tensor-invertible. -/
@[stacks 0GT3 "equivalence"]
theorem isRegularPrincipal_iff_isInvertible
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    (hlocal : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    IsRegularPrincipal I ↔
      CategoryTheory.MonoidalCategory.isInvertibleObject (I : X.Modules) := by
  constructor
  · intro h
    letI := h
    exact IsRegularPrincipal.isInvertible I
  · intro h
    letI := h
    exact IsRegularPrincipal.ofIsInvertible I hlocal

end AlgebraicGeometry.RingedSpace.IdealSheaf
