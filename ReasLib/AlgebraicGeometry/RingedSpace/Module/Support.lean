module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
public import Mathlib.Topology.Sheaves.Abelian

/-!
# Supports of module sheaves on ringed spaces

This file specializes the generic support API to the structure sheaf and module category of a
ringed space. The topological additive/ring support and arbitrary module-sheaf support owners are
imported from their neutral modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

section Support

/-- Support of an `𝒪_X`-module: points where the stalk is nonzero. -/
@[stacks 01AT "ringed-space module support"]
abbrev moduleSupport (ℱ : X.Modules) : Set X :=
  SheafOfModules.support ℱ

/-- A module sheaf is supported at a point exactly when its stalk has a nonzero element. -/
@[simp]
theorem mem_moduleSupport_iff (ℱ : X.Modules) (x : X) :
    x ∈ moduleSupport ℱ ↔ ∃ m : stalkModuleCat ℱ x, m ≠ 0 := sorry

/-- The object property of being supported on a subset `T`. -/
abbrev moduleSupportedOn (T : Set X) : ObjectProperty X.Modules :=
  SheafOfModules.supportedOn T

end Support

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to an open disjoint from the support of a module sheaf is zero. -/
theorem moduleSupportedOn_restriction_isZero {X : RingedSpace.{u}} {T : Set X}
    (M : X.Modules) (hM : moduleSupportedOn T M)
    (V : TopologicalSpace.Opens X.carrier) (hV : ∀ x ∈ V, x ∉ T) :
    Limits.IsZero ((moduleRestrictionToOpen X V).obj M) := by
  letI := OpenSubspace.preservesSheafificationForgetCommRing X V
  let G := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let N := (moduleRestrictionToOpen X V).obj M
  let F := SheafOfModules.toSheaf (ringCatSheaf (X.restrict V.isOpenEmbedding))
  have hz : Limits.IsZero (F.obj N) := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
    intro x
    let S := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of V) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let e := TopCat.Sheaf.stalkPullbackIso V.inclusion' G x ≪≫
      S.mapIso ((V.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app G) ≪≫
        S.mapIso ((OpenSubspace.restrictionToSheafIso X V).app M).symm
    have ho : Limits.IsZero ((TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).obj G) := by
      by_contra hn
      exact hV x.1 x.2 (hM ((SheafOfModules.mem_support_iff M x.1).mpr hn))
    exact ho.of_iso e.symm
  apply (Limits.IsZero.iff_id_eq_zero N).mpr
  apply F.map_injective
  simpa using hz.eq_of_src (F.map (𝟙 N)) (F.map 0)

end AlgebraicGeometry.RingedSpace
