module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Support of derived modules on ringed spaces

Support for a derived module means that every cohomology sheaf is supported on the specified
subset. This is the ringed-space specialization of `DerivedCategory.cohomologyIn`.
-/

open AlgebraicGeometry
open CategoryTheory
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/-- Derived `𝒪_X`-modules whose cohomology sheaves are all supported on `T`. -/
@[stacks 06UQ "derived module support"]
abbrev supportedOn (T : Set X) : ObjectProperty (ModuleDerived X) :=
  DerivedCategory.cohomologyIn (RingedSpace.moduleSupportedOn T)

/-- A derived `𝒪_X`-module is supported on `T` when each of its cohomology sheaves is. -/
abbrev IsSupportedOn (K : ModuleDerived X) (T : Set X) : Prop :=
  supportedOn T K

/-- The full subcategory of derived `𝒪_X`-modules supported on `T`. -/
@[stacks 0AEF "supported derived module subcategory"]
abbrev SupportedOn (T : Set X) :=
  (supportedOn T).FullSubcategory

namespace SupportedOn

/-- The inclusion of derived `𝒪_X`-modules supported on `T` into all derived modules. -/
@[stacks 0AEF "inclusion of supported derived modules"]
abbrev inclusion (T : Set X) : SupportedOn T ⥤ ModuleDerived X :=
  (supportedOn T).ι

end SupportedOn

/-- The derived support condition is the corresponding degreewise cohomology condition. -/
@[simp, stacks 06UQ "derived module support membership"]
theorem isSupportedOn_iff (K : ModuleDerived X) (T : Set X) :
    IsSupportedOn K T ↔
      ∀ i : ℤ, RingedSpace.moduleSupportedOn T
        ((DerivedCategory.homologyFunctor X.Modules i).obj K) := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- A derived module vanishes on any open disjoint from the support of all its
cohomology sheaves. The support bound need not be closed. -/
theorem IsSupportedOn.restriction_isZero {K : ModuleDerived X} {T : Set X}
    (hK : IsSupportedOn K T) (V : TopologicalSpace.Opens X.carrier)
    (hV : ∀ x ∈ V, x ∉ T) :
    Limits.IsZero ((moduleRestrictionToOpenDerived X V).obj K) := by
  let L := (moduleRestrictionToOpenDerived X V).obj K
  have hH (q : ℤ) : Limits.IsZero ((DerivedCategory.homologyFunctor _ q).obj L) := by
    let M := (DerivedCategory.homologyFunctor X.Modules q).obj K
    let N := (RingedSpace.moduleRestrictionToOpen X V).obj M
    have hmemb (x : V) : x ∈ RingedSpace.moduleSupport N ↔
        x.1 ∈ RingedSpace.moduleSupport M := by
      letI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X V
      let G := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
      let S := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of V) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
      let e := TopCat.Sheaf.stalkPullbackIso V.inclusion' G x ≪≫
        S.mapIso ((V.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app G) ≪≫
          S.mapIso ((RingedSpace.OpenSubspace.restrictionToSheafIso X V).app M).symm
      rw [SheafOfModules.mem_support_iff, SheafOfModules.mem_support_iff]
      exact not_congr ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩
    have hN : Limits.IsZero N := by
      apply (RingedSpace.isZero_iff_stalkModuleCat_isZero N).mpr
      intro x
      apply ModuleCat.isZero_iff_subsingleton.mpr
      have hz (m : RingedSpace.stalkModuleCat N x) : m = 0 := by
        by_contra hm
        have hx : x ∈ RingedSpace.moduleSupport N :=
          (RingedSpace.mem_moduleSupport_iff N x).mpr ⟨m, hm⟩
        exact hV x.1 x.2 ((isSupportedOn_iff K T).mp hK q ((hmemb x).mp hx))
      exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
    exact hN.of_iso ((RingedSpace.OpenSubspace.Restriction.exact X V).homologyIso K q)
  haveI : IsIso (0 : L ⟶ 0) := by
    apply (DerivedCategory.isIso_iff (openSubspaceModuleCategory X V) _).mpr
    intro q
    exact (hH q).isIso
      ((DerivedCategory.homologyFunctor _ q).map_isZero (Limits.isZero_zero _)) _
  exact (Limits.isZero_zero _).of_iso (asIso (0 : L ⟶ 0))

end AlgebraicGeometry.RingedSpace.ModuleDerived
