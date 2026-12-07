module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Compact
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CompactDescent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Compact and perfect quasicoherent complexes

Compact objects in the derived category of quasicoherent modules on a
quasi-compact and quasi-separated scheme are characterized by perfectness.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- A compact object of the derived category of quasicoherent modules on a quasi-compact and
quasi-separated scheme has a perfect underlying derived module. -/
theorem isPerfect_of_isCompactObject {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    {E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)}
    (hE : IsCompactObject E) : RingedSpace.ModuleDerived.IsPerfect E.obj := by
  let U := X.affineOpenCover
  have hU : Scheme.FpqcCovering (fun i : U.I₀ ↦ Over.mk (U.f i)) := by
    change Presieve.ofArrows (fun i : U.I₀ ↦ Spec (U.X i)) U.f ∈
      Scheme.fpqcPrecoverage X
    exact Scheme.zariskiPrecoverage_le_fpqcPrecoverage X U.openCover.mem₀
  apply (Scheme.ModuleDerived.isPerfect_iff_fpqcCovering _ hU E.obj).mpr
  intro i
  exact isPerfect_of_isCompactObject_spec (U.X i)
    (isCompactObject_pullback (U.f i) E hE)

/-- An object of the derived category of quasicoherent modules on a quasi-compact and
quasi-separated scheme is compact if and only if its underlying derived module is perfect. -/
theorem isCompactObject_iff_isPerfect {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    IsCompactObject E ↔ RingedSpace.ModuleDerived.IsPerfect E.obj :=
  ⟨isPerfect_of_isCompactObject, isCompactObject_of_isPerfect⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
