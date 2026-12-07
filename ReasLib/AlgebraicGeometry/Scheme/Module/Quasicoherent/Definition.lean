module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

universe u

@[expose] public section

open AlgebraicGeometry

namespace SheafOfModules

/-- Compatibility alias for `SheafOfModules.IsQuasicoherent` on scheme modules.
Use `F.IsQuasicoherent` directly. -/
@[deprecated IsQuasicoherent (since := "2026-11-14")]
abbrev isQuasicoherentModule {X : Scheme.{u}} (F : X.Modules) : Prop := F.IsQuasicoherent

end SheafOfModules
