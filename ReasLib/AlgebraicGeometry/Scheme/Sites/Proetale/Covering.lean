module

public import Mathlib.AlgebraicGeometry.Sites.Proetale

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Proetale

/-- Compatibility alias for mathlib's inclusion of the étale precoverage
in the pro-étale precoverage. -/
alias etalePrecoverage_le_proetalePrecoverage :=
  AlgebraicGeometry.Scheme.etalePrecoverage_le_proetalePrecoverage

/-- The Zariski precoverage is contained in the pro-étale precoverage. -/
theorem zariskiPrecoverage_le_proetalePrecoverage :
    AlgebraicGeometry.Scheme.zariskiPrecoverage.{u} ≤
      AlgebraicGeometry.Scheme.proetalePrecoverage.{u} := by
  refine le_trans ?_ AlgebraicGeometry.Scheme.etalePrecoverage_le_proetalePrecoverage
  apply AlgebraicGeometry.Scheme.precoverage_mono
  intro X Y f hf
  infer_instance

end AlgebraicGeometry.Scheme.Proetale
