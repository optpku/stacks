module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Existence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.FiniteSet
import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Morphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ample invertible modules and finite-morphism norms

This file owns descent of the existence of an ample invertible module along a finite morphism
admitting a norm.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- If a finite morphism admits an ordinary norm and its source has an ample invertible module,
then its target has an ample invertible module. This is the source-facing formulation of
Stacks, Lemma 31.17.4 (0BD0), whose norm data only consists of a multiplicative sheaf map,
the degree formula, and preservation of zero loci. -/
theorem hasAmpleInvertibleModule_target_of_ordinaryFiniteMorphismNorm
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] (d : ℕ)
    (hX : Scheme.Modules.HasAmpleInvertibleModule X)
    (hnorm : ∃ N : OrdinaryFiniteMorphismNorm π, IsOrdinaryFiniteMorphismNorm π d N) :
    Scheme.Modules.HasAmpleInvertibleModule Y := sorry

/-- The enhanced norm API implies the ordinary hypothesis used by the Stacks-facing theorem. -/
@[stacks 0BD0]
theorem hasAmpleInvertibleModule_target_of_finiteMorphismNorm
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] (d : ℕ)
    (hX : Scheme.Modules.HasAmpleInvertibleModule X)
    (hnorm : ∃ N : FiniteMorphismNorm π, IsFiniteMorphismNorm π d N) :
    Scheme.Modules.HasAmpleInvertibleModule Y := by
  apply hasAmpleInvertibleModule_target_of_ordinaryFiniteMorphismNorm π d hX
  obtain ⟨N, hN⟩ := hnorm
  exact ⟨N.toOrdinary, FiniteMorphismNorm.toOrdinary_isNorm (π := π) (d := d) N hN⟩

end AlgebraicGeometry.Scheme
