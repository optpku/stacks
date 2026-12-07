module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Effective
public import ReasLib.AlgebraicGeometry.RelativeCycle.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.BaseChange

/-!
# Functoriality of relative cycles

Restriction, base change, flat pullback, and proper pushforward preserve
relativity and effectiveness of fibre-cycle families.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- Restriction to a morphism of open subschemes preserves relative fibre-cycle families. -/
theorem isRelative_restrict {X S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (U : X.Opens) (V : S.Opens)
    (φ : U.toScheme ⟶ V.toScheme) [LocallyOfFiniteType φ]
    (hφ : φ ≫ V.ι = U.ι ≫ f) :
    IsRelative (restrict U V φ hφ α) := sorry

/-- Flat pullback along a morphism of relative dimension `e` sends relative
`r`-cycle families to relative `(r + e)`-cycle families. -/
theorem isRelative_flatPullback {X' X S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (p : X' ⟶ X) (e : ℕ)
    [Flat p] [Scheme.Hom.RelativeDimension p e] :
    IsRelative (flatPullback p e α) := sorry

/-- Proper pushforward over a common base preserves relative `r`-cycle families. -/
theorem isRelative_properPushforward {X Y S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (pY : Y ⟶ S)
    [LocallyOfFiniteType pY] (h : X ⟶ Y) [IsProper h] (hc : h ≫ pY = f) :
    IsRelative (pushforward pY h hc α) := sorry

/-- Restriction preserves effectiveness of relative fibre-cycle families. -/
theorem isEffective_restrict {X S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (h_eff : IsEffective α)
    (U : X.Opens) (V : S.Opens) (φ : U.toScheme ⟶ V.toScheme)
    (hφ : φ ≫ V.ι = U.ι ≫ f) :
    @IsEffective _ _ φ (locallyOfFiniteType_restriction f U V φ hφ) _
      (restrict U V φ hφ α) := by
  letI : LocallyOfFiniteType φ := locallyOfFiniteType_restriction f U V φ hφ
  apply (isEffective_iff _).mpr
  intro t x
  rw [restrict_apply]
  exact (isEffective_iff α).mp h_eff (V.ι t)
    (restrictFiberMap f U V φ hφ t x)

private theorem associatedCycle_nonneg {T : Scheme.{u}} [IsLocallyNoetherian T]
    (Z : T.IdealSheafData) (d : T → ℤ) (k : ℤ) (x : T) :
    0 ≤ CycleGroup.toAlgebraicCycle d k (Z.associatedCycle d k) x := by
  change 0 ≤ (Z.associatedCycle d k : AlgebraicCycle T ℤ) x
  rw [Scheme.IdealSheafData.associatedCycle_apply]
  apply finsum_nonneg
  intro ξ
  split_ifs
  · rw [Scheme.IdealSheafData.componentCycle_apply]
    split_ifs <;> exact Int.natCast_nonneg _
  · exact le_rfl

/-- Base change preserves effectiveness of relative fibre-cycle families. -/
theorem isEffective_baseChange {X S S' : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (h_eff : IsEffective α)
    (g : S' ⟶ S) :
    IsEffective (FamilyOfCyclesOnFibres.baseChange f g r α) := by
  apply (isEffective_iff _).mpr
  intro s' x'
  change 0 ≤ CycleGroup.toAlgebraicCycle
    ((pullback.snd f g).fiberRelativeDimensionFunction s') r
    (FamilyOfCyclesOnFibres.baseChange f g r α s') x'
  rw [FamilyOfCyclesOnFibres.baseChange_apply,
    FamilyOfCyclesOnFibres.fiberBaseChange_apply]
  unfold FamilyOfCyclesOnFibres.fiberBaseChangeCoeff
  apply finsum_nonneg
  intro x
  exact mul_nonneg ((isEffective_iff α).mp h_eff (g s') x)
    (associatedCycle_nonneg _ _ _ _)

/-- Flat pullback preserves effectiveness of relative fibre-cycle families. -/
theorem isEffective_flatPullback {X' X S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (h_eff : IsEffective α)
    (p : X' ⟶ X) (e : ℕ) [Flat p] [Scheme.Hom.RelativeDimension p e] :
    IsEffective (flatPullback p e α) := by
  apply (isEffective_iff _).mpr
  intro s x'
  change 0 ≤ CycleGroup.toAlgebraicCycle
    ((p ≫ f).fiberRelativeDimensionFunction s) (r + e)
    (flatPullback p e α s) x'
  rw [flatPullback_apply]
  apply finsum_nonneg
  intro y
  exact mul_nonneg ((isEffective_iff α).mp h_eff s y)
    (associatedCycle_nonneg _ _ _ _)

/-- Proper pushforward preserves effectiveness of relative fibre-cycle families. -/
theorem isEffective_pushforward {X Y S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] {r : ℕ}
    {α : f.FiberCycleFamily r} (hα : IsRelative α) (h_eff : IsEffective α)
    (pY : Y ⟶ S) [LocallyOfFiniteType pY] (h : X ⟶ Y) [IsProper h]
    (hc : h ≫ pY = f) :
    IsEffective (pushforward pY h hc α) := by
  apply (isEffective_iff _).mpr
  intro s y
  rw [pushforward_apply]
  unfold AlgebraicCycle.map
  apply finsum_nonneg
  intro x
  apply finsum_nonneg
  intro hx
  have hm : 0 ≤ (AlgebraicCycle.mapCoeff
      (pushforwardFiberMap f pY h hc s)
      (fun x ↦ f.fiberDimensionFunction s x)
      (fun y ↦ pY.fiberDimensionFunction s y) x : ℤ) := by
    exact_mod_cast (Nat.zero_le _)
  exact mul_nonneg ((isEffective_iff α).mp h_eff s x) hm

end AlgebraicGeometry.RelativeCycle
