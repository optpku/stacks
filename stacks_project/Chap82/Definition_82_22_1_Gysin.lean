module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin
public import stacks_project.Chap82.Definition_82_18_1_ChernCap

/-!
# Refined Gysin maps for zero schemes of invertible modules

The cycle argument-order interface for source statements specializes the
canonical locally finite refined-intersection construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
  [UniversallyCatenary B] [IsQuasiSeparated B]
  (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
  (δ : Points B → ℤ) [IsDimensionFunction δ] (k : ℤ)
  (L : X.Modules) [isInvertibleObject L] (s : L.sections)

/-- Refined intersection of cycles, with the degree preceding the module and section. -/
abbrev gysinCycle (α : Function.locallyFinsupp (Points X) ℤ) :
    Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ :=
  ChowGroup.RefinedGysin.cycle f δ L s k α

/-- Refined intersection sends degree-`k + 1` cycles to degree-`k` cycles. -/
theorem gysinCycle_mem (α : cycleGroup f δ (k + 1)) :
    gysinCycle f δ k L s (α : Function.locallyFinsupp (Points X) ℤ) ∈
      cycleGroup (zeroSchemeι L s ≫ f) δ k :=
  ChowGroup.RefinedGysin.cycle_mem f δ L s k α

/-- On degree-supported cycles the chapter's weight-one pushforward agrees
with residue-degree proper pushforward. -/
theorem closedImmersionPushforward_eq_properPushforwardHom (W : ClosedSubspace X)
    (k : ℤ) [QuasiSeparated (W.ι ≫ f)] [LocallyOfFiniteType (W.ι ≫ f)] :
    closedImmersionPushforward f δ W k =
      properPushforwardHom (W.ι ≫ f) f δ W.ι rfl k := by
  ext α x
  exact congrArg (fun β : Function.locallyFinsupp (Points X) ℤ ↦ β x)
    ((closedImmersionPushforwardCycle_eq_owner W α).trans
      (closedImmersionCyclePushforward_eq_properPushforwardCycle δ
        (W.ι ≫ f) f W.ι rfl α))

end AlgebraicGeometry.AlgebraicSpace.Hom

#check
  (AlgebraicGeometry.AlgebraicSpace.Hom.gysinCycle :
    ∀ {S : Scheme.{u}} {B X : AlgebraicSpace S}
      [UniversallyCatenary B] [IsQuasiSeparated B]
      (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
      (δ : Points B → ℤ) [IsDimensionFunction δ] (k : ℤ)
      (L : X.Modules) [isInvertibleObject L] (s : L.sections),
      Function.locallyFinsupp (Points X) ℤ →
        Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ)

#check
  (AlgebraicGeometry.AlgebraicSpace.Hom.gysin :
    ∀ {S : Scheme.{u}} {B X : AlgebraicSpace S}
      [UniversallyCatenary B] [IsQuasiSeparated B]
      (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
      (δ : Points B → ℤ) [IsDimensionFunction δ] (k : ℤ)
      (L : X.Modules) [isInvertibleObject L] (s : L.sections),
      Hom.cycleGroup f δ (k + 1) →+ Hom.chowGroup (zeroSchemeι L s ≫ f) δ k)

#check
  (AlgebraicGeometry.AlgebraicSpace.Hom.cartierIntersection :
    ∀ {S : Scheme.{u}} {B X : AlgebraicSpace S}
      [UniversallyCatenary B] [IsQuasiSeparated B]
      (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
      (δ : Points B → ℤ) [IsDimensionFunction δ] (k : ℤ)
      (L : X.Modules) [isInvertibleObject L] (s : L.sections)
      [IsEffectiveCartierDivisor (zeroSchemeι L s)],
      Hom.cycleGroup f δ (k + 1) →+ Hom.chowGroup f δ k)
