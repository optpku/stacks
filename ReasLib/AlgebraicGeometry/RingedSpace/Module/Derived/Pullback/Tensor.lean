module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Monoidal.Counit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived pullback and tensor

The comparison is characterized as a unique bifunctorial isomorphism by the ordinary pullback
tensorator and the six-arrow counit diagram. Its existence remains proposition-valued: no
comparison or inverse is selected from a deferred existence proof. The fixed-right statement is
retained as a compatibility interface.
-/

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped RingedSpaceDerivedPullback RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback

variable {X Y : RingedSpace.{u}}

namespace TensorDiagram

open RingedSite.Hom.modulePullbackDerived.TensorPreservation

/-- Ordinary tensor followed by pullback and localization, using the generic comparison owner. -/
abbrev sourceRaw (f : X ⟶ Y) :
    (HomotopyCategory (Modules Y) (up ℤ) × HomotopyCategory (Modules Y) (up ℤ)) ⥤
      ModuleDerived X :=
  Functor.LeftDerived.TensorComparison.sourceRaw
    (DerivedCategory.Qh : HomotopyCategory (Modules X) (up ℤ) ⥤ ModuleDerived X)
    ((Hom.pullback f).mapHomotopyCategory (up ℤ))
    (MonoidalCategory.tensor (HomotopyCategory (Modules Y) (up ℤ)))

/-- Ordinary pullback in both variables followed by tensor and localization. -/
abbrev targetRaw (f : X ⟶ Y) :
    (HomotopyCategory (Modules Y) (up ℤ) × HomotopyCategory (Modules Y) (up ℤ)) ⥤
      ModuleDerived X :=
  Functor.LeftDerived.TensorComparison.targetRaw
    (DerivedCategory.Qh : HomotopyCategory (Modules X) (up ℤ) ⥤ ModuleDerived X)
    ((Hom.pullback f).mapHomotopyCategory (up ℤ))
    (MonoidalCategory.tensor (HomotopyCategory (Modules X) (up ℤ)))

set_option synthInstance.maxHeartbeats 200000 in
/-- The ordinary pullback tensorator in the lax direction. No inverse is selected here. -/
noncomputable abbrev ordinaryTensorator (f : X ⟶ Y)
    (K M : HomotopyCategory (Modules Y) (up ℤ)) :=
  (DerivedCategory.Qh : HomotopyCategory (Modules X) (up ℤ) ⥤ ModuleDerived X).map
    (Functor.Homotopy.Cochain.tensorComparison (Hom.pullback f) K M)

/-- Apply derived pullback to the source tensor counit. -/
noncomputable abbrev top (f : X ⟶ Y)
    (K M : HomotopyCategory (Modules Y) (up ℤ)) :=
  Counit.top (opensRingedSiteHom f) K M

/-- The pullback counit on the ordinary total tensor complex. -/
noncomputable abbrev upperRight (f : X ⟶ Y)
    (K M : HomotopyCategory (Modules Y) (up ℤ)) :=
  Counit.upperRight (opensRingedSiteHom f) K M

/-- Derived tensor of both pullback counits, including the second factor. -/
noncomputable abbrev lowerLeft (f : X ⟶ Y)
    (K M : HomotopyCategory (Modules Y) (up ℤ)) :=
  Counit.lowerLeft (opensRingedSiteHom f) K M

/-- The target tensor counit after ordinary pullback in both variables. -/
noncomputable abbrev bottom (f : X ⟶ Y)
    (K M : HomotopyCategory (Modules Y) (up ℤ)) :=
  Counit.bottom (opensRingedSiteHom f) K M

end TensorDiagram

/-- The source-facing specification of the canonical bifunctorial comparison. The ordinary
comparison is fixed by its forward tensorator, and its inverse is used in exactly the 0FP0
diagram. On flat K-flat models the counits are invertible, so this also identifies the comparison
with the ordinary pullback tensorator, as in the proof of 079U. -/
def IsTensorComparison (f : X ⟶ Y)
    (τ : Tensor.functor Y ⋙ modulePullbackDerived f ≅
      (modulePullbackDerived f).prod (modulePullbackDerived f) ⋙ Tensor.functor X) : Prop :=
  ∃ ρ : TensorDiagram.targetRaw f ≅ TensorDiagram.sourceRaw f,
    (∀ K M, ρ.hom.app (K, M) = TensorDiagram.ordinaryTensorator f K M) ∧
    ∀ K M : HomotopyCategory (Modules Y) (up ℤ),
      CommSq (TensorDiagram.top f K M)
        (τ.hom.app ((Tensor.localization Y).obj (K, M)) ≫
          TensorDiagram.lowerLeft f K M)
        (TensorDiagram.upperRight f K M ≫ ρ.inv.app (K, M))
        (TensorDiagram.bottom f K M)

/-- Stacks 079U: there is a unique bifunctorial comparison compatible with the ordinary
pullback tensorator and both tensor and pullback counits. In particular, changing its sign is
not allowed. No data are extracted from this proposition-valued existence statement. -/
@[stacks 079U "canonical bifunctorial derived pullback--tensor comparison"]
theorem existsTensorIso (f : X ⟶ Y) :
    ∃! τ : Tensor.functor Y ⋙ modulePullbackDerived f ≅
      (modulePullbackDerived f).prod (modulePullbackDerived f) ⋙ Tensor.functor X,
      IsTensorComparison f τ := sorry

/-- Fixed-right compatibility interface for 079U. The full canonical bifunctorial statement,
including its ordinary-model specification, is `existsTensorIso`. -/
@[stacks 079U "derived pullback--tensor comparison"]
theorem existsFixedRightTensorIso
    (f : X ⟶ Y) (L : ModuleDerived Y) :
    ∃ τ :
      derivedTensorProduct L ⋙ modulePullbackDerived f ⟶
        modulePullbackDerived f ⋙
          derivedTensorProduct ((modulePullbackDerived f).obj L),
      IsIso τ := sorry

/-- The source counit for the pullback--tensor comparison, expressed through the canonical
fixed-right derived-tensor counit. -/
@[stacks 079U "derived pullback--tensor source counit"]
abbrev sourceCounit
    (f : X ⟶ Y) (L : ModuleDerived Y) :
    (DerivedCategory.Qh :
        HomotopyCategory (Modules Y) (up ℤ) ⥤ ModuleDerived Y) ⋙
        (derivedTensorProduct L ⋙ modulePullbackDerived f) ⟶
      derivedTensorSourceFunctor L ⋙ modulePullbackDerived f :=
  (Functor.associator
      (DerivedCategory.Qh :
        HomotopyCategory (Modules Y) (up ℤ) ⥤ ModuleDerived Y)
      (derivedTensorProduct L)
      (modulePullbackDerived f)).hom ≫
    Functor.whiskerRight (derivedTensorProductCounit L) (modulePullbackDerived f)

/-- The target counit for the pullback--tensor comparison. -/
@[stacks 079U "derived pullback--tensor target counit"]
abbrev targetCounit
    (f : X ⟶ Y) (L : ModuleDerived Y) :
    (DerivedCategory.Qh :
        HomotopyCategory (Modules Y) (up ℤ) ⥤ ModuleDerived Y) ⋙
        (modulePullbackDerived f ⋙
          derivedTensorProduct ((modulePullbackDerived f).obj L)) ⟶
      modulePullbackToDerived f ⋙
        derivedTensorProduct ((modulePullbackDerived f).obj L) :=
  (Functor.associator
      (DerivedCategory.Qh :
        HomotopyCategory (Modules Y) (up ℤ) ⥤ ModuleDerived Y)
      (modulePullbackDerived f)
      (derivedTensorProduct ((modulePullbackDerived f).obj L))).hom ≫
    Functor.whiskerRight
      ((modulePullbackToDerived f).totalLeftDerivedCounit
        (DerivedCategory.Qh :
          HomotopyCategory (Modules Y) (up ℤ) ⥤ ModuleDerived Y)
        (ModuleQis Y))
      (derivedTensorProduct ((modulePullbackDerived f).obj L))

/-- Stacks 0FP0: one bifunctorial comparison makes the prescribed six-arrow diagram commute
for every pair of complexes. The right-hand path passes through ordinary pullback of the total
tensor; the left-hand path uses both pullback counits and the target tensor counit. -/
@[stacks 0FP0 "derived pullback--tensor counit diagram"]
theorem existsTensorIso_commSq
    (f : X ⟶ Y) :
    ∃ τ : Tensor.functor Y ⋙ modulePullbackDerived f ≅
        (modulePullbackDerived f).prod (modulePullbackDerived f) ⋙ Tensor.functor X,
      ∃ ρ : TensorDiagram.targetRaw f ≅ TensorDiagram.sourceRaw f,
        (∀ K M, ρ.hom.app (K, M) = TensorDiagram.ordinaryTensorator f K M) ∧
        ∀ K M : HomotopyCategory (Modules Y) (up ℤ),
          CommSq (TensorDiagram.top f K M)
            (τ.hom.app ((Tensor.localization Y).obj (K, M)) ≫
              TensorDiagram.lowerLeft f K M)
            (TensorDiagram.upperRight f K M ≫ ρ.inv.app (K, M))
            (TensorDiagram.bottom f K M) := by
  obtain ⟨τ, hτ, _⟩ := existsTensorIso f
  exact ⟨τ, hτ⟩

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback

end
