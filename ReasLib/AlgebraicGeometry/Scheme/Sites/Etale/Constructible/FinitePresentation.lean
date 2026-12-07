module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import Mathlib.CategoryTheory.Presentable.Finite

@[expose] public section

open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- A constructible set-valued étale sheaf on a quasi-compact quasi-separated scheme is
finitely presentable. -/
theorem isFinitelyPresentable_of_isConstructibleEtaleSet
    (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (hF : IsConstructibleEtaleSet F) :
    IsFinitelyPresentable.{u + 1} F := sorry

/-- Concrete constructibility of a set-valued étale sheaf on a quasi-compact quasi-separated
scheme supplies its finite-presentability instance. -/
instance instIsFinitelyPresentableEtaleSetOfConstructible
    (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    [Fact (IsConstructibleEtaleSet F)] :
    IsFinitelyPresentable.{u + 1} F :=
  isFinitelyPresentable_of_isConstructibleEtaleSet F Fact.out

/-- A constructible abelian-group-valued étale sheaf on a quasi-compact quasi-separated
scheme is finitely presentable. -/
theorem isFinitelyPresentable_of_isConstructibleEtaleAddCommGrp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsConstructibleEtaleAddCommGrp.{u, u + 1} F) :
    IsFinitelyPresentable.{u + 1} F := sorry

/-- Concrete constructibility of an abelian-group-valued étale sheaf on a quasi-compact
quasi-separated scheme supplies its finite-presentability instance. -/
instance instIsFinitelyPresentableEtaleAddCommGrpOfConstructible
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [Fact (IsConstructibleEtaleAddCommGrp.{u, u + 1} F)] :
    IsFinitelyPresentable.{u + 1} F :=
  isFinitelyPresentable_of_isConstructibleEtaleAddCommGrp F Fact.out

variable {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/-- A constructible étale sheaf of modules over a Noetherian ring on a quasi-compact
quasi-separated scheme is finitely presentable. -/
theorem isFinitelyPresentable_of_isConstructibleEtaleModule
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))
    (hF : IsConstructibleEtaleModule F) :
    IsFinitelyPresentable.{max (u + 1) w} F := sorry

/-- Concrete constructibility of an étale module sheaf over a Noetherian ring on a
quasi-compact quasi-separated scheme supplies its finite-presentability instance. -/
instance instIsFinitelyPresentableEtaleModuleOfConstructible
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))
    [Fact (IsConstructibleEtaleModule F)] :
    IsFinitelyPresentable.{max (u + 1) w} F :=
  isFinitelyPresentable_of_isConstructibleEtaleModule F Fact.out

end CategoryTheory.Sheaf
