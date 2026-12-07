module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ProEtale.Constructible
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open TopologicalSpace
open Topology

universe u w z

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/- Definition 61.27.1 -/
@[stacks 09AJ] #check (CategoryTheory.Sheaf.IsConstructibleProEtaleModule :
  ∀ {X : Scheme.{u}} {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
    [∀ Y : Scheme.{u}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{z} Λ)]
    [∀ (Y : Scheme.{u}) (U : Y.ProEt),
      HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{z} Λ)]
    [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{z} Λ),
      (ProEt.baseChange f).op.HasLeftKanExtension P],
    Sheaf (ProEt.topology X) (ModuleCat.{z} Λ) → Prop)

end CategoryTheory.Sheaf
