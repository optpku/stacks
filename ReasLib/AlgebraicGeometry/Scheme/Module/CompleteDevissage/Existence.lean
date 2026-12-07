module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Square
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.Existence

/-!
# Existence of complete dévissages after elementary étale refinement
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace CompleteDevissageAtAmbientPoint

/-- A complete dévissage at an ambient point, including the empty diagram for a zero
module. This is the pointed analogue of `CompleteDevissageOver.WithZero`: the empty
case carries no fictitious generic or distinguished stage points. -/
inductive WithZero {S X : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (x : X) where
  /-- The empty diagram is available precisely for a zero source module. -/
  | empty (isZero : IsZero F) : WithZero f F x
  /-- All the chosen points and compatibilities of a nonempty diagram are retained. -/
  | ofNonempty (diagram : CompleteDevissageAtAmbientPoint f F x) : WithZero f F x

namespace WithZero

/-- Forget the distinguished stage points, preserving the empty diagram. -/
def toCompleteDevissageOver {S X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] {x : X} :
    WithZero f F x → CompleteDevissageOver.WithZero f F (f x)
  | .empty h => .empty h
  | .ofNonempty D => .ofNonempty D.toCompleteDevissageOver

/-- Allowing the empty diagram adds exactly the zero-module case. -/
theorem nonempty_iff {S X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] {x : X} :
    Nonempty (WithZero f F x) ↔
      IsZero F ∨ Nonempty (CompleteDevissageAtAmbientPoint f F x) := by
  constructor
  · rintro ⟨D⟩
    cases D with
    | empty h => exact Or.inl h
    | ofNonempty D => exact Or.inr ⟨D⟩
  · intro h
    cases h with
    | inl h => exact ⟨.empty h⟩
    | inr h =>
      cases h with
      | intro D => exact ⟨.ofNonempty D⟩

end WithZero

end CompleteDevissageAtAmbientPoint

/-- Stacks Tag 05HR, with the zero-module boundary represented by the empty diagram.
Every ambient point is allowed. If the local fibre support is empty, finite type and
Nakayama allow shrinking the source so that the pulled-back module is zero; otherwise
the usual dimension induction produces a nonempty complete dévissage. -/
theorem exists_completeDevissageAtAmbientPoint_withZero {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [h_quasicoherent : F.IsQuasicoherent]
    [h_finiteType : F.IsFiniteType] (x : X) :
    ∃ square : Scheme.EtaleNeighborhood.Elementary.RefinementSquare f x,
      let F' := (Scheme.Modules.pullback square.source.obj.toEtale.hom).obj F
      let h_quasicoherent' : F'.IsQuasicoherent :=
        @pullback_isQuasicoherent _ _ square.source.obj.toEtale.hom F h_quasicoherent
      let h_finiteType' : F'.IsFiniteType :=
        @pullback_isFiniteType _ _ square.source.obj.toEtale.hom F h_finiteType
      ∃ h_refined : LocallyOfFiniteType square.map,
        Nonempty (@CompleteDevissageAtAmbientPoint.WithZero _ _ square.map F' h_refined
          h_quasicoherent' h_finiteType' square.source.obj.point) := sorry

/-- A finite-type quasicoherent module on a locally finite-type scheme morphism admits a
complete dévissage after a pointed elementary étale refinement at an ambient point where
the local fibre-support dimension is a natural number.

This restricted auxiliary theorem retains a nonempty chain and its initial generic point.
For the unrestricted statement of Stacks Tag 05HR, including empty local fibre support,
use `exists_completeDevissageAtAmbientPoint_withZero`. -/
theorem exists_completeDevissageAtAmbientPoint {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [h_quasicoherent : F.IsQuasicoherent]
    [h_finiteType : F.IsFiniteType] (x : X)
    (h_dim : ∃ n : ℕ, ambientFiberSupportDimensionAt f F x = (n : WithBot ℕ∞)) :
    ∃ square : Scheme.EtaleNeighborhood.Elementary.RefinementSquare f x,
      let F' := (Scheme.Modules.pullback square.source.obj.toEtale.hom).obj F
      let h_quasicoherent' : F'.IsQuasicoherent :=
        @pullback_isQuasicoherent _ _ square.source.obj.toEtale.hom F h_quasicoherent
      let h_finiteType' : F'.IsFiniteType :=
        @pullback_isFiniteType _ _ square.source.obj.toEtale.hom F h_finiteType
      ∃ h_refined : LocallyOfFiniteType square.map,
        Nonempty (@CompleteDevissageAtAmbientPoint _ _ square.map F' h_refined
          h_quasicoherent' h_finiteType' square.source.obj.point) := sorry

end AlgebraicGeometry.Scheme.Modules
