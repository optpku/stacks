module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian

/-!
# Locally of finite type over locally Noetherian algebraic stacks

A morphism of algebraic stacks that is locally of finite type into a
locally Noetherian target has locally Noetherian source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType

/-- The source of a locally-of-finite-type morphism of algebraic stacks with
locally Noetherian target is locally Noetherian. -/
@[stacks 06R6]
theorem isLocallyNoetherian {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] :
    IsLocallyNoetherian X :=
  sorry

/-- A field-valued 2-fibre of an LFT morphism is locally Noetherian: its
second projection is LFT over the locally Noetherian spectrum of a field.
No Noetherian hypothesis on either ambient stack is needed. -/
theorem isLocallyNoetherian_fieldFiber {S : Scheme.{u}} {T X : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X] (f : T ⟶ X)
    [LocallyOfFiniteType f] (p : FieldValuedPoint X)
    (c : CategoryTheory.Bicategory.PseudoPullbackCone f p.hom)
    [AlgebraicStack c.pt] (hc : c.IsBilimit) : IsLocallyNoetherian c.pt := by
  letI : LocallyOfFiniteType c.snd := of_isBilimit c hc
  exact isLocallyNoetherian c.snd

end AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
