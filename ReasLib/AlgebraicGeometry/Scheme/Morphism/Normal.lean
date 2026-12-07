module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal.MorphismProperty
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyNoetherianFibers

/-!
# Normal morphisms of schemes

This file defines normality at a point of a scheme morphism and the corresponding
global morphism property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A scheme morphism is normal at `x` when all its fibres are locally Noetherian,
it is flat at `x`, and its residue-field fibre is geometrically normal at the
distinguished point `f.asFiber x` (Stacks, Definition 0390). -/
def NormalAt (f : X ⟶ Y) (x : X) : Prop :=
  LocallyNoetherianFibers f ∧ f.flatAt x ∧
    SchemeOverField.geometricallyNormalAt
      (Over.mk (f.fiberToSpecResidueField (f x))) (f.asFiber x)

/-- A scheme morphism with locally Noetherian fibres is normal at a point exactly
when it is flat there and the distinguished fibre point is geometrically normal. -/
theorem normalAt_iff (f : X ⟶ Y) (x : X) (h_fibers : LocallyNoetherianFibers f) :
    f.NormalAt x ↔ f.flatAt x ∧
      SchemeOverField.geometricallyNormalAt
        (Over.mk (f.fiberToSpecResidueField (f x))) (f.asFiber x) :=
  ⟨fun h => h.2, fun h => ⟨h_fibers, h⟩⟩

namespace NormalAt

/-- A scheme morphism normal at a point is flat there. -/
theorem flatAt {f : X ⟶ Y} {x : X} (h : f.NormalAt x) :
    f.flatAt x := h.2.1

/-- At a point where a scheme morphism is normal, the distinguished point of its
residue-field fibre is geometrically normal. -/
theorem geometricallyNormalAt {f : X ⟶ Y} {x : X} (h : f.NormalAt x) :
    SchemeOverField.geometricallyNormalAt
      (Over.mk (f.fiberToSpecResidueField (f x))) (f.asFiber x) := h.2.2

end NormalAt
end Scheme.Hom

/-- A scheme morphism is normal when its fibres are locally Noetherian and it is
normal at every point of its source (Stacks, Definition 0390). -/
class Normal {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- Every fibre of a normal morphism is locally Noetherian. -/
  locallyNoetherianFibers : LocallyNoetherianFibers f
  /-- A normal morphism is normal at each source point. -/
  normalAt : ∀ x : X, f.NormalAt x

/-- A scheme morphism with locally Noetherian fibres is normal exactly when it is
normal at every point of its source. -/
theorem normal_iff_forall_normalAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h_fibers : LocallyNoetherianFibers f) :
    Normal f ↔ ∀ x : X, f.NormalAt x :=
  ⟨fun h => h.normalAt, fun h => ⟨h_fibers, h⟩⟩

namespace Normal

variable {X Y : Scheme.{u}}

/-- Every normal scheme morphism is flat. -/
instance instFlat (f : X ⟶ Y) [h : Normal f] : Flat f :=
  (Scheme.Hom.flat_iff_forall_flatAt f).2 (fun x => (h.normalAt x).flatAt)

end Normal
end AlgebraicGeometry
