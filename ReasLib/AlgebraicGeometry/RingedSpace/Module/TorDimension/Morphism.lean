module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.RingHom.TorDimension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor dimension of morphisms of ringed spaces

Finite Tor dimension for a morphism of ringed spaces requires a uniform bound on the Tor
dimensions of its structure ring maps at all stalks. This expresses finite Tor dimension of
the structure sheaf over the inverse image structure sheaf, rather than merely finite Tor
dimension separately at each point. This owner is independent of flatness.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- A morphism of ringed spaces has finite Tor dimension at `x` when its stalk map at `x` does. -/
@[stacks 0GM7 "finite Tor dimension at a point"]
abbrev FiniteTorDimensionAt (x : X) : Prop :=
  (f.hom.stalkMap x).hom.HasFiniteTorDimension

/-- A morphism has Tor dimension at most `d` if the same bound holds at every stalk.
Equivalently, its structure sheaf over the inverse image structure sheaf has Tor amplitude
in `[-d, 0]`: Tor is computed stalkwise and vanishing of sheaves is detected on stalks. -/
def HasTorDimensionLE (d : ℕ) : Prop :=
  ∀ x : X, (f.hom.stalkMap x).hom.HasTorDimensionLE d

/-- A morphism has finite Tor dimension if one finite bound works at every stalk.
The existential bound is outside the quantification over points, as required for finite
Tor dimension of the structure sheaf over the inverse image structure sheaf. -/
@[mk_iff, stacks 0GM7 "finite Tor dimension of a ringed-space morphism"]
class HasFiniteTorDimension : Prop where
  exists_bound : ∃ d : ℕ, HasTorDimensionLE f d

/-- A uniform finite Tor-dimension bound gives finite Tor dimension at each point. -/
theorem HasFiniteTorDimension.finiteTorDimensionAt [h : HasFiniteTorDimension f]
    (x : X) : FiniteTorDimensionAt f x := by
  rcases h.exists_bound with ⟨d, hd⟩
  exact ⟨d, hd x⟩

end RingedSpace.Hom
