module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Syntomic.Basic
public import ReasLib.RingTheory.RingHom.Fiber.Map
public import ReasLib.RingTheory.CompleteIntersection.OverField.Smooth

@[expose] public section

open scoped TensorProduct

/-!
# Smooth Ring Homomorphisms Are Syntomic

The intrinsic `RingHom` theorem is the canonical bridge.  The algebra-facing
corollary avoids repeated conversion through `RingHom.smooth_algebraMap`.
-/

universe u v

namespace RingHom.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Every smooth commutative ring homomorphism is syntomic. -/
@[stacks 00TA "smooth maps are syntomic"]
theorem syntomic {f : R →+* S} (hf : f.Smooth) : f.Syntomic := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra.Smooth R S := hf.toAlgebra
  refine ⟨hf.flat, hf.finitePresentation, ?_⟩
  intro p
  letI : Algebra p.asIdeal.ResidueField (f.Fiber p.asIdeal) :=
    RingHom.Fiber.residueFieldAlgebra f p.asIdeal
  letI : Algebra.Smooth p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] S) :=
    Algebra.Smooth.baseChange R S p.asIdeal.ResidueField
  have hs : Algebra.Smooth p.asIdeal.ResidueField (f.Fiber p.asIdeal) := by
    exact inferInstance
  exact Algebra.Smooth.isLocalCompleteIntersection hs

end RingHom.Smooth

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A smooth `R`-algebra has a syntomic structure map. -/
theorem syntomic [Algebra.Smooth R S] : (algebraMap R S).Syntomic := by
  exact RingHom.Smooth.syntomic (RingHom.smooth_algebraMap.mpr inferInstance)

end Algebra.Smooth
