module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Abelian
public import ReasLib.CategoryTheory.Adjunction.Abelian
public import ReasLib.CategoryTheory.Adjunction.Exactness
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace ModuleValuedFunctor.TensorAdequate

variable (A : CommRingCat.{u})

/-! The categorical consequences of the tensor-adequate coreflection. -/

/-- The inclusion of tensor-adequate module-valued functors is fully faithful. -/
abbrev inclusion_fullyFaithful :
    (ObjectProperty.ι (TensorAdequate (A := A))).FullyFaithful :=
  ObjectProperty.fullyFaithfulι (TensorAdequate (A := A))

/-- Tensor-adequate objects form a weak Serre class in the ambient module-valued-functor category. -/
theorem isWeakSerreClass [Abelian (ModuleValuedFunctor.bundled.{u, u} A)] :
    IsWeakSerreClass (TensorAdequate (A := A)) := sorry

/-- The inclusion of tensor-adequate module-valued functors is exact. -/
theorem inclusion_exact :
    exactFunctor (TensorAdeq A) (ModuleValuedFunctor.bundled.{u, u} A)
      (ObjectProperty.ι (TensorAdequate (A := A))) := sorry

/-- The ambient category of module-valued functors has enough injective objects.

The exact value universe `u` remains an unproved existence claim. The explicit
`ModuleValuedFunctor.bundledEnoughInjectives` applies to value universes containing
`u + 1`, and does not provide this smaller-universe assertion. -/
theorem ambientEnoughInjectives :
    EnoughInjectives (ModuleValuedFunctor.bundled.{u, u} A) := sorry

/--
The explicit coinduction construction supplies the ambient existence statement
at every value universe containing the universe of `Under A`.  In particular,
this is the sound replacement for `ambientEnoughInjectives` when the latter's
value universe is fixed to `u`: `Under A` has objects in `Type (u + 1)`, so the
product used by coinduction cannot be silently lowered to `Type u`.
-/
theorem ambientEnoughInjectives_large :
    EnoughInjectives (ModuleValuedFunctor.bundled.{u, max (u + 1) v} A) :=
  ModuleValuedFunctor.bundledEnoughInjectives A

/-- The canonical right adjoint to the tensor-adequate inclusion is left exact. -/
theorem coreflector_leftExact :
    leftExactFunctor (ModuleValuedFunctor.bundled.{u, u} A) (TensorAdeq A)
      (coreflector A) := by
  letI := ModuleValuedFunctor.bundledAbelian A
  exact (inclusion_adjunction A).rightAdjoint_leftExact

/-- The canonical right adjoint to the tensor-adequate inclusion preserves injective objects. -/
theorem coreflector_preservesInjectives :
    (coreflector A).PreservesInjectiveObjects :=
  Adjunction.RightAdjoint.preservesInjectiveObjects_of_leftExact
    (inclusion_adjunction A) (inclusion_exact A)

/-- The category of tensor-adequate module-valued functors has enough injective objects. -/
theorem enoughInjectives : EnoughInjectives (TensorAdeq A) := sorry

end ModuleValuedFunctor.TensorAdequate
