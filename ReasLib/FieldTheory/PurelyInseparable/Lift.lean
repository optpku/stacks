module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated
public import ReasLib.FieldTheory.Separable.Generated.Properties

@[expose] public section

/-!
# Finite purely inseparable lifts

This module owns the reusable field-theoretic square in which both vertical
extensions are finite purely inseparable, together with the refinement whose
lifted top extension is separably generated.  Both notions are independent of
the construction used to produce them.

@stack 04KM
-/

universe u v w x y z

namespace FieldExtension
namespace PurelyInseparable

/-- A commutative square of field extensions whose two vertical edges are finite purely
inseparable extensions. -/
@[stacks 04KM "finite purely inseparable square"]
class Square
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (k' : Type w) [Field k'] [Algebra k k']
    (K' : Type x) [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] : Prop where
  /-- The top vertical extension is finite dimensional. -/
  finiteDimensionalTop : FiniteDimensional K K'
  /-- The top vertical extension is purely inseparable. -/
  purelyInseparableTop : IsPurelyInseparable K K'
  /-- The base vertical extension is finite dimensional. -/
  finiteDimensionalBase : FiniteDimensional k k'
  /-- The base vertical extension is purely inseparable. -/
  purelyInseparableBase : IsPurelyInseparable k k'

namespace Square

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {k' : Type w} [Field k'] [Algebra k k']
variable {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
variable [IsScalarTower k K K'] [IsScalarTower k k' K']

/-- The four defining conditions of a finite purely inseparable square. -/
@[stacks 04KM "finite purely inseparable square specification"]
theorem spec (h : Square k K k' K') :
    FiniteDimensional K K' ∧
      IsPurelyInseparable K K' ∧
      FiniteDimensional k k' ∧ IsPurelyInseparable k k' :=
  ⟨h.finiteDimensionalTop, h.purelyInseparableTop,
    h.finiteDimensionalBase, h.purelyInseparableBase⟩

/-- The four edge instances canonically form a finite purely inseparable square. -/
@[stacks 04KM "finite purely inseparable square constructor"]
theorem of
    [FiniteDimensional K K'] [IsPurelyInseparable K K']
    [FiniteDimensional k k'] [IsPurelyInseparable k k'] :
    Square k K k' K' :=
  { finiteDimensionalTop := inferInstance
    purelyInseparableTop := inferInstance
    finiteDimensionalBase := inferInstance
    purelyInseparableBase := inferInstance }

end

/-- Composing compatible finite purely inseparable squares gives a square of the composite
extension. -/
@[stacks 04KM "composition of finite purely inseparable squares"]
theorem comp
    {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {k' : Type w} [Field k'] [Algebra k k']
    {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K']
    {w' : Type y} [Field w'] [Algebra k' w'] [Algebra k w']
    {L : Type z} [Field L] [Algebra k L] [Algebra K L] [Algebra k' L] [Algebra K' L] [Algebra w' L]
    [IsScalarTower k K L] [IsScalarTower k k' L] [IsScalarTower k' K' L] [IsScalarTower k' w' L]
    [IsScalarTower k w' L] [IsScalarTower K K' L] [IsScalarTower k k' w']
    (h₁ : Square k K k' K') (h₂ : Square k' K' w' L) : Square k K w' L := by
  letI := h₁.purelyInseparableTop
  letI := h₂.purelyInseparableTop
  letI := h₁.purelyInseparableBase
  letI := h₂.purelyInseparableBase
  letI := h₁.finiteDimensionalTop
  letI := h₂.finiteDimensionalTop
  letI := h₁.finiteDimensionalBase
  letI := h₂.finiteDimensionalBase
  exact
    { finiteDimensionalTop := FiniteDimensional.trans K K' L
      purelyInseparableTop := IsPurelyInseparable.trans K K' L
      finiteDimensionalBase := FiniteDimensional.trans k k' w'
      purelyInseparableBase := IsPurelyInseparable.trans k k' w' }

end Square

/-- A finite purely inseparable square whose lifted top extension is separably generated over
the lifted base. -/
@[stacks 04KM "finite purely inseparable lift"]
class Lift
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (k' : Type w) [Field k'] [Algebra k k']
    (K' : Type x) [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] extends Square k K k' K' where
  /-- The lifted top extension is separably generated over the lifted base. -/
  separablyGeneratedTop : Algebra.IsSeparablyGenerated k' K'

namespace Lift

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {k' : Type w} [Field k'] [Algebra k k']
variable {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
variable [IsScalarTower k K K'] [IsScalarTower k k' K']

/-- The five defining conditions of a finite purely inseparable lift. -/
@[stacks 04KM "finite purely inseparable lift specification"]
theorem spec (h : Lift k K k' K') :
    FiniteDimensional K K' ∧
      IsPurelyInseparable K K' ∧
        FiniteDimensional k k' ∧
          IsPurelyInseparable k k' ∧ Algebra.IsSeparablyGenerated k' K' :=
  ⟨h.toSquare.finiteDimensionalTop, h.toSquare.purelyInseparableTop,
    h.toSquare.finiteDimensionalBase, h.toSquare.purelyInseparableBase,
    h.separablyGeneratedTop⟩

/-- The top edge of a finite purely inseparable lift is separable over the
lifted base. -/
@[stacks 030X "separable-over consequence of a finite purely inseparable lift"]
theorem isSeparableOver (h : Lift k K k' K') :
    Algebra.IsSeparableOver k' K' :=
  letI := h.separablyGeneratedTop
  Algebra.IsSeparablyGenerated.isSeparableOver

/-- The four edge instances and separable generation canonically form a finite purely
inseparable lift. -/
@[stacks 04KM "finite purely inseparable lift constructor"]
theorem of
    [FiniteDimensional K K'] [IsPurelyInseparable K K']
    [FiniteDimensional k k'] [IsPurelyInseparable k k']
    (h : Algebra.IsSeparablyGenerated k' K') : Lift k K k' K' :=
  { toSquare := Square.of
    separablyGeneratedTop := h }

end

/-- Composing two compatible finite purely inseparable lifts gives a lift of the composite
extension. -/
@[stacks 04KM "composition of finite purely inseparable lifts"]
theorem comp
    {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {k' : Type w} [Field k'] [Algebra k k']
    {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K']
    {w' : Type y} [Field w'] [Algebra k' w'] [Algebra k w']
    {L : Type z} [Field L] [Algebra k L] [Algebra K L] [Algebra k' L] [Algebra K' L] [Algebra w' L]
    [IsScalarTower k K L] [IsScalarTower k k' L] [IsScalarTower k' K' L] [IsScalarTower k' w' L]
    [IsScalarTower k w' L] [IsScalarTower K K' L] [IsScalarTower k k' w']
    (h₁ : Lift k K k' K') (h₂ : Lift k' K' w' L) : Lift k K w' L :=
  { toSquare := Square.comp h₁.toSquare h₂.toSquare
    separablyGeneratedTop := h₂.separablyGeneratedTop }

/-- Precomposing a finite purely inseparable lift with a finite purely inseparable square gives
a lift of the original extension. -/
@[stacks 04KM "precomposition of a finite purely inseparable lift"]
theorem compOfSquare
    {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {B : Type w} [Field B] [Algebra F B]
    {L : Type x} [Field L] [Algebra F L] [Algebra E L] [Algebra B L]
    [IsScalarTower F E L] [IsScalarTower F B L]
    {B' : Type y} [Field B'] [Algebra F B'] [Algebra B B'] [IsScalarTower F B B']
    {L' : Type z} [Field L'] [Algebra F L'] [Algebra E L'] [Algebra B L'] [Algebra L L']
    [Algebra B' L']
    [IsScalarTower F E L'] [IsScalarTower E L L'] [IsScalarTower F B' L']
    [IsScalarTower B L L'] [IsScalarTower B B' L']
    (h : Square F E B L) (h' : Lift B L B' L') : Lift F E B' L' :=
  letI : IsScalarTower F B L' := IsScalarTower.to₁₂₄ F B B' L'
  { toSquare := Square.comp h h'.toSquare
    separablyGeneratedTop := h'.separablyGeneratedTop }

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- Separating transcendence bases are unchanged by replacing the base by its `ULift`. -/
private theorem separablyGenerated_ulift_base
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (h : Algebra.IsSeparablyGenerated k K) :
    letI := ULift.algebra'.{w} k K
    Algebra.IsSeparablyGenerated (ULift.{w} k) K := by
  letI := ULift.algebra'.{w} k K
  obtain ⟨s, hs, hsep⟩ := h.isSeparable
  have hs' : IsTranscendenceBasis (ULift.{w} k) (Subtype.val : s → K) := by
    refine ⟨?_, ?_⟩
    · exact hs.1.ringHom_of_comp_eq
        (ULift.ringEquiv : ULift.{w} k ≃+* k).symm (RingHom.id K)
        (EquivLike.surjective _) Function.injective_id (by ext; rfl)
    · intro t ht hst
      exact hs.2 t (ht.restrictScalars (algebraMap k (ULift.{w} k)).injective) hst
  let S : IntermediateField (ULift.{w} k) K :=
    { (IntermediateField.adjoin k s).toSubfield with
      algebraMap_mem' := fun a ↦ (IntermediateField.adjoin k s).algebraMap_mem a.down }
  have heq : (IntermediateField.adjoin (ULift.{w} k) s).restrictScalars k =
      IntermediateField.adjoin k s := by
    apply le_antisymm
    · exact (IntermediateField.adjoin_le_iff.mpr
        (IntermediateField.subset_adjoin k s) : IntermediateField.adjoin (ULift.{w} k) s ≤ S)
    · exact IntermediateField.adjoin_le_iff.mpr
        (IntermediateField.subset_adjoin (ULift.{w} k) s)
  let e : IntermediateField.adjoin k s ≃+* IntermediateField.adjoin (ULift.{w} k) s :=
    (IntermediateField.equivOfEq heq.symm).toRingEquiv
  letI := hsep
  exact ⟨⟨s, hs', Algebra.IsSeparable.of_equiv_equiv e (RingEquiv.refl K) (by
    ext x
    rfl)⟩⟩

/-- The identity square represented in the requested witness universes. -/
private theorem existsIdentityLift
    (h : Algebra.IsSeparablyGenerated k K) :
    ∃ (k' : Type (max u w)) (_ : Field k') (_ : Algebra k k')
      (K' : Type (max v (max u w))) (_ : Field K') (_ : Algebra k K') (_ : Algebra K K')
      (_ : Algebra k' K') (_ : IsScalarTower k K K') (_ : IsScalarTower k k' K'),
        Lift k K k' K' := by
  letI := ULift.algebra'.{w} k K
  letI := ULift.algebra'.{w} k (ULift.{max u w} K)
  haveI : Algebra.IsSeparablyGenerated (ULift.{w} k) K :=
    separablyGenerated_ulift_base k K h
  haveI : Algebra.IsSeparablyGenerated (ULift.{w} k) (ULift.{max u w} K) :=
    Algebra.IsSeparablyGenerated.of_algEquiv (ULift.algEquiv (R := ULift.{w} k)).symm
  haveI : FiniteDimensional k (ULift.{w} k) := ULift.algEquiv.symm.toLinearEquiv.finiteDimensional
  haveI : IsPurelyInseparable k (ULift.{w} k) := ULift.algEquiv.symm.isPurelyInseparable
  haveI : FiniteDimensional K (ULift.{max u w} K) :=
    ULift.algEquiv.symm.toLinearEquiv.finiteDimensional
  haveI : IsPurelyInseparable K (ULift.{max u w} K) :=
    ULift.algEquiv.symm.isPurelyInseparable
  exact ⟨ULift.{w} k, inferInstance, inferInstance,
    ULift.{max u w} K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Lift.of inferInstance⟩

/-- Over a perfect base field, an essentially finite-type extension admits a finite purely
inseparable lift in arbitrary requested witness universes. -/
@[stacks 04KM "identity finite purely inseparable lift over a perfect field"]
theorem existsIdentityOfPerfectField
    [PerfectField k] [Algebra.EssFiniteType k K] :
    ∃ (k' : Type (max u w)) (_ : Field k') (_ : Algebra k k')
      (K' : Type (max v (max u w))) (_ : Field K') (_ : Algebra k K') (_ : Algebra K K')
      (_ : Algebra k' K') (_ : IsScalarTower k K K') (_ : IsScalarTower k k' K'),
        Lift k K k' K' :=
  existsIdentityLift (Algebra.IsSeparablyGenerated.instOfPerfectField k K)

/-- A separably generated field extension admits its identity finite purely inseparable lift in
arbitrary requested witness universes. -/
@[stacks 04KM "identity finite purely inseparable lift of a separably generated extension"]
theorem existsIdentityOfSeparablyGenerated
    (h : Algebra.IsSeparablyGenerated k K) :
    ∃ (k' : Type (max u w)) (_ : Field k') (_ : Algebra k k')
      (K' : Type (max v (max u w))) (_ : Field K') (_ : Algebra k K') (_ : Algebra K K')
      (_ : Algebra k' K') (_ : IsScalarTower k K K') (_ : IsScalarTower k k' K'),
        Lift k K k' K' :=
  existsIdentityLift h

/-- Every essentially finite-type field extension has a finite purely inseparable lift whose
lifted top extension is separably generated. -/
@[stacks 04KM "finite purely inseparable lift to a separably generated extension"]
theorem existsOfEssFiniteType
    [Algebra.EssFiniteType k K] :
    ∃ (k' : Type (max u w)) (_ : Field k') (_ : Algebra k k')
      (K' : Type (max v (max u w))) (_ : Field K') (_ : Algebra k K') (_ : Algebra K K')
      (_ : Algebra k' K') (_ : IsScalarTower k K K') (_ : IsScalarTower k k' K'),
        Lift k K k' K' := sorry

end

end Lift

end PurelyInseparable
end FieldExtension
