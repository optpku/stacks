module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.ClassGroup
import StacksCheckRecall

/-!
# Lemma 31.29.2

Rank-one reflexive coherent modules and the Weil divisor class group.

@stack 0EBM
-/

@[expose] public section

universe u

/- Lemma 31.29.2: For an integral locally Noetherian normal scheme, the group of isomorphism
classes of rank-one coherent reflexive modules is isomorphic to the Weil divisor class group. -/
@[stacks 0EBM] #check
  (AlgebraicGeometry.Scheme.Modules.rankOneReflexiveClassGroup_addEquiv_weilDivisorClassGroup :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
      [AlgebraicGeometry.IsLocallyNoetherian X] (hXnormal : X.isNormal),
      Nonempty
        (AlgebraicGeometry.Scheme.Modules.rankOneReflexiveClassGroup hXnormal ≃+
          AlgebraicGeometry.WeilDivisorClassGroup X))

/- The comparison now has a specified divisorial-module construction, its quotient descent,
and the unique inverse of that specified homomorphism. -/
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorReflexiveModule
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilClassToRankOneReflexiveClass_mk
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorReflexiveClass_eq_of_class_eq
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.rankOneReflexiveClassToWeilClass
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.rankOneReflexiveClassToWeilClass_divisor
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.rankOneReflexiveModuleWeilClass_iso
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.rankOneReflexiveModuleWeilClass_tensor

/- The reverse operation is a specified fractional subsheaf of the function-field module;
its local membership and multiplication rules use the original divisor coefficients. -/
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalIdeal
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalIdealι
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.functionFieldSection_mem_fractionalIdeal
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.functionFieldSection_mul_mem_fractionalIdeal
/- Addition is now tied to the actual multiplication morphism of fractional sheaves.
Its double-dual isomorphy is a named remaining geometric obligation. -/
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalTensorMul
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalTensorMul_value
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalReflexiveTensorMul
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalReflexiveTensorMul_isIso
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorReflexiveClass_add
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.fractionalIdeal_eq_idealPowers_on_cartierLocus

/- Principal changes act by explicit multiplication maps on the fractional subsheaves.
The quotient descent's principal-kernel obligation is now proved from these maps. -/
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalPrincipalIso
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorFractionalMul_ι
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.weilDivisorReflexiveClass_eq_of_principalChange
@[stacks 0EBM] #check
  AlgebraicGeometry.Scheme.Modules.principalWeilDivisors_le_ker_toRankOneReflexiveClass
