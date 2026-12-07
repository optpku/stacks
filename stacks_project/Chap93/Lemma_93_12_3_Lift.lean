module

public import ReasLib.RingTheory.Algebra.FlatLift.AdicCompletion

/-!
# Flat algebra lift and syntomic complement predicates
-/

@[expose] public section

universe u v

#check (Algebra.NilpotentLift.existsFlatLift :
  ∀ (A' : Type u) [CommRing A'] (A : Type u) [CommRing A] [Algebra A' A]
    (B : Type u) [CommRing B] [Algebra A B], Prop)

#check (RingHom.SyntomicOnComplement :
  ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S],
    (R →+* S) → Ideal S → Prop)

/- The cyclic quotient construction consumes reduction data; the chosen lift
of the unit has a proved existence statement. -/
#check @Algebra.NilpotentLift.exists_cyclic_generator_of_reduction
#check @Algebra.NilpotentLift.cyclicModuleQuotientEquiv
#check @Algebra.NilpotentLift.cyclicModuleReductionHom
#check @Algebra.NilpotentLift.cyclicModuleReductionHom_eq
#check @Algebra.NilpotentLift.exists_flat_cyclic_quotient_of_reduction

end

#check @Algebra.NilpotentLift.cyclicBaseChangeAlgHom
#check @Algebra.NilpotentLift.cyclicBaseChangeAlgHom_bijective
#check @Algebra.NilpotentLift.cyclicBaseChangeAlgEquiv
#check @Algebra.NilpotentLift.cyclicBaseChangeAlgEquiv_tmul
#check @Algebra.NilpotentLift.exists_flat_cyclic_algebra_lift_of_baseChange
