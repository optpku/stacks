module

public import ReasLib.RingTheory.Algebra.FlatLift.AdicCompletion
import StacksCheckRecall

/-!
# Flat algebra lifts versus adic completion
-/

@[expose] public section

universe u

/- Lemma 93.12.3: for a surjection `A' → A` of Noetherian rings with nilpotent
kernel, a finite-type flat `A`-algebra `B`, and an ideal `b ⊆ B` such that
`Spec(B) ⟶ Spec(A)` is syntomic on the complement of `V(b)`, `B` has a flat
lift to `A'` if and only if the `b`-adic completion `AdicCompletion b B` has a
flat lift to `A'`. -/
@[stacks 0DZ3]
#check (Algebra.NilpotentLift.existsFlatLift_iff_existsFlatLift_adicCompletion :
  ∀ {A' A B : Type u} [CommRing A'] [CommRing A] [CommRing B]
    [Algebra A' A] [Algebra A B] [IsNoetherianRing A'] [IsNoetherianRing A]
    [Algebra.FiniteType A B] [Module.Flat A B]
    (hsurj : Function.Surjective (algebraMap A' A))
    (hker : IsNilpotent (RingHom.ker (algebraMap A' A)))
    (b : Ideal B) (hsyn : (algebraMap A B).SyntomicOnComplement b),
    Algebra.NilpotentLift.existsFlatLift A' A B ↔
      Algebra.NilpotentLift.existsFlatLift A' A (AdicCompletion b B))


/- The completion comparison used for a surjective polynomial presentation in
Tag 0DZ3. The owner also exposes the level identifications and their transition
compatibility. -/
#check @Algebra.NilpotentLift.presentationQuotientEquiv
#check @Algebra.NilpotentLift.presentationQuotientEquiv_transition
#check @Algebra.NilpotentLift.presentationCompletionEquiv
#check @Algebra.NilpotentLift.completionTensorEquiv
#check @Algebra.NilpotentLift.completionTensorEquiv_tmul
#check @Algebra.NilpotentLift.completionCyclicBaseChangeAlgEquiv
#check @Algebra.NilpotentLift.completionCyclicBaseChangeAlgEquiv_tmul
#check @Algebra.NilpotentLift.exists_flat_cyclic_algebra_lift_of_completion

/- The two converse constructions in Tag 0DZ3, applied to actual polynomial
and completed-polynomial module lifts. -/
#check @Algebra.NilpotentLift.existsFlatLift_of_polynomialModuleLift
#check @Algebra.NilpotentLift.existsFlatLift_of_completedPolynomialModuleLift
#check @Algebra.NilpotentLift.moduleLiftCyclicAlgEquiv_toAlgHom
#check @Algebra.NilpotentLift.moduleLiftCyclicAlgEquiv_tmul
#check @Algebra.NilpotentLift.completedModuleLiftCyclicAlgEquiv_toAlgHom
#check @Algebra.NilpotentLift.completedModuleLiftCyclicAlgEquiv_tmul

end
