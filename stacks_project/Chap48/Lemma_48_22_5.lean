module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.CohomologyDuality

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ExceptionalInverseImage

/- Lemma 48.22.5: for a proper scheme over a local Noetherian ring whose dimension is
the sum of the closed-fibre dimension and the base dimension, the dualizing module on the
scheme represents `F ↦ Hom_A(H^d(X, F), ωA)` on coherent modules.  The supplied `a` is the
bounded-below quasi-coherent right-adjoint model, which agrees with upper shriek in this
proper case. -/
@[stacks 0AWP] #check (AlgebraicGeometry.Scheme.ExceptionalInverseImage.representsCohomologyDual :
    {A : Type u} → [CommRing A] → [IsLocalRing A] → [IsNoetherianRing A] → {X : Scheme.{u}} →
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))] →
      [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)] →
      (HA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A)) →
      (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)) →
      (ωA : DerivedCategory (ModuleCat.{u} A)) →
      (hωA : ωA.IsCanonicalNormalizedDualizingComplex HA) →
      (ωS : DerivedCategory.Plus.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (Spec (CommRingCat.of A)).toRingedSpace)) →
      (hωS : IsIsomorphic
        ((DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty
            (Spec (CommRingCat.of A)).toRingedSpace)).obj ωS)
        ((ModuleDerived.InternalHom.affineTildeDerived A).obj ωA)) →
      (f : X ⟶ Spec (CommRingCat.of A)) → [IsProper f] →
      (a : Scheme.DerivedQCoh.PlusRightAdjoint f) → (d n : ℕ) →
      topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) = d →
      topologicalKrullDim X = n →
      topologicalKrullDim X = (d : WithBot ℕ∞) + ringKrullDim A →
      (ωX : X.Modules) →
      (hωX : RingedSpace.ModuleDerived.IsDualizingModule
        ((DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).obj
          (a.plus.obj ωS))
        HX
        (-(n : ℤ))
        ωX) →
      Nonempty ((Scheme.Hom.cohomologyDualFunctor f d
        (DerivedCategory.IsNormalizedDualizingComplex.dualizingModule HA ωA hωA)).RepresentableBy
          hωX.toCoh))

end AlgebraicGeometry.Scheme.ExceptionalInverseImage
