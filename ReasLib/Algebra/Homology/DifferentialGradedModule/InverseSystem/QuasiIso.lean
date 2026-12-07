module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms of differential graded module systems

The weak equivalences of DG-module systems are the morphisms which are quasi-isomorphisms on the
underlying cochain complex at every stage.  This property is localized globally, after the
transition data has been assembled into one object.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory

namespace DifferentialGradedModule.InverseSystem

variable {R : Type u} [CommRing R]

/-- A morphism of DG-module systems is a quasi-isomorphism when it is one at every stage. -/
@[stacks 0GZG "levelwise quasi-isomorphisms of DG-module systems"]
def quasiIso (A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)) :
    MorphismProperty (System.{u, x, v} A) :=
  fun _ _ f ↦ ∀ n : ℕ, _root_.QuasiIso (f.app n).toCochainMap

namespace QuasiIso

variable {A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)}

/-- A system morphism is a quasi-isomorphism exactly when every stage map is one. -/
theorem iff {M N : System A} (f : M ⟶ N) :
    quasiIso A f ↔ ∀ n : ℕ, _root_.QuasiIso (f.app n).toCochainMap := Iff.rfl

/-- Levelwise quasi-isomorphisms contain identity morphisms. -/
instance containsIdentities : (quasiIso A).ContainsIdentities where
  id_mem M n := by
    let P := (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).inverseImage
      (System.eval A n ⋙ forgetToComplex (A.obj (Opposite.op n)))
    exact P.id_mem M

/-- Levelwise quasi-isomorphisms are closed under composition. -/
instance isMultiplicative : (quasiIso A).IsMultiplicative where
  comp_mem f g hf hg n := by
    let P := (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).inverseImage
      (System.eval A n ⋙ forgetToComplex (A.obj (Opposite.op n)))
    exact P.comp_mem f g (hf n) (hg n)

/-- Levelwise quasi-isomorphisms satisfy two-out-of-three. -/
instance hasTwoOutOfThree : (quasiIso A).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg n := by
    let P := (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).inverseImage
      (System.eval A n ⋙ forgetToComplex (A.obj (Opposite.op n)))
    exact P.of_postcomp (W' := P) f g (hg n) (hfg n)
  of_precomp f g hf hfg n := by
    let P := (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).inverseImage
      (System.eval A n ⋙ forgetToComplex (A.obj (Opposite.op n)))
    exact P.of_precomp (W' := P) f g (hf n) (hfg n)

/-- Levelwise quasi-isomorphisms are stable under retracts. -/
instance isStableUnderRetracts : (quasiIso A).IsStableUnderRetracts where
  of_retract h hg n := by
    let P := (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).inverseImage
      (System.eval A n ⋙ forgetToComplex (A.obj (Opposite.op n)))
    exact P.of_retract h (hg n)

end QuasiIso

end DifferentialGradedModule.InverseSystem
