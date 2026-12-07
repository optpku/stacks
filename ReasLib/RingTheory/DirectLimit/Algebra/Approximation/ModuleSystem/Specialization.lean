module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Module.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Module.Finiteness
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Finiteness
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

/-- Forget the finite-type fields of an approximation module and retain its
generic directed module-system structure. -/
@[stacks 00R1 "finite-type module-system specialization"]
def Module.toSystem (A : Module f M) : ModuleSystem f M where
  toHom := A.toHom
  stageBaseChange_bijective := A.stageBaseChange_bijective
  moduleStage := A.moduleStage
  moduleStage_addCommGroup := A.moduleStage_addCommGroup
  moduleStage_module := A.moduleStage_module
  moduleMap := A.moduleMap
  moduleMap_id := A.moduleMap_id
  moduleMap_comp := A.moduleMap_comp
  moduleToLimit := A.moduleToLimit
  moduleToLimit_comp := A.moduleToLimit_comp
  transitionBaseChange_spec := by
    intro i j h
    letI : _root_.Module (A.target i) (A.moduleStage i) := A.moduleStage_module i
    letI : Algebra (A.target i) (A.target j) := (A.targetMap i j h).toAlgebra
    letI : _root_.Module (A.target i) (A.moduleStage j) :=
      _root_.Module.compHom (A.moduleStage j) (A.targetMap i j h)
    letI : IsScalarTower (A.target i) (A.target j) (A.moduleStage j) :=
      RestrictScalars.isScalarTower (A.target i) (A.target j) (A.moduleStage j)
    let e := LinearEquiv.ofBijective
      ((A.moduleMap h).liftBaseChange (A.target j)) (A.transitionBaseChange_bijective h)
    exact IsBaseChange.of_equiv e (by intro m; simp [e])
  finalBaseChange_spec := by
    intro i
    letI : _root_.Module (A.target i) (A.moduleStage i) := A.moduleStage_module i
    letI : Algebra (A.target i) S := (A.toHom.targetToLimit i).toAlgebra
    letI : _root_.Module (A.target i) M :=
      _root_.Module.compHom M (A.toHom.targetToLimit i)
    letI : IsScalarTower (A.target i) S M :=
      RestrictScalars.isScalarTower (A.target i) S M
    let e := LinearEquiv.ofBijective
      ((A.moduleToLimit i).liftBaseChange S) (A.finalBaseChange_bijective i)
    exact IsBaseChange.of_equiv e (by intro m; simp [e])

/-- The finite-type approximation module supplies a finite-stage predicate
without claiming that arbitrary finite modules are finitely presented. -/
@[stacks 00R1 "finite-type module-system specialization"]
theorem Module.toSystem_finite (A : Module f M) :
    (A.toSystem).hasFinite := by
  intro i
  exact A.moduleStage_finite i

/-- The finite-type approximation module supplies the stage
finite-presentation predicate required by the generic flatness theorem.  This
uses the Noetherian target-stage consequence of the finite-type approximation. -/
@[stacks 00R1 "finite-type module-system specialization"]
theorem Module.toSystem_finitePresentation (A : Module f M) :
    (A.toSystem).hasFinitePresentation := by
  constructor
  · intro i
    exact FiniteType.map_finitePresentation A.toFiniteType i
  · intro i
    exact Module.stageModule_finitePresentation A i

end Ring.DirectLimit.Algebra.Approximation
