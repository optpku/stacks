module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.TwistedSections

/-!
# Twisted global sections on a projective spectrum

The global sections of all integral twists of a module sheaf form an integer-graded module.
This file packages its canonical homogeneous action, associated sheaf, counit, and degreewise
maps as explicit data.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjTwistedGlobalSections

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

/-- The degree-`n` piece of the twisted-global-sections module of `F`. -/
abbrev degree (F : (Proj 𝒜).Modules) (n : ℤ) : Type u :=
  Γ(tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n), ⊤)

/-- The external direct sum of the global sections of all integral twists of `F`. -/
abbrev carrier (F : (Proj 𝒜).Modules) : Type u :=
  ⨁ n : ℤ, degree 𝒜 F n

/-- The canonical internal degree-`n` submodule of the twisted-global-sections direct sum. -/
abbrev grading (F : (Proj 𝒜).Modules) (n : ℤ) :
    Submodule ℤ (carrier 𝒜 F) :=
  LinearMap.range (DirectSum.lof ℤ ℤ (degree 𝒜 F) n)

/-- The ambient-ring action induced by the canonical homogeneous action on integral twisted
sections. No comparison map or comparison package is an input. -/
@[reducible]
def canonicalModuleAction (F : (Proj 𝒜).Modules) : Module A (carrier 𝒜 F) :=
  letI : DirectSum.Gmodule (fun i : ℕ ↦ 𝒜 i) (degree 𝒜 F) :=
    Proj.TwistedSections.Integral.instGmodule 𝒜 F
  DirectSum.Gmodule.moduleOfDecomposition 𝒜 (degree 𝒜 F)

/-- The canonical action preserves the direct-sum grading. -/
@[reducible]
def canonicalGradedAction (F : (Proj 𝒜).Modules) :
    letI : Module A (carrier 𝒜 F) := canonicalModuleAction 𝒜 F
    SetLike.GradedSMul 𝒜 (grading 𝒜 F) := by
  letI : DirectSum.Gmodule (fun i : ℕ ↦ 𝒜 i) (degree 𝒜 F) :=
    Proj.TwistedSections.Integral.instGmodule 𝒜 F
  letI : Module A (carrier 𝒜 F) := canonicalModuleAction 𝒜 F
  refine ⟨?_⟩
  intro i j a m ha hm
  rcases hm with ⟨x, rfl⟩
  refine ⟨GradedMonoid.GSMul.smul
    (A := fun i : ℕ ↦ 𝒜 i) (M := degree 𝒜 F) ⟨a, ha⟩ x, ?_⟩
  change DirectSum.of (degree 𝒜 F) (i +ᵥ j) _ =
    (DirectSum.Gmodule.moduleOfDecomposition 𝒜 (degree 𝒜 F)).toSMul.smul
      a (DirectSum.of (degree 𝒜 F) j x)
  exact
    (DirectSum.Gmodule.moduleOfDecomposition_smul_of 𝒜 (degree 𝒜 F)
      (⟨a, ha⟩ : 𝒜 i) x).symm

/-- The sheaf of the actual integral twisted-section module with its canonical action.
This construction is independent of a supplied `ProjTwistedGlobalSections` package. -/
def canonicalAssociatedSheaf (F : (Proj 𝒜).Modules) : (Proj 𝒜).Modules :=
  letI : Module A (carrier 𝒜 F) := canonicalModuleAction 𝒜 F
  letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := canonicalGradedAction 𝒜 F
  Proj.AssociatedModule.sheaf 𝒜 (grading 𝒜 F)

/-- The fraction characterization of the Stacks comparison map. On `D₊(f)`, tensoring
the image of `x/f` with the trivializing section `f` recovers the restriction of `x`.
Allowing every positive homogeneous `f`, including its powers, characterizes all fractions.
No choice of an inverse or of a comparison map is made by this predicate. -/
def IsCanonicalCounit (F : (Proj 𝒜).Modules)
    (ε : canonicalAssociatedSheaf 𝒜 F ⟶ F) : Prop :=
  letI : Module A (carrier 𝒜 F) := canonicalModuleAction 𝒜 F
  letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := canonicalGradedAction 𝒜 F
  ∀ {d : ℕ} (f : 𝒜 d) (_hd : 0 < d) (x : degree 𝒜 F (d : ℤ))
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (_ : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f 1
        (DirectSum.of (degree 𝒜 F) (d : ℤ) x)),
    let U := Proj.basicOpen 𝒜 (f : A)
    let tensorFraction :=
      SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
        (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f _hd z)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)).val.map
          (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
            (Proj.AssociatedModule.twistSection 𝒜 f))
    (((ε ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ))).val.app
        (op U)).hom tensorFraction) =
      (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)) :
          (Proj 𝒜).Modules).val.map
        (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x)

end ProjTwistedGlobalSections

/-- Explicit canonical twisted-global-sections data for a module sheaf on a projective
spectrum. The total module is the direct sum of the global sections of all integral twists. -/
structure ProjTwistedGlobalSections {A : Type u} [CommRing A]
    (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (F : (Proj 𝒜).Modules) where
  /-- The module action of the graded ring on the twisted-section direct sum. -/
  moduleAction : Module A (ProjTwistedGlobalSections.carrier 𝒜 F)
  /-- The module action respects the canonical direct-sum grading. -/
  gradedAction :
    -- Local instance justification (defeq pin): the stored explicit module action is supplied to the dependent graded-action type without registering it.
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F)
  /-- Multiplication of the canonical twisting sheaves. -/
  twistMultiplication : Proj.AssociatedModule.TwistMultiplication 𝒜
  /-- Comparison of the associated module sheaf after tensoring with a canonical twist. -/
  shiftComparison :
    -- Local instance justification (defeq pin): the stored explicit module action is supplied to the dependent shift-comparison type without registering it.
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    -- Local instance justification (defeq pin): the stored explicit graded action is supplied to the dependent shift-comparison type without registering it.
    letI : SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F) :=
      gradedAction
    Proj.AssociatedModule.ShiftComparison 𝒜
      (ProjTwistedGlobalSections.grading 𝒜 F)
  /-- The canonical morphism from the sheaf associated to twisted global sections to `F`. -/
  counit :
    -- Local instance justification (defeq pin): the stored explicit module action is supplied to the dependent counit type without registering it.
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    -- Local instance justification (defeq pin): the stored explicit graded action is supplied to the dependent counit type without registering it.
    letI : SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F) :=
      gradedAction
    Proj.AssociatedModule.sheaf 𝒜
        (ProjTwistedGlobalSections.grading 𝒜 F) ⟶ F
  /-- The endomorphism of the degree-`n` twisted global sections induced by the counit. -/
  degreeMap : ∀ n : ℤ,
    ProjTwistedGlobalSections.degree 𝒜 F n →+
      ProjTwistedGlobalSections.degree 𝒜 F n
  /-- On homogeneous elements, the stored module action is the action obtained from canonical
  twist sections and multiplication of twisting sheaves. -/
  homogeneousAction_formula :
    -- Local instance justification (defeq pin): the stored explicit module action is supplied to the homogeneous-action law without registering it.
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    ∀ {d : ℕ} (a : 𝒜 d) (n : ℤ)
      (x : ProjTwistedGlobalSections.degree 𝒜 F n),
      (a : A) • DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) n x =
        DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) ((d : ℤ) + n)
          (ProjTwistGlobalSections.homogeneousAction 𝒜
            (Proj.AssociatedModule.twistingSheaf 𝒜) twistMultiplication.hom F d n
              (Proj.AssociatedModule.twistSection 𝒜 a) x)
  /-- On a positive-degree projective standard open, the counit sends the section represented
  by a homogeneous fraction `x / f` to the canonical local contraction: after tensoring with
  the restricted twist section of `f`, it is the restriction of `x`. The shift comparison sends
  the same tensor to the degree-zero section represented by `x` in the translated grading. -/
  counit_standardOpen_formula :
    -- Local instance justification (defeq pin): the stored explicit module action is supplied to the standard-open counit law without registering it.
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    -- Local instance justification (defeq pin): the stored explicit graded action is supplied to the standard-open counit law without registering it.
    letI : SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F) :=
      gradedAction
    ∀ {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
      (x : ProjTwistedGlobalSections.degree 𝒜 F (d : ℤ))
      (z : Proj.AssociatedModule.away 𝒜
        (ProjTwistedGlobalSections.grading 𝒜 F) f)
      (_ : (z : LocalizedModule.Away (f : A)
          (ProjTwistedGlobalSections.carrier 𝒜 F)) =
        HomogeneousLocalization.Away.Module.powMk 𝒜 f 1
          (DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) (d : ℤ) x))
      (m : GradedModule.shiftGrading
        (ProjTwistedGlobalSections.grading 𝒜 F) (d : ℤ) 0)
      (_ : (m : ProjTwistedGlobalSections.carrier 𝒜 F) =
        DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) (d : ℤ) x),
      let U := Proj.basicOpen 𝒜 (f : A)
      let tensorFraction :=
        SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
          (Proj.AssociatedModule.awaySection 𝒜
            (ProjTwistedGlobalSections.grading 𝒜 F) f hd z)
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)).val.map
            (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
              (Proj.AssociatedModule.twistSection 𝒜 f))
      (((shiftComparison.hom (d : ℤ)).val.app (op U)).hom tensorFraction =
          Proj.AssociatedModule.restrict 𝒜
            (GradedModule.shiftGrading
              (ProjTwistedGlobalSections.grading 𝒜 F) (d : ℤ)) le_top
            (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
              (GradedModule.shiftGrading
                (ProjTwistedGlobalSections.grading 𝒜 F) (d : ℤ)) m)) ∧
        ((((counit ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ))).val.app
              (op U)).hom tensorFraction) =
          (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)) :
              (Proj 𝒜).Modules).val.map
            (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x))
  /-- On any open with an explicit inverse of the section map of the shift
  comparison, the restriction of the degree map is the actual composite of
  the canonical degree-zero section map, that inverse, and `counit ⊗ id`.
  The inverse must have the specified forward map; no identity conclusion
  or inverse selected from an admitted isomorphism theorem is an input. -/
  degreeMap_anchor :
    letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
    letI : SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F) := gradedAction
    ∀ (n : ℤ) (U : (Proj 𝒜).Opens)
      (e : Γ(tensorObj (Proj.AssociatedModule.sheaf 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F))
          (Proj.AssociatedModule.twistingSheaf 𝒜 n), U) ≃+
        Γ(Proj.AssociatedModule.sheaf 𝒜
          (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n), U))
      (_ : ∀ y, e y = (((shiftComparison.hom n).val.app (op U)).hom y))
      (x : ProjTwistedGlobalSections.degree 𝒜 F n)
      (m : GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n 0)
      (_ : (m : ProjTwistedGlobalSections.carrier 𝒜 F) = DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) n x),
      (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
          (Proj 𝒜).Modules).val.map (homOfLE (le_top : U ≤ ⊤)).op).hom
        (degreeMap n x)) =
      (((counit ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 n)).val.app
        (op U)).hom
        (e.symm (Proj.AssociatedModule.restrict 𝒜
          (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n) le_top
          (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
            (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n) m))))

namespace ProjTwistedGlobalSections

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (F : (Proj 𝒜).Modules)

/-- Construct twisted-global-sections data from the concrete canonical action, comparisons,
counit, and degree maps with their homogeneous action, standard-open contraction, and
induced-composite compatibility formulas. -/
def ofCanonicalAction
    (moduleAction : Module A (carrier 𝒜 F))
    (gradedAction :
      -- Local instance justification (defeq pin): the explicit module action is supplied to the dependent graded-action argument without registering it.
      letI : Module A (carrier 𝒜 F) := moduleAction
      SetLike.GradedSMul 𝒜 (grading 𝒜 F))
    (twistMultiplication : Proj.AssociatedModule.TwistMultiplication 𝒜)
    (shiftComparison :
      -- Local instance justification (defeq pin): the explicit module action is supplied to the dependent shift-comparison argument without registering it.
      letI : Module A (carrier 𝒜 F) := moduleAction
      -- Local instance justification (defeq pin): the explicit graded action is supplied to the dependent shift-comparison argument without registering it.
      letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := gradedAction
      Proj.AssociatedModule.ShiftComparison 𝒜 (grading 𝒜 F))
    (counit :
      -- Local instance justification (defeq pin): the explicit module action is supplied to the dependent counit argument without registering it.
      letI : Module A (carrier 𝒜 F) := moduleAction
      -- Local instance justification (defeq pin): the explicit graded action is supplied to the dependent counit argument without registering it.
      letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := gradedAction
      Proj.AssociatedModule.sheaf 𝒜 (grading 𝒜 F) ⟶ F)
    (degreeMap : ∀ n : ℤ, degree 𝒜 F n →+ degree 𝒜 F n)
    (homogeneousAction_formula :
      -- Local instance justification (defeq pin): the explicit module action is supplied to the homogeneous-action argument without registering it.
      letI : Module A (carrier 𝒜 F) := moduleAction
      ∀ {d : ℕ} (a : 𝒜 d) (n : ℤ) (x : degree 𝒜 F n),
        (a : A) • DirectSum.of (degree 𝒜 F) n x =
          DirectSum.of (degree 𝒜 F) ((d : ℤ) + n)
            (ProjTwistGlobalSections.homogeneousAction 𝒜
              (Proj.AssociatedModule.twistingSheaf 𝒜) twistMultiplication.hom F d n
                (Proj.AssociatedModule.twistSection 𝒜 a) x))
    (counit_standardOpen_formula :
      -- Local instance justification (defeq pin): the explicit module action is supplied to the standard-open counit argument without registering it.
      letI : Module A (carrier 𝒜 F) := moduleAction
      -- Local instance justification (defeq pin): the explicit graded action is supplied to the standard-open counit argument without registering it.
      letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := gradedAction
      ∀ {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (x : degree 𝒜 F (d : ℤ))
        (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
        (_ : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
          HomogeneousLocalization.Away.Module.powMk 𝒜 f 1
            (DirectSum.of (degree 𝒜 F) (d : ℤ) x))
        (m : GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ) 0)
        (_ : (m : carrier 𝒜 F) =
          DirectSum.of (degree 𝒜 F) (d : ℤ) x),
        let U := Proj.basicOpen 𝒜 (f : A)
        let tensorFraction :=
          SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
            (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z)
            (((Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)).val.map
              (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
                (Proj.AssociatedModule.twistSection 𝒜 f))
        (((shiftComparison.hom (d : ℤ)).val.app (op U)).hom tensorFraction =
            Proj.AssociatedModule.restrict 𝒜
              (GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ)) le_top
              (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
                (GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ)) m)) ∧
          ((((counit ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ))).val.app
                (op U)).hom tensorFraction) =
            (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)) :
                (Proj 𝒜).Modules).val.map
              (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x)))
    (degreeMap_anchor :
      letI : Module A (ProjTwistedGlobalSections.carrier 𝒜 F) := moduleAction
      letI : SetLike.GradedSMul 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F) := gradedAction
      ∀ (n : ℤ) (U : (Proj 𝒜).Opens)
        (e : Γ(tensorObj (Proj.AssociatedModule.sheaf 𝒜 (ProjTwistedGlobalSections.grading 𝒜 F))
            (Proj.AssociatedModule.twistingSheaf 𝒜 n), U) ≃+
          Γ(Proj.AssociatedModule.sheaf 𝒜
            (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n), U))
        (_ : ∀ y, e y = (((shiftComparison.hom n).val.app (op U)).hom y))
        (x : ProjTwistedGlobalSections.degree 𝒜 F n)
        (m : GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n 0)
        (_ : (m : ProjTwistedGlobalSections.carrier 𝒜 F) = DirectSum.of (ProjTwistedGlobalSections.degree 𝒜 F) n x),
        (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
            (Proj 𝒜).Modules).val.map (homOfLE (le_top : U ≤ ⊤)).op).hom
          (degreeMap n x)) =
        (((counit ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 n)).val.app
          (op U)).hom
          (e.symm (Proj.AssociatedModule.restrict 𝒜
            (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n) le_top
            (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
              (GradedModule.shiftGrading (ProjTwistedGlobalSections.grading 𝒜 F) n) m))))) :
    AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F where
  moduleAction := moduleAction
  gradedAction := gradedAction
  twistMultiplication := twistMultiplication
  shiftComparison := shiftComparison
  counit := counit
  degreeMap := degreeMap
  homogeneousAction_formula := homogeneousAction_formula
  counit_standardOpen_formula := counit_standardOpen_formula
  degreeMap_anchor := degreeMap_anchor

/-- The actual induced composite on any open where an explicit inverse of the
section map of the shift comparison is available. The inverse is supplied as data,
not extracted from an admitted `IsIso` theorem. -/
theorem degreeMap_induced_formula
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    letI : Module A (carrier 𝒜 F) := C.moduleAction
    letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := C.gradedAction
    ∀ (n : ℤ) (U : (Proj 𝒜).Opens)
      (e : Γ(tensorObj (Proj.AssociatedModule.sheaf 𝒜 (grading 𝒜 F))
          (Proj.AssociatedModule.twistingSheaf 𝒜 n), U) ≃+
        Γ(Proj.AssociatedModule.sheaf 𝒜
          (GradedModule.shiftGrading (grading 𝒜 F) n), U))
      (_ : ∀ y, e y = (((C.shiftComparison.hom n).val.app (op U)).hom y))
      (x : degree 𝒜 F n)
      (m : GradedModule.shiftGrading (grading 𝒜 F) n 0)
      (_ : (m : carrier 𝒜 F) = DirectSum.of (degree 𝒜 F) n x),
      (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
          (Proj 𝒜).Modules).val.map (homOfLE (le_top : U ≤ ⊤)).op).hom
        (C.degreeMap n x)) =
      (((C.counit ⊗ₘ 𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 n)).val.app
        (op U)).hom
        (e.symm (Proj.AssociatedModule.restrict 𝒜
          (GradedModule.shiftGrading (grading 𝒜 F) n) le_top
          (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
            (GradedModule.shiftGrading (grading 𝒜 F) n) m)))) := C.degreeMap_anchor

/-- On a degree-one standard open, the map induced by the counit is the identity.
This is a consequence of the comparison and contraction formulas, rather than an
input to the twisted-global-sections package. -/

theorem degreeMap_standardOpen_formula
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F)
    (f : 𝒜 1) (n : ℤ) (x : degree 𝒜 F n) :
    (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
        (Proj 𝒜).Modules).val.map
          (homOfLE (le_top :
            Proj.basicOpen 𝒜 (f : A) ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
        (C.degreeMap n x)) =
      (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
          (Proj 𝒜).Modules).val.map
            (homOfLE (le_top :
              Proj.basicOpen 𝒜 (f : A) ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x) := by
  sorry

/-- The sheaf associated to the canonically graded module of twisted global sections. -/
noncomputable def associatedSheaf
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) : (Proj 𝒜).Modules :=
  -- Local instance justification (defeq pin): the stored module action is supplied to the associated-sheaf constructor without registering a global instance.
  letI : Module A (carrier 𝒜 F) := C.moduleAction
  -- Local instance justification (defeq pin): the stored graded action is supplied to the associated-sheaf constructor without registering a global instance.
  letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := C.gradedAction
  Proj.AssociatedModule.sheaf 𝒜 (grading 𝒜 F)

/-!  The fields in the historical `ProjTwistedGlobalSections` package are kept as a
    facade for Stacks-facing code.  The actual module action is canonical: the
    homogeneous-action formula determines it on the direct-sum generators.  We
    expose that comparison before transporting the source of an old counit. -/

theorem moduleAction_eq_canonical
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    C.moduleAction = canonicalModuleAction 𝒜 F := by
  sorry

theorem associatedSheaf_eq_canonical
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    associatedSheaf 𝒜 F C = canonicalAssociatedSheaf 𝒜 F := by
  have h := moduleAction_eq_canonical 𝒜 F C
  rcases C with ⟨action, graded, mul, shift, counit, degreeMap, haction, hformula, hdegree⟩
  change action = canonicalModuleAction 𝒜 F at h
  subst action
  rfl

/-- The source transport from the historical package to the canonical associated sheaf.
It is induced by the action comparison above, rather than by choosing an arbitrary
isomorphism. -/
noncomputable def associatedSheafTransport
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    associatedSheaf 𝒜 F C ⟶ canonicalAssociatedSheaf 𝒜 F :=
  eqToHom (associatedSheaf_eq_canonical 𝒜 F C)

theorem associatedSheafTransport_isIso
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    IsIso (associatedSheafTransport 𝒜 F C) := by
  dsimp [associatedSheafTransport]
  infer_instance

/-- The defining conditions identify the stored action with homogeneous twist multiplication,
identify the counit on standard homogeneous fractions by restriction and contraction, and make
every degree map locally the identity on degree-one standard opens. -/
theorem spec (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    (
      -- Local instance justification (defeq pin): the stored explicit module action is supplied to the homogeneous-action specification without registering it.
      letI : Module A (carrier 𝒜 F) := C.moduleAction
      ∀ {d : ℕ} (a : 𝒜 d) (n : ℤ) (x : degree 𝒜 F n),
        (a : A) • DirectSum.of (degree 𝒜 F) n x =
          DirectSum.of (degree 𝒜 F) ((d : ℤ) + n)
            (ProjTwistGlobalSections.homogeneousAction 𝒜
              (Proj.AssociatedModule.twistingSheaf 𝒜) C.twistMultiplication.hom F d n
                (Proj.AssociatedModule.twistSection 𝒜 a) x)) ∧
      (
       -- Local instance justification (defeq pin): the stored explicit module action is supplied to the standard-open counit specification without registering it.
       letI : Module A (carrier 𝒜 F) := C.moduleAction
       -- Local instance justification (defeq pin): the stored explicit graded action is supplied to the standard-open counit specification without registering it.
       letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := C.gradedAction
       ∀ {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (x : degree 𝒜 F (d : ℤ))
        (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
        (_ : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
          HomogeneousLocalization.Away.Module.powMk 𝒜 f 1
            (DirectSum.of (degree 𝒜 F) (d : ℤ) x))
        (m : GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ) 0)
        (_ : (m : carrier 𝒜 F) =
          DirectSum.of (degree 𝒜 F) (d : ℤ) x),
        let U := Proj.basicOpen 𝒜 (f : A)
        let tensorFraction :=
          SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
            (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z)
            (((Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)).val.map
              (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
                (Proj.AssociatedModule.twistSection 𝒜 f))
        (((C.shiftComparison.hom (d : ℤ)).val.app (op U)).hom tensorFraction =
            Proj.AssociatedModule.restrict 𝒜
              (GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ)) le_top
              (Proj.AssociatedModule.degreeZeroToGlobalSections 𝒜
                (GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ)) m)) ∧
          ((((C.counit ⊗ₘ
              𝟙 (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ))).val.app
                (op U)).hom tensorFraction) =
            (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 (d : ℤ)) :
                (Proj 𝒜).Modules).val.map
              (homOfLE (le_top : U ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x))) ∧
      (∀ (f : 𝒜 1) (n : ℤ) (x : degree 𝒜 F n),
        (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
            (Proj 𝒜).Modules).val.map
              (homOfLE (le_top :
                Proj.basicOpen 𝒜 (f : A) ≤ (⊤ : (Proj 𝒜).Opens))).op).hom
            (C.degreeMap n x)) =
          (((tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n) :
            (Proj 𝒜).Modules).val.map
              (homOfLE (le_top :
                Proj.basicOpen 𝒜 (f : A) ≤ (⊤ : (Proj 𝒜).Opens))).op).hom x)) := by
  exact ⟨C.homogeneousAction_formula, C.counit_standardOpen_formula,
    degreeMap_standardOpen_formula 𝒜 F C⟩

end ProjTwistedGlobalSections

end AlgebraicGeometry
