module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Homology represented by the regular derived module

For a cochain DG algebra `A`, degree-`n` homology on `D(A)` is represented by the regular
derived module with the target shifted by `n`.  Since morphisms in `D(A)` live in a larger
universe than the homology modules, the functorial statement uses `ModuleCat.uliftFunctor`.
The pointwise API removes that implementation detail by returning a cross-universe linear
equivalence.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Derived.Homology

variable {R : Type u} [CommRing R]

/-- Degree-`n` derived homology, lifted to the universe of morphisms in the derived category. -/
@[stacks 09K1 "universe-lifted derived homology functor"]
def uliftFunctor (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Derived.Category.{u, v} A ⥤ ModuleCat.{max u (v + 1)} R :=
  Derived.homologyFunctor A n ⋙
    ModuleCat.uliftFunctor.{max u (v + 1)} R

/-- Shifted morphisms out of the regular derived module, functorial in the target. -/
@[stacks 09K1 "shifted-Hom representation functor"]
def representedFunctor (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Derived.Category.{u, v} A ⥤ ModuleCat.{max u (v + 1)} R :=
  CategoryTheory.ShiftedHom.targetFunctor R (Derived.regularObject A) n

/-- The homotopy-category model of lifted degree-`n` homology. -/
@[stacks 09K1 "homotopy model of lifted derived homology"]
def modelFunctor (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    K R (DifferentialGradedModule.{u, v} A) ⥤ ModuleCat.{max u (v + 1)} R :=
  DifferentialGradedModule.Homotopy.homologyFunctor A n ⋙
    ModuleCat.uliftFunctor.{max u (v + 1)} R

/-- Universe-lifted derived homology is additive. -/
@[stacks 09K1 "additivity of universe-lifted derived homology"]
noncomputable instance uliftFunctorAdditive
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (uliftFunctor A n).Additive := by
  dsimp only [uliftFunctor]
  infer_instance

/-- Universe-lifted derived homology is `R`-linear. -/
@[stacks 09K1 "linearity of universe-lifted derived homology"]
noncomputable instance uliftFunctorLinear
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Functor.Linear R (uliftFunctor A n) := by
  dsimp only [uliftFunctor]
  infer_instance

/-- The shifted-Hom representation of derived homology is additive in its target. -/
noncomputable instance representedFunctorAdditive
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (representedFunctor A n).Additive := by
  dsimp only [representedFunctor]
  infer_instance

/-- The shifted-Hom representation of derived homology is `R`-linear in its target. -/
noncomputable instance representedFunctorLinear
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Functor.Linear R (representedFunctor A n) := by
  dsimp only [representedFunctor]
  infer_instance

/-- The homotopy-category model of lifted homology is additive. -/
noncomputable instance modelFunctorAdditive
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (modelFunctor A n).Additive := by
  dsimp only [modelFunctor]
  infer_instance

/-- The homotopy-category model of lifted homology is `R`-linear. -/
noncomputable instance modelFunctorLinear
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Functor.Linear R (modelFunctor A n) := by
  dsimp only [modelFunctor]
  infer_instance

/-- Reindex homology along the canonical equality `n = -(-n)`. -/
@[stacks 09K1 "double-negation reindexing for homology"]
def negNegIso {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    M.homology n ≅ M.homology (- -n) :=
  eqToIso (congrArg (fun k : ℤ ↦ M.homology k) (Int.neg_neg n).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical model-level map from lifted homology to shifted derived morphisms out of
the regular object. -/
@[stacks 09K1 "model homology-to-shifted-Hom map"]
noncomputable def modelLinearMap (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (modelFunctor A n).obj X →ₗ[R]
      ((Derived.Q A ⋙ representedFunctor A n).obj X) where
  toFun x :=
    (ShiftedHom.sourceShiftLinearEquiv R
      (Derived.regularObject A) ((Derived.Q A).obj X) n).symm
      ((Derived.regularShiftIso A (-n)).hom ≫
        (Derived.Q A).map
          ((CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology
              A X.obj (-n)).symm
            (ModuleCat.Hom.hom (negNegIso X.obj n).hom
              (ModuleCat.Hom.hom
                ((HomotopyCategory.homologyFunctorFactors
                    (ModuleCat.{v} R) (ComplexShape.up ℤ) n).hom.app
                      X.obj.toCochainComplex)
                x.down))))
  map_add' := by
    intro x y
    dsimp +instances only [modelFunctor, representedFunctor, ShiftedHom.targetFunctor,
      ModuleCat.uliftFunctor, Functor.comp, CategoryTheory.linearCoyoneda, ModuleCat.of] at *
    simp only [ULift.add_down, map_add, Functor.map_add, Preadditive.comp_add]
  map_smul' := by
    intro r x
    dsimp +instances only [modelFunctor, representedFunctor, ShiftedHom.targetFunctor,
      ModuleCat.uliftFunctor, Functor.comp, CategoryTheory.linearCoyoneda, ModuleCat.of] at *
    simp only [ULift.smul_down, map_smul, Functor.map_smul, Linear.comp_smul]
    rfl

/-- The homology class of the shifted unit, regarded in the homotopy-category homology
functor. -/
@[stacks 09K1 "shifted regular unit in homotopy homology"]
noncomputable def shiftedRegularUnit (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (DifferentialGradedModule.Homotopy.homologyFunctor A n).obj
      (CochainDGAlgebra.RegularModule.shiftK A (-n)) :=
  ModuleCat.Hom.hom
    ((HomotopyCategory.homologyFunctorFactors
      (ModuleCat.{v} R) (ComplexShape.up ℤ) n).inv.app
        (A.regularModule[(-n)]).toCochainComplex)
    (ModuleCat.Hom.hom (negNegIso (A.regularModule[(-n)]) n).inv
      (CochainDGAlgebra.RegularModule.homologyEvaluation A
        (A.regularModule[(-n)]) (-n) (𝟙 _)))

/-- The shifted unit after passage to derived homology. -/
@[stacks 09K1 "shifted regular unit in derived homology"]
noncomputable def derivedShiftedRegularUnit (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (Derived.homologyFunctor A n).obj
      ((Derived.Q A).obj (CochainDGAlgebra.RegularModule.shiftK A (-n))) :=
  ModuleCat.Hom.hom
    ((Derived.homologyFunctorFactors A n).inv.app
      (CochainDGAlgebra.RegularModule.shiftK A (-n)))
    (shiftedRegularUnit A n)

/-- The homology factorization sends the derived shifted unit back to the homotopy shifted
unit. -/
@[simp]
theorem derivedShiftedRegularUnit_factors
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    ModuleCat.Hom.hom
      ((Derived.homologyFunctorFactors A n).hom.app
        (CochainDGAlgebra.RegularModule.shiftK A (-n)))
      (derivedShiftedRegularUnit A n) = shiftedRegularUnit A n := by
  change ModuleCat.Hom.hom
    (((Derived.homologyFunctorFactors A n).inv.app _ ) ≫
      ((Derived.homologyFunctorFactors A n).hom.app _)) _ = _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a shifted derived morphism on the localized shifted unit.  This is the explicit
inverse of `modelLinearMap`; it does not choose a preimage of a localization morphism. -/
@[stacks 09K1 "model shifted-Hom evaluation map"]
noncomputable def modelInverseLinearMap (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    ((Derived.Q A ⋙ representedFunctor A n).obj X) →ₗ[R]
      (modelFunctor A n).obj X where
  toFun f :=
    ULift.up (ModuleCat.Hom.hom
      ((Derived.homologyFunctorFactors A n).hom.app X)
      (ModuleCat.Hom.hom
        ((Derived.homologyFunctor A n).map
          ((Derived.regularShiftIso A (-n)).inv ≫
            ShiftedHom.sourceShiftLinearEquiv R
              (Derived.regularObject A) ((Derived.Q A).obj X) n f))
        (derivedShiftedRegularUnit A n)))
  map_add' := by
    intro f g
    dsimp +instances only [modelFunctor, representedFunctor, ShiftedHom.targetFunctor,
      ModuleCat.uliftFunctor, Functor.comp, CategoryTheory.linearCoyoneda, ModuleCat.of] at *
    simp only [map_add, Preadditive.comp_add, Functor.map_add,
      ModuleCat.hom_add, LinearMap.add_apply]
    rfl
  map_smul' := by
    intro r f
    dsimp +instances only [modelFunctor, representedFunctor, ShiftedHom.targetFunctor,
      ModuleCat.uliftFunctor, Functor.comp, CategoryTheory.linearCoyoneda, ModuleCat.of] at *
    simp only [map_smul, Linear.comp_smul, Functor.map_smul,
      ModuleCat.hom_smul, LinearMap.smul_apply]
    rfl

/-- Evaluating `modelInverseLinearMap` applies derived homology to the source-shifted morphism
and then evaluates it on the localized shifted unit. -/
@[simp]
theorem modelInverseLinearMap_apply (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A))
    (f : (Derived.Q A ⋙ representedFunctor A n).obj X) :
    modelInverseLinearMap A n X f =
      ULift.up (ModuleCat.Hom.hom
        ((Derived.homologyFunctorFactors A n).hom.app X)
        (ModuleCat.Hom.hom
          ((Derived.homologyFunctor A n).map
            ((Derived.regularShiftIso A (-n)).inv ≫
              ShiftedHom.sourceShiftLinearEquiv R
                (Derived.regularObject A) ((Derived.Q A).obj X) n f))
          (derivedShiftedRegularUnit A n))) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEvaluation_shiftedRegularUnit (A : CochainDGAlgebra.{u, v} R)
    (n : ℤ) (X : K R (DifferentialGradedModule.{u, v} A))
    (f : CochainDGAlgebra.RegularModule.shiftK A (-n) ⟶ X) :
    ModuleCat.Hom.hom ((DifferentialGradedModule.Homotopy.homologyFunctor A n).map f)
        (shiftedRegularUnit A n) =
      ModuleCat.Hom.hom (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).inv
        (ModuleCat.Hom.hom (negNegIso X.obj n).inv
          (CochainDGAlgebra.RegularModule.homologyEvaluation A X.obj (-n) f)) := by
  obtain ⟨X⟩ := X
  obtain ⟨g, rfl⟩ := (DifferentialGradedModule.toK A).map_surjective f
  have he := CochainDGAlgebra.RegularModule.homologyEvaluation_naturality A (-n) g
    (𝟙 (CochainDGAlgebra.RegularModule.shiftK A (-n)))
  simp only [Category.id_comp] at he
  have hn := DifferentialGradedModule.Homotopy.homologyIso_inv_naturality A g n
  have hz := congrArg (fun k => ModuleCat.Hom.hom k
    (ModuleCat.Hom.hom (negNegIso (A.regularModule[(-n)]) n).inv
      (CochainDGAlgebra.RegularModule.homologyEvaluation A
        (A.regularModule[(-n)]) (-n) (𝟙 _)))) hn
  change ModuleCat.Hom.hom
      ((DifferentialGradedModule.Homotopy.homologyFunctor A n).map
        ((DifferentialGradedModule.toK A).map g)) (shiftedRegularUnit A n) =
    ModuleCat.Hom.hom (DifferentialGradedModule.Homotopy.homologyIso A X n).inv
      (ModuleCat.Hom.hom ((DifferentialGradedModule.homologyFunctor A n).map g)
        (ModuleCat.Hom.hom (negNegIso (A.regularModule[(-n)]) n).inv
          (CochainDGAlgebra.RegularModule.homologyEvaluation A
            (A.regularModule[(-n)]) (-n) (𝟙 _)))) at hz
  refine hz.trans ?_
  congr 1
  have hc : (negNegIso (A.regularModule[(-n)]) n).inv ≫
        (DifferentialGradedModule.homologyFunctor A n).map g =
      (DifferentialGradedModule.homologyFunctor A (- -n)).map g ≫
        (negNegIso X n).inv := by
    exact (eqToHom_naturality
      (fun i => (DifferentialGradedModule.homologyFunctor A i).map g) (Int.neg_neg n)).symm
  have hcx := congrArg (fun k => ModuleCat.Hom.hom k
    (CochainDGAlgebra.RegularModule.homologyEvaluation A
      (A.regularModule[(-n)]) (-n) (𝟙 _))) hc
  simp only [ModuleCat.comp_apply] at hcx
  exact hcx.trans (congrArg (ModuleCat.Hom.hom (negNegIso X n).inv) he.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem modelInverseLinearMap_localized (A : CochainDGAlgebra.{u, v} R)
    (n : ℤ) (X : K R (DifferentialGradedModule.{u, v} A))
    (f : CochainDGAlgebra.RegularModule.shiftK A (-n) ⟶ X) :
    modelInverseLinearMap A n X
        ((ShiftedHom.sourceShiftLinearEquiv R
          (Derived.regularObject A) ((Derived.Q A).obj X) n).symm
          ((Derived.regularShiftIso A (-n)).hom ≫ (Derived.Q A).map f)) =
      ULift.up (ModuleCat.Hom.hom
        (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).inv
        (ModuleCat.Hom.hom (negNegIso X.obj n).inv
          (CochainDGAlgebra.RegularModule.homologyEvaluation A X.obj (-n) f))) := by
  simp only [modelInverseLinearMap_apply, LinearEquiv.apply_symm_apply,
    Iso.inv_hom_id_assoc]
  congr 1
  have hf := congrArg (fun k => ModuleCat.Hom.hom k (derivedShiftedRegularUnit A n))
    ((Derived.homologyFunctorFactors A n).hom.naturality f)
  change ModuleCat.Hom.hom ((Derived.homologyFunctorFactors A n).hom.app X)
      (ModuleCat.Hom.hom ((Derived.homologyFunctor A n).map ((Derived.Q A).map f))
        (derivedShiftedRegularUnit A n)) =
    ModuleCat.Hom.hom ((DifferentialGradedModule.Homotopy.homologyFunctor A n).map f)
      (ModuleCat.Hom.hom ((Derived.homologyFunctorFactors A n).hom.app
        (CochainDGAlgebra.RegularModule.shiftK A (-n))) (derivedShiftedRegularUnit A n)) at hf
  rw [derivedShiftedRegularUnit_factors] at hf
  exact hf.trans (homotopyEvaluation_shiftedRegularUnit A n X f)

set_option backward.isDefEq.respectTransparency false in
private theorem modelInverseLinearMap_leftInverse (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    Function.LeftInverse (modelInverseLinearMap A n X) (modelLinearMap A n X) := by
  intro x
  change modelInverseLinearMap A n X
    ((ShiftedHom.sourceShiftLinearEquiv R
      (Derived.regularObject A) ((Derived.Q A).obj X) n).symm
      ((Derived.regularShiftIso A (-n)).hom ≫ (Derived.Q A).map _)) = x
  rw [modelInverseLinearMap_localized]
  apply ULift.ext
  change ModuleCat.Hom.hom (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).inv
    (ModuleCat.Hom.hom (negNegIso X.obj n).inv
      ((CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology A X.obj (-n))
        ((CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology A X.obj (-n)).symm
          (ModuleCat.Hom.hom (negNegIso X.obj n).hom
            (ModuleCat.Hom.hom
              (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).hom x.down))))) = x.down
  rw [LinearEquiv.apply_symm_apply]
  simp only [Iso.hom_inv_id_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem modelInverseLinearMap_rightInverse (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    Function.RightInverse (modelInverseLinearMap A n X) (modelLinearMap A n X) := by
  intro f
  have hP : DifferentialGradedModule.Homotopy.kProjective A
      (CochainDGAlgebra.RegularModule.shiftK A (-n)) := by
    intro N g hN
    apply (CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology A N.obj (-n)).injective
    letI := ModuleCat.subsingleton_of_isZero (hN (- -n))
    exact Subsingleton.elim _ _
  have hQ := (DifferentialGradedModule.Homotopy.kProjective_iff_q_map_bijective A
    (CochainDGAlgebra.RegularModule.shiftK A (-n))).mp hP X
  obtain ⟨g, hg⟩ := hQ.surjective
    ((Derived.regularShiftIso A (-n)).inv ≫
      ShiftedHom.sourceShiftLinearEquiv R (Derived.regularObject A)
        ((Derived.Q A).obj X) n f)
  have hf : f = (ShiftedHom.sourceShiftLinearEquiv R
      (Derived.regularObject A) ((Derived.Q A).obj X) n).symm
      ((Derived.regularShiftIso A (-n)).hom ≫ (Derived.Q A).map g) := by
    rw [hg, Iso.hom_inv_id_assoc, LinearEquiv.symm_apply_apply]
  rw [hf, modelInverseLinearMap_localized]
  change (ShiftedHom.sourceShiftLinearEquiv R
      (Derived.regularObject A) ((Derived.Q A).obj X) n).symm
      ((Derived.regularShiftIso A (-n)).hom ≫ (Derived.Q A).map
        ((CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology A X.obj (-n)).symm
          (ModuleCat.Hom.hom (negNegIso X.obj n).hom
            (ModuleCat.Hom.hom
              (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).hom
              (ModuleCat.Hom.hom
                (DifferentialGradedModule.Homotopy.homologyIso A X.obj n).inv
                (ModuleCat.Hom.hom (negNegIso X.obj n).inv
                  (CochainDGAlgebra.RegularModule.homologyEvaluation A X.obj (-n) g))))))) = _
  simp only [Iso.inv_hom_id_apply, ← CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology_apply,
    LinearEquiv.symm_apply_apply]

private theorem sourceShiftLinearEquiv_postcomp (A : CochainDGAlgebra.{u, v} R)
    {X Y : Derived.Category.{u, v} A} (n : ℤ) (f : X ⟶ Y)
    (g : ShiftedHom (Derived.regularObject A) X n) :
    ShiftedHom.sourceShiftLinearEquiv R (Derived.regularObject A) Y n
        (g ≫ (shiftFunctor _ n).map f) =
      ShiftedHom.sourceShiftLinearEquiv R (Derived.regularObject A) X n g ≫ f := by
  exact (shiftEquiv (Derived.Category A) n).symm.toAdjunction.homEquiv_naturality_right_symm
    g f

private theorem modelInverseLinearMap_naturality_aux
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y)
    (g : (Derived.Q A ⋙ representedFunctor A n).obj X) :
    modelInverseLinearMap A n Y
        (ModuleCat.Hom.hom ((Derived.Q A ⋙ representedFunctor A n).map f) g) =
      ModuleCat.Hom.hom ((modelFunctor A n).map f)
        (modelInverseLinearMap A n X g) := by
  apply ULift.ext
  change ModuleCat.Hom.hom ((Derived.homologyFunctorFactors A n).hom.app Y)
      (ModuleCat.Hom.hom ((Derived.homologyFunctor A n).map
        ((Derived.regularShiftIso A (-n)).inv ≫
          ShiftedHom.sourceShiftLinearEquiv R (Derived.regularObject A)
            ((Derived.Q A).obj Y) n (g ≫ (shiftFunctor _ n).map ((Derived.Q A).map f))))
        (derivedShiftedRegularUnit A n)) = _
  rw [sourceShiftLinearEquiv_postcomp, ← Category.assoc, Functor.map_comp]
  exact congrArg (fun k => ModuleCat.Hom.hom k
    (ModuleCat.Hom.hom ((Derived.homologyFunctor A n).map
      ((Derived.regularShiftIso A (-n)).inv ≫
        ShiftedHom.sourceShiftLinearEquiv R (Derived.regularObject A)
          ((Derived.Q A).obj X) n g)) (derivedShiftedRegularUnit A n)))
    ((Derived.homologyFunctorFactors A n).hom.naturality f)

/-- Lifted homology of a homotopy object is linearly equivalent to shifted derived Hom from
the regular object. -/
@[stacks 09K1 "model homology-to-shifted-Hom equivalence"]
noncomputable def modelLinearEquiv (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (modelFunctor A n).obj X ≃ₗ[R]
      ((Derived.Q A ⋙ representedFunctor A n).obj X) where
  toLinearMap := modelLinearMap A n X
  invFun := modelInverseLinearMap A n X
  left_inv := by
    exact modelInverseLinearMap_leftInverse A n X
  right_inv := by
    exact modelInverseLinearMap_rightInverse A n X

/-- Evaluation on the localized shifted unit is a left inverse to the canonical model map. -/
@[simp]
theorem modelInverseLinearMap_modelLinearMap
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A))
    (x : (modelFunctor A n).obj X) :
    modelInverseLinearMap A n X (modelLinearMap A n X x) = x := by
  exact (modelLinearEquiv A n X).left_inv x

/-- The canonical model map is a right inverse to evaluation on the localized shifted unit. -/
@[simp]
theorem modelLinearMap_modelInverseLinearMap
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A))
    (f : (Derived.Q A ⋙ representedFunctor A n).obj X) :
    modelLinearMap A n X (modelInverseLinearMap A n X f) = f := by
  exact (modelLinearEquiv A n X).right_inv f

/-- The model-level comparison map is bijective. -/
theorem modelLinearMap_bijective (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    Function.Bijective (modelLinearMap A n X) := by
  exact (modelLinearEquiv A n X).bijective

/-- The forward map of `modelLinearEquiv` is the canonical comparison. -/
@[simp]
theorem modelLinearEquiv_apply (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A))
    (x : (modelFunctor A n).obj X) :
    modelLinearEquiv A n X x = modelLinearMap A n X x := rfl

/-- The inverse of `modelLinearEquiv` is evaluation on the localized shifted unit. -/
@[simp]
theorem modelLinearEquiv_symm_apply (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A))
    (f : (Derived.Q A ⋙ representedFunctor A n).obj X) :
    (modelLinearEquiv A n X).symm f = modelInverseLinearMap A n X f := rfl

/-- The pointwise model comparison as an isomorphism in `ModuleCat R`. -/
@[stacks 09K1 "pointwise model homology comparison"]
def modelApp (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (modelFunctor A n).obj X ≅ ((Derived.Q A ⋙ representedFunctor A n).obj X) :=
  (modelLinearEquiv A n X).toModuleIso

/-- The model comparison is natural in the homotopy object. -/
@[reassoc, stacks 09K1 "naturality of the model homology comparison"]
theorem modelApp_naturality (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (modelFunctor A n).map f ≫ (modelApp A n Y).hom =
      (modelApp A n X).hom ≫
        (Derived.Q A ⋙ representedFunctor A n).map f := by
  apply (cancel_mono (modelApp A n Y).inv).1
  ext x
  change modelInverseLinearMap A n Y
      (modelLinearMap A n Y (ModuleCat.Hom.hom ((modelFunctor A n).map f) x)) =
    modelInverseLinearMap A n Y
      (ModuleCat.Hom.hom ((Derived.Q A ⋙ representedFunctor A n).map f)
        (modelLinearMap A n X x))
  rw [modelInverseLinearMap_modelLinearMap, modelInverseLinearMap_naturality_aux,
    modelInverseLinearMap_modelLinearMap]

/-- Evaluation on the localized shifted unit is natural in the homotopy object. -/
@[stacks 09K1 "naturality of model shifted-Hom evaluation"]
theorem modelInverseLinearMap_naturality
    (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y)
    (g : (Derived.Q A ⋙ representedFunctor A n).obj X) :
    modelInverseLinearMap A n Y
        (ModuleCat.Hom.hom ((Derived.Q A ⋙ representedFunctor A n).map f) g) =
      ModuleCat.Hom.hom ((modelFunctor A n).map f)
        (modelInverseLinearMap A n X g) := by
  have h :
      (Derived.Q A ⋙ representedFunctor A n).map f ≫ (modelApp A n Y).inv =
        (modelApp A n X).inv ≫ (modelFunctor A n).map f := by
    apply (cancel_mono (modelApp A n Y).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [modelApp_naturality A n f]
    simp
  exact congrArg (fun k => ModuleCat.Hom.hom k g) h

/-- On the homotopy category, lifted homology is naturally represented by the localized
regular object. -/
@[stacks 09K1 "homotopy-level homology representation"]
noncomputable def modelIso (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    modelFunctor A n ≅ Derived.Q A ⋙ representedFunctor A n :=
  NatIso.ofComponents (modelApp A n) (modelApp_naturality A n)

/-- The canonical derived homology functor is a localization lift of its homotopy model. -/
@[stacks 09K1 "derived homology localization factorization"]
noncomputable def sourceFactors (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Derived.Q A ⋙ uliftFunctor A n ≅ modelFunctor A n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Derived.homologyFunctorFactors A n)
      (ModuleCat.uliftFunctor.{max u (v + 1)} R)

/-- Lifted derived homology carries its canonical localization lifting structure. -/
@[stacks 09K1 "derived homology localization lifting"]
noncomputable instance sourceLifting (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    Localization.Lifting (Derived.Q A) (DifferentialGradedModule.quasiIso A)
      (modelFunctor A n) (uliftFunctor A n) :=
  ⟨sourceFactors A n⟩

/-- Degree-`n` homology on `D(A)` is naturally represented by shifted Hom from the regular
derived module. -/
@[stacks 09K1 "functorial representability of derived homology"]
noncomputable def representableIso (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    uliftFunctor A n ≅ representedFunctor A n :=
  Localization.liftNatIso (Derived.Q A) (DifferentialGradedModule.quasiIso A)
    (modelFunctor A n) (Derived.Q A ⋙ representedFunctor A n)
    (uliftFunctor A n) (representedFunctor A n) (modelIso A n)

/-- The ordinary degree-`n` homology module is linearly equivalent to shifted Hom from the
regular derived module; unlike the functorial statement, this API hides the universe lift. -/
noncomputable def linearEquiv (A : CochainDGAlgebra.{u, v} R)
    (X : Derived.Category.{u, v} A) (n : ℤ) :
    (Derived.homologyFunctor A n).obj X ≃ₗ[R]
      ShiftedHom (Derived.regularObject A) X n :=
  (ULift.moduleEquiv (R := R)
    (M := (Derived.homologyFunctor A n).obj X)).symm.trans
    ((representableIso A n).app X).toLinearEquiv

/-- The component of `representableIso` recovers the pointwise linear equivalence after the
canonical universe lift. -/
theorem linearEquiv_apply (A : CochainDGAlgebra.{u, v} R)
    (X : Derived.Category.{u, v} A) (n : ℤ)
    (x : (Derived.homologyFunctor A n).obj X) :
    linearEquiv A X n x =
      ModuleCat.Hom.hom ((representableIso A n).hom.app X) (ULift.up x) := rfl

variable (A : CochainDGAlgebra.{u, v} R)

#synth (uliftFunctor A 0).Additive
#synth Functor.Linear R (uliftFunctor A 0)
#synth (representedFunctor A 0).Additive
#synth Functor.Linear R (representedFunctor A 0)
#synth (modelFunctor A 0).Additive
#synth Functor.Linear R (modelFunctor A 0)

end DifferentialGradedModule.Derived.Homology
